import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s25792 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 57349) (lf 57349)) (node (lf 106113677910173) (lf 8855220867485170778140) (lf 106113677910173) (lf 106113677910173)) (lf 103916399665309) (lf 15504023779)) (node (node (lf 110512261177481) (lf 107213927612460) (lf 110512261177481) (lf 110512261177481)) (node (lf 6912598055) (lf 96766150443016) (lf 6912598055) (lf 6912598055)) (lf 581699) (lf 9372026984762366017742)) (node (node (lf 221203) (lf 878304193998700596) (lf 221203) (lf 221203)) (node (lf 11142328850567662002214) (lf 8117450176030667472910) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 1794243) (lf 17114816731)) (node (node (lf 6241361947) (lf 837764098355052588) (lf 6241361947) (lf 6241361947)) (node (lf 516153) (lf 120957285662756) (lf 516153) (lf 516153)) (lf 14430150809) (lf 3260687))) (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (node (lf 8265006124671624741008) (lf 9298113862040845713436) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9298010295745849426076) (lf 61029808365639)) (node (node (lf 95117487743109) (lf 878300893584719896) (lf 95117487743109) (lf 95117487743109)) (node (lf 10920724715757726105608) (lf 78074720927756) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 8412670172895966150788) (lf 132507191877809)) (node (node (lf 10182981059645553180676) (lf 1135014320964337722) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 131404458745999) (lf 87971265249306) (lf 131404458745999) (lf 131404458745999)) (lf 7449731087) (lf 139104664395965)) (node (node (lf 121506840682651) (lf 1080966174814896186) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639541) (lf 120958090969136) (lf 8120639541) (lf 8120639541)) (lf 6241869851) (lf 3277089))) (node (node (node (lf 11074117765) (lf 3506545) (lf 11074117765) (lf 11074117765)) (node (lf 29140078370853) (lf 1144000075715772444) (lf 29140078370853) (lf 29140078370853)) (lf 17114341567) (lf 15503794345)) (node (node (lf 927828394321764486) (lf 900827138327379996) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11745468579) (lf 96766418878476) (lf 11745468579) (lf 11745468579)) (lf 44535120437257) (lf 137455329886418)) (node (node (lf 2214797335) (lf 1035944475614822484) (lf 2214797335) (lf 2214797335)) (node (lf 97318524526761) (lf 120956614574106) (lf 97318524526761) (lf 97318524526761)) (lf 8265082710607389065360) (lf 17114603713)) (node (node (lf 18144022421519) (lf 123154966970464) (lf 18144022421519) (lf 18144022421519)) (node (lf 11585104751533025091610) (lf 120959433146436) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 12839492374438441811996) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3375485) (lf 13355901063) (lf 13355901063)) (node (lf 125906229469349) (lf 954865383637680186) (lf 125906229469349) (lf 125906229469349)) (lf 12953575613) (lf 1925347)) (node (node (lf 114908697043081) (lf 900827139132686376) (lf 114908697043081) (lf 114908697043081)) (node (lf 12684992677) (lf 130851279847436) (lf 12684992677) (lf 12684992677)) (lf 13490495625) (lf 16443547829)) (node (node (lf 85232590957988797898440714) (lf 783712106733486108) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8855234388183685070992) (lf 114359947362336) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14832804051) (lf 3514795)) (node (node (lf 1318945) (lf 9371702679952213475356) (lf 1318945) (lf 1318945)) (node (lf 68723570860061) (lf 1704016) (lf 68723570860061) (lf 68723570860061)) (lf 193520556802080) (lf 3547567)))) (node (node (node (node (lf 286727) (lf 3359063) (lf 286727) (lf 286727)) (node (lf 123705863954577) (lf 7379508363183486566428) (lf 123705863954577) (lf 123705863954577)) (lf 106115557138605) (lf 55531981545509)) (node (node (lf 7379454313395251101828) (lf 107215269789760) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15503515811) (lf 7674728314962298044424) (lf 15503515811) (lf 15503515811)) (lf 1859779) (lf 9372026984762097385646)) (node (node (lf 115459056910483) (lf 1008913530995081268) (lf 115459056910483) (lf 115459056910483)) (node (lf 16040468655) (lf 108861181181966) (lf 16040468655) (lf 16040468655)) (lf 14027432133) (lf 2072701)) (node (node (lf 2214830093) (lf 1008900884195442732) (lf 2214830093) (lf 2214830093)) (node (lf 1396149973103722518) (lf 130852890460196) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 15101239449) (lf 3195157))) (node (node (node (lf 73733) (lf 3408231) (lf 73733) (lf 73733)) (node (lf 6644080675) (lf 8855446047466539712540) (lf 6644080675) (lf 6644080675)) (lf 4362592303) (lf 15504007367)) (node (node (lf 918828891648401540) (lf 954870333587488792) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879653543) (lf 6493947545257412608012) (lf 11879653543) (lf 11879653543)) (lf 98531217785703672605851654) (lf 16174948529)) (node (node (lf 5838725143) (lf 1135014321366990912) (lf 5838725143) (lf 5838725143)) (node (lf 62125695688749) (lf 7305703371390492999706) (lf 62125695688749) (lf 62125695688749)) (lf 16040714439) (lf 1720444884832075838)) (node (node (lf 103914654638221) (lf 1008911879311720512) (lf 103914654638221) (lf 103914654638221)) (node (lf 3825541145) (lf 130853695766576) (lf 3825541145) (lf 3825541145)) (lf 14698569883) (lf 3227941))) (node (node (node (lf 1105927) (lf 3506547) (lf 1105927) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 7379472340983537303592) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12819226783) (lf 16174882985)) (node (node (lf 79724190736521) (lf 1080971123422527516) (lf 79724190736521) (lf 79724190736521)) (node (lf 128654538801314) (lf 7674728317161321299980) (lf 128654538801314) (lf 128654538801314)) (lf 13490512069) (lf 8121131093)) (node (node (lf 88520954929289) (lf 1135030264486920288) (lf 88520954929289) (lf 88520954929289)) (node (lf 97318524493969) (lf 130852219371546) (lf 97318524493969) (lf 97318524493969)) (lf 8855446076609772716176) (lf 16175079617)) (node (node (lf 88521357615247) (lf 6346382606463792283672) (lf 88521357615247) (lf 88521357615247)) (node (lf 16845873339) (lf 130855037943876) (lf 16845873339) (lf 16845873339)) (lf 139103322218653) (lf 3522871))) (node (node (node (lf 9740061028098481635332) (lf 3539325) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 6641602578041397330052) (lf 6936615357632695353352) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557171377) (lf 62129856929839)) (node (node (lf 97317584773257) (lf 878300894926897196) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318390243469) (lf 6936696425724523053070) (lf 97318390243469) (lf 97318390243469)) (lf 14027399305) (lf 206716307144760)) (node (node (lf 837756402579759250) (lf 954848892573876252) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482805) (lf 130852622024736) (lf 1482805) (lf 1482805)) (lf 16443482325) (lf 3211529)) (node (node (lf 35736342749209) (lf 7084324429206577840156) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311917) (lf 130856648556636) (lf 68723839311917) (lf 68723839311917)) (lf 15101305041) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (node (lf 123705863938193) (lf 8855274910680699322396) (lf 123705863938193) (lf 123705863938193)) (lf 139101174472877) (lf 15369789605)) (node (node (lf 106507) (lf 123158389719136) (lf 106507) (lf 106507)) (node (lf 8486285992611741450374) (lf 108860778528776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11953868501719538221060) (lf 202317723713616)) (node (node (lf 3557007385) (lf 1144021519816441908) (lf 3557007385) (lf 3557007385)) (node (lf 131404458762415) (lf 120955809267726) (lf 131404458762415) (lf 131404458762415)) (lf 13758931085) (lf 1711436586065559612)) (node (node (lf 51129505521677) (lf 1135001673762045996) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564839) (lf 107763951239216) (lf 1564839) (lf 1564839)) (lf 1008923978503880856) (lf 3424537))) (node (node (node (lf 2483134469) (lf 3539303) (lf 2483134469) (lf 2483134469)) (node (lf 15235063971) (lf 8855464061865049227292) (lf 15235063971) (lf 15235063971)) (lf 4228341791) (lf 131407143526599)) (node (node (lf 9961593097067773902854) (lf 1135014318682636312) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11879653541) (lf 6051252709085342334988) (lf 11879653541) (lf 11879653541)) (lf 7896134315035445444742) (lf 811091)) (node (node (lf 14429659287) (lf 1026930679290298440) (lf 14429659287) (lf 14429659287)) (node (lf 35737416605737) (lf 103364428267546) (lf 35737416605737) (lf 35737416605737)) (lf 62128917192777) (lf 17114718399)) (node (node (lf 846764701413228684) (lf 1035937875122503752) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12416622761) (lf 114361826410556) (lf 12416622761) (lf 12416622761)) (lf 68725987057755) (lf 3424553))) (node (node (node (lf 4764852231) (lf 3408249) (lf 4764852231) (lf 4764852231)) (node (lf 88255274414894044227608580) (lf 7379562412976084877352) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 35738221944865) (lf 126459139653800)) (node (node (lf 88520417992841) (lf 878296495940796446) (lf 88520417992841) (lf 88520417992841)) (node (lf 1417261) (lf 108861046964236) (lf 1417261) (lf 1417261)) (lf 114912455614601) (lf 8389566517)) (node (node (lf 10805780617) (lf 1135033563021803622) (lf 10805780617) (lf 10805780617)) (node (lf 106114751766697) (lf 96767761055776) (lf 106114751766697) (lf 106114751766697)) (lf 14698586323) (lf 1144052859925168320)) (node (node (lf 87421577519247) (lf 6346436651858344083484) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548349) (lf 120959567364166) (lf 1548349) (lf 1548349)) (lf 8265136760400524181660) (lf 3195197))) (node (node (node (lf 9740205152083657170948) (lf 3441023) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8412526040113556504708) (lf 78074452492296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12953559217) (lf 62129856700463)) (node (node (lf 6493974569610265067656) (lf 954870334929666092) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1433647) (lf 8117288046444081840142) (lf 1433647) (lf 1433647)) (lf 12175328519692063621130) (lf 8389615675)) (node (node (lf 981886983952621714) (lf 85771571626012) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11363716799950966136868) (lf 96768029491236) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1761367) (lf 3195149)) (node (node (lf 53330676293661) (lf 8855211860285916020764) (lf 53330676293661) (lf 53330676293661)) (lf 68723570745373) (lf 15101206689) (lf 3227975)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 123708011454609) (lf 9371846795140289593372) (lf 123708011454609) (lf 123708011454609)) (lf 139100905906333) (lf 15369543845)) (node (node (lf 1206980094170578948) (lf 13087408248) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 31339370061861) (lf 1114120) (lf 31339370061861) (lf 31339370061861)) (lf 8412670172896167502018) (lf 16175194321)) (node (node (lf 10182836931263069306884) (lf 963877535123947578) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 12819226767) (lf 130851414065166) (lf 12819226767) (lf 12819226767)) (lf 7449747535) (lf 139105067049149)) (node (node (lf 6241624093) (lf 1008905282241953844) (lf 6241624093) (lf 6241624093)) (node (lf 1515577) (lf 108863462883376) (lf 1515577) (lf 1515577)) (lf 123159531028632) (lf 3277083))) (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (node (lf 24741763391523) (lf 1080949680529866780) (lf 24741763391523) (lf 24741763391523)) (lf 8523341855) (lf 15504023753)) (node (node (lf 96216999387271) (lf 878297595318222876) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416589993) (lf 87970325725196) (lf 12416589993) (lf 12416589993)) (lf 1646665) (lf 2007251)) (node (node (lf 14429708439) (lf 1135017070347386952) (lf 14429708439) (lf 14429708439)) (node (lf 11215908654132681343016) (lf 108861986488346) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1513271053890756680) (lf 17114833121)) (node (node (lf 990895282853224588) (lf 1008922874427998292) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12416524441) (lf 108864805060676) (lf 12416524441) (lf 12416524441)) (lf 68725987057693) (lf 3178801))) (node (node (node (lf 13355786375) (lf 3506553) (lf 13355786375) (lf 13355786375)) (node (lf 99517413531813) (lf 810742498980167724) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238511067168) (lf 1630370142700265570)) (node (node (lf 114909770817679) (lf 900827138461597726) (lf 114909770817679) (lf 114909770817679)) (node (lf 33538124849165) (lf 114358605185036) (lf 33538124849165) (lf 33538124849165)) (lf 14027399365) (lf 16980549861)) (node (node (lf 1269787) (lf 702645114417414168) (lf 1269787) (lf 1269787)) (node (lf 106114751733905) (lf 107762877497376) (lf 106114751733905) (lf 106114751733905)) (lf 1744981) (lf 3195139)) (node (node (lf 855771900802187414) (lf 8264898035527627112476) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723839311931) (lf 130855172161606) (lf 68723839311931) (lf 68723839311931)) (lf 9298167940976408625308) (lf 3375425))) (node (node (node (lf 92918464454789) (lf 107212585435160) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154452519) (lf 90169080578056) (lf 3154452519) (lf 3154452519)) (lf 12953526433) (lf 110621361578709332299202606)) (node (node (lf 7674638256168252850312) (lf 1135014320024813612) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 61026184060943) (lf 96766553096206) (lf 61026184060943) (lf 61026184060943)) (lf 1925325) (lf 16980599019)) (node (node (lf 33537319477275) (lf 86871083253790) (lf 33537319477275) (lf 33537319477275)) (node (lf 1098981675520925860) (lf 108862657576996) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 14430036119) (lf 3326221)) (node (node (lf 87046201075363972919820312) (lf 6862972507520915324956) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 106115557187757) (lf 6778806307) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3260753) (lf 155653) (lf 155653)) (node (lf 88521357598865) (lf 783712105122873372) (lf 88521357598865) (lf 88521357598865)) (lf 139100906021045) (lf 15504007331)) (node (node (lf 110512261243017) (lf 107214061830190) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745435815) (lf 96766150443016) (lf 11745435815) (lf 11745435815)) (lf 1614019) (lf 9372026984762366017710)) (node (node (lf 679955) (lf 878307492533633076) (lf 679955) (lf 679955)) (node (lf 11879702695) (lf 107761669537806) (lf 11879702695) (lf 11879702695)) (lf 1925315) (lf 17114816699)) (node (node (lf 33537051025421) (lf 864785696119324716) (lf 33537051025421) (lf 33537051025421)) (node (lf 466983) (lf 120957285662756) (lf 466983) (lf 466983)) (lf 15101255833) (lf 3293455))) (node (node (node (lf 873787397950718084) (lf 3424613) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8265006124671490523280) (lf 9371900838335818137628) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9298023808193998979228) (lf 1612349146651181094)) (node (node (lf 95118293082253) (lf 878304192119652376) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920724719606218145800) (lf 78074720927756) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1630279) (lf 1974481)) (node (node (lf 1677910035) (lf 1144021520219095098) (lf 1677910035) (lf 1677910035)) (node (lf 8781505959783715618958) (lf 90170288537626) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14027448519) (lf 1139548161054572732)) (node (node (lf 103914386186381) (lf 102264246042682) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543145) (lf 120958090969136) (lf 4362543145) (lf 4362543145)) (lf 14832853203) (lf 3359011))) (node (node (node (lf 13221601413) (lf 3539313) (lf 13221601413) (lf 13221601413)) (node (lf 55528357437477) (lf 9372080982320913285148) (lf 55528357437477) (lf 55528357437477)) (lf 12819325103) (lf 16175112393)) (node (node (lf 927837190414786694) (lf 954870333855924252) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550791341) (lf 96766418878476) (lf 12550791341) (lf 12550791341)) (lf 1477220814650114056) (lf 2007157)) (node (node (lf 2214797321) (lf 116561319755860) (lf 2214797321) (lf 2214797321)) (node (lf 106114751783085) (lf 120956614574106) (lf 106114751783085) (lf 106114751783085)) (lf 8855378520966094717072) (lf 16980517089)) (node (node (lf 17044242358287) (lf 1135030261064368224) (lf 17044242358287) (lf 17044242358287)) (node (lf 1414197357364863002) (lf 120959433146436) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 121510733455517) (lf 3408183))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 125905424130181) (lf 900825486644019264) (lf 125905424130181) (lf 125905424130181)) (lf 106115691323553) (lf 2056427)) (node (node (lf 97317584773261) (lf 954870334661230632) (lf 97317584773261) (lf 97317584773261)) (node (lf 11611185293) (lf 130851279847436) (lf 11611185293) (lf 11611185293)) (lf 13490495625) (lf 16443416757)) (node (node (lf 102815008792731) (lf 810733704497758236) (lf 102815008792731) (lf 102815008792731)) (node (lf 8855301943827497320592) (lf 120957017227296) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14295916741) (lf 3547567)) (node (node (lf 18144022470681) (lf 6420241642551826022428) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738221977645) (lf 130855843250256) (lf 35738221977645) (lf 35738221977645)) (lf 15101305041) (lf 3178821)))) (node (node (node (node (lf 286739) (lf 3424599) (lf 286739) (lf 286739)) (node (lf 88521223381137) (lf 7822257242551085383708) (lf 88521223381137) (lf 88521223381137)) (lf 106115557138589) (lf 64328208785445)) (node (node (lf 7379454317793297612932) (lf 109964250185800) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11745419399) (lf 8117450172732132589576) (lf 11745419399) (lf 11745419399)) (lf 1613893) (lf 9372022478413690945710)) (node (node (lf 1946361875) (lf 1026927929504596020) (lf 1946361875) (lf 1946361875)) (node (lf 97318524477583) (lf 108861181181966) (lf 97318524477583) (lf 97318524477583)) (lf 14832771277) (lf 1711436586065756252)) (node (node (lf 4093911069) (lf 1026915282704957484) (lf 4093911069) (lf 4093911069)) (node (lf 1564857) (lf 130852890460196) (lf 1564857) (lf 1564857)) (lf 14295834777) (lf 3227925))) (node (node (node (lf 2483101701) (lf 3424615) (lf 2483101701) (lf 2483101701)) (node (lf 1306097770557636643) (lf 1008892086491807772) (lf 1306097770557636643) (lf 1306097770557636643)) (lf 4362592287) (lf 16040911047)) (node (node (lf 918828892453732493) (lf 1026927927625547800) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11342766217) (lf 6936669403027247153164) (lf 11342766217) (lf 11342766217)) (lf 98531217821735768159698950) (lf 1007733)) (node (node (lf 10268893331) (lf 954873085252239432) (lf 10268893331) (lf 10268893331)) (node (lf 35737416622121) (lf 96767358402586) (lf 35737416622121) (lf 35737416622121)) (lf 13893165199) (lf 210015244730430)) (node (node (lf 121506840682637) (lf 1080969473349779520) (lf 121506840682637) (lf 121506840682637)) (node (lf 8120639529) (lf 107764756545596) (lf 8120639529) (lf 8120639529)) (lf 16846119067) (lf 3309861))) (node (node (node (lf 1006706695) (lf 3228021) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414894044227608610) (lf 8855211866882985787432) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 17114325167) (lf 131956832239816)) (node (node (lf 88520417992845) (lf 107212853674012) (lf 88520417992845) (lf 88520417992845)) (node (lf 128655344124076) (lf 107761535320076) (lf 128655344124076) (lf 128655344124076)) (lf 110514274869385) (lf 8121131061)) (node (node (lf 10805780631) (lf 125357412778084) (lf 10805780631) (lf 10805780631)) (node (lf 132503030849705) (lf 90170691190816) (lf 132503030849705) (lf 132503030849705)) (lf 5839167571) (lf 139654890127584)) (node (node (lf 105014166282395) (lf 6641602569237720039448) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325083) (lf 130855037943876) (lf 12819325083) (lf 12819325083)) (lf 121510330736797) (lf 3359035))) (node (node (node (lf 9740205143286557491204) (lf 3359103) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8412526040113757855906) (lf 7231763262812585050120) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 106115557171361) (lf 69826572574823)) (node (node (lf 114909770817673) (lf 878304193461829676) (lf 114909770817673) (lf 114909770817673)) (node (lf 103915728511117) (lf 7231844330904412749838) (lf 103915728511117) (lf 103915728511117)) (lf 1646729) (lf 25233924152)) (node (node (lf 981871590655615122) (lf 1008892088102420508) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538930286629) (lf 130852622024736) (lf 33538930286629) (lf 33538930286629)) (lf 16443416773) (lf 3227913)) (node (node (lf 53328528793625) (lf 7822194192156302082076) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723839311901) (lf 130856648556636) (lf 68723839311901) (lf 68723839311901)) (lf 123709890896033) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3342685) (lf 1335429) (lf 1335429)) (node (lf 123708011454621) (lf 837755300651417628) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472861) (lf 125909316706469)) (node (node (lf 122891) (lf 125357412974692) (lf 122891) (lf 122891)) (node (lf 1384489) (lf 114358336749576) (lf 1384489) (lf 1384489)) (lf 11953940559313576148996) (lf 202317723713584)) (node (node (lf 5704491033) (lf 878307492936286266) (lf 5704491033) (lf 5704491033)) (node (lf 131403519221903) (lf 120955809267726) (lf 131403519221903) (lf 131403519221903)) (lf 14832738445) (lf 1711436585662906428)) (node (node (lf 51131384602653) (lf 837765197866680366) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564823) (lf 107763951239216) (lf 1564823) (lf 1564823)) (lf 123159665344664) (lf 3490073))) (node (node (node (lf 4630618117) (lf 3441003) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 1026906485001322524) (lf 1368227) (lf 1368227)) (lf 8523341883) (lf 131407143297191)) (node (node (lf 9961593105863866925062) (lf 878288799225069596) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101716168319113) (lf 6936696424625011425292) (lf 101716168319113) (lf 101716168319113)) (lf 8486430125394151096454) (lf 1666398940121808978)) (node (node (lf 10671546515) (lf 1035937878545055816) (lf 10671546515) (lf 10671546515)) (node (lf 62125695672361) (lf 7305793443383040573466) (lf 62125695672361) (lf 62125695672361)) (lf 1513262256791076936) (lf 140204578824383)) (node (node (lf 990879889489084556) (lf 1080973871396290632) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12416622745) (lf 120958896275516) (lf 12416622745) (lf 12416622745)) (lf 53332555816989) (lf 3457321))) (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (node (lf 99517145063587) (lf 7379508371979579588652) (lf 99517145063587) (lf 99517145063587)) (lf 11806208975238779568176) (lf 131956832010408)) (node (node (lf 97316511015049) (lf 878297595452440606) (lf 97316511015049) (lf 97316511015049)) (node (lf 33538393350181) (lf 108861046964236) (lf 33538393350181) (lf 33538393350181)) (lf 1646791) (lf 7852564565)) (node (node (lf 12416458905) (lf 138551552344184) (lf 12416458905) (lf 12416458905)) (node (lf 97318390276241) (lf 8117414157129253093408) (lf 97318390276241) (lf 97318390276241)) (lf 14698602707) (lf 139654084690112)) (node (node (lf 105014032031887) (lf 6420223628153316507676) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222026805) (lf 120959567364166) (lf 35738222026805) (lf 35738222026805)) (lf 9298167940976811344028) (lf 3277117))) (node (node (node (lf 84122371432583) (lf 3473791) (lf 84122371432583) (lf 84122371432583)) (node (lf 8412526040113757855876) (lf 84671522357256) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12953559201) (lf 61030076833839)) (node (node (lf 7674566190327676371080) (lf 963877534184423468) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 26941189316623) (lf 87970459942926) (lf 26941189316623) (lf 26941189316623)) (lf 1695949) (lf 8523833403)) (node (node (lf 1286173) (lf 1134992877669023772) (lf 1286173) (lf 1286173)) (node (lf 103916265447589) (lf 103365099356196) (lf 103916265447589) (lf 103916265447589)) (lf 188022327492630) (lf 3244301)) (node (node (lf 53330676293657) (lf 774704905868115996) (lf 53330676293657) (lf 53330676293657)) (lf 95507501207548606221221916) (lf 1843361) (lf 3457353)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 8264866511433774596240) (lf 8265096193911231774748) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 7084401006900703232156) (lf 134705543946405)) (node (node (lf 1206988890263601156) (lf 138551552508028) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 26940786647049) (lf 130851011411976) (lf 26940786647049) (lf 26940786647049)) (lf 7822338331541218279556) (lf 16175194289)) (node (node (lf 10182981046451145162756) (lf 1008913531397734458) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 16040583343) (lf 6936696432321592819738) (lf 16040583343) (lf 16040583343)) (lf 5436465167) (lf 16980549853)) (node (node (lf 51131384569869) (lf 1080962876280012852) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543157) (lf 8117504237917893689392) (lf 4362543157) (lf 4362543157)) (lf 1794139) (lf 3326235))) (node (node (node (lf 9463472261) (lf 3441009) (lf 9463472261) (lf 9463472261)) (node (lf 29139809902627) (lf 9298239962830412316700) (lf 29139809902627) (lf 29139809902627)) (lf 12953575611) (lf 15504023721)) (node (node (lf 96217938927759) (lf 878300893853155356) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879653513) (lf 90169349013516) (lf 11879653513) (lf 11879653513)) (lf 44535120453701) (lf 2056419)) (node (node (lf 14429642887) (lf 1144024269602144328) (lf 14429642887) (lf 14429642887)) (node (lf 11216124826914795126824) (lf 8781541976481743814682) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 123709085524113) (lf 17114833089)) (node (node (lf 1302559) (lf 1135023663994601556) (lf 1302559) (lf 1302559)) (node (lf 864792845361676440) (lf 108864805060676) (lf 864792845361676440) (lf 864792845361676440)) (lf 68725718556701) (lf 3211569))) (node (node (node (lf 10134610055) (lf 3539321) (lf 10134610055) (lf 10134610055)) (node (lf 95119098552453) (lf 7379562415175108132908) (lf 95119098552453) (lf 95119098552453)) (lf 11806208974138999439392) (lf 16040943843)) (node (node (lf 114910844559503) (lf 954870333990141982) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879686309) (lf 120955675049996) (lf 11879686309) (lf 11879686309)) (lf 14027399365) (lf 16980549845)) (node (node (lf 32437673631771) (lf 774702708455473176) (lf 32437673631771) (lf 32437673631771)) (node (lf 132504104607889) (lf 107762877497376) (lf 132504104607889) (lf 132504104607889)) (lf 64327672045637) (lf 3227907)) (node (node (lf 855771900802187406) (lf 8855193845887406506012) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 33539064504365) (lf 120960238452816) (lf 33539064504365) (lf 33539064504365)) (lf 1843297) (lf 3408193))) (node (node (node (lf 110511187370117) (lf 107212853870620) (lf 110511187370117) (lf 110511187370117)) (node (lf 6912548903) (lf 90169080578056) (lf 6912548903) (lf 6912548903)) (lf 12953460897) (lf 132507192058031)) (node (node (lf 7674638256168252833928) (lf 900827139535339566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 61026049777679) (lf 8781442890692871716878) (lf 61026049777679) (lf 61026049777679)) (lf 1695939) (lf 16980599003)) (node (node (lf 51129505521691) (lf 837761899331797032) (lf 51129505521691) (lf 51129505521691)) (node (lf 134153036562613) (lf 108862657576996) (lf 134153036562613) (lf 134153036562613)) (lf 118211594469526) (lf 3162383)) (node (node (lf 10625756967207516209176) (lf 7379481341585722294300) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 106115557187741) (lf 7181492323) (lf 3342667))))) (node (node (node (node (node (lf 286725) (lf 3293521) (lf 286725) (lf 286725)) (node (lf 106113677910169) (lf 9297942725255005323292) (lf 106113677910169) (lf 106113677910169)) (lf 103916399599773) (lf 8634112179769926238370)) (node (node (lf 6198790635083801870468) (lf 107214464483380) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15503532199) (lf 8781442887394336833544) (lf 15503532199) (lf 15503532199)) (lf 1630403) (lf 8855513644349823500462)) (node (node (lf 10403111059) (lf 900827139937992756) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 107761669537806) (lf 12819243183) (lf 12819243183)) (lf 1925339) (lf 16846119099)) (node (node (lf 51129237069837) (lf 900814493138354220) (lf 51129237069837) (lf 51129237069837)) (node (lf 516135) (lf 8781641061171104284708) (lf 516135) (lf 516135)) (lf 14430052505) (lf 3326223))) (node (node (node (lf 1089541) (lf 3457381) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 9371909845535072895004) (lf 1335331) (lf 1335331)) (lf 1564735) (lf 1612345298024710182)) (node (node (lf 774704907479523460) (lf 878307490654584856) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318121824421) (lf 8781289767206029213708) (lf 97318121824421) (lf 97318121824421)) (lf 56630687899719) (lf 1974449)) (node (node (lf 2080579607) (lf 900827140743299136) (lf 2080579607) (lf 2080579607)) (node (lf 1450033) (lf 90170288537626) (lf 1450033) (lf 1450033)) (lf 16040730831) (lf 2089087)) (node (node (lf 121506572230797) (lf 1135009370343440442) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362543129) (lf 1441840) (lf 4362543129) (lf 4362543129)) (lf 16846135515) (lf 3522851))) (node (node (node (lf 13221798021) (lf 3391859) (lf 13221798021) (lf 13221798021)) (node (lf 55528894308389) (lf 7822176178857304195102) (lf 55528894308389) (lf 55528894308389)) (lf 12819325087) (lf 16175112361)) (node (node (lf 927837191354318991) (lf 1008913529384468508) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12550774947) (lf 8117414146134136815628) (lf 12550774947) (lf 12550774947)) (lf 1477224663142154248) (lf 8389599349)) (node (node (lf 3825410057) (lf 1135023667417153620) (lf 3825410057) (lf 3825410057)) (node (lf 97318524526737) (lf 1261594) (lf 97318524526737) (lf 97318524526737)) (lf 8855446076609906966672) (lf 16980517057)) (node (node (lf 10551816850933027127318) (lf 131951059992688) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12819341499) (lf 8781641078763290329156) (lf 12819341499) (lf 12819341499)) (lf 139103053766813) (lf 3424567))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 7674476113383164837896) (lf 125906229502117) (lf 125906229502117)) (lf 12953575601) (lf 1957999)) (node (node (lf 114909770817677) (lf 1026927928699289640) (lf 114909770817677) (lf 114909770817677)) (node (lf 12684992653) (lf 7674539167076483022862) (lf 12684992653) (lf 12684992653)) (lf 1712329) (lf 1135041811574325428)) (node (node (lf 102814874558611) (lf 837755302262030364) (lf 102814874558611) (lf 102814874558611)) (node (lf 8855301943827497287824) (lf 8781641058972081029152) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 121510330785989) (lf 3383707)) (node (node (lf 35736342749213) (lf 6641602571436743295004) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738221977629) (lf 130855843250256) (lf 35738221977629) (lf 35738221977629)) (lf 1843421) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677893785) (lf 8264979100320919928860) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472885) (lf 1603345245797105700)) (node (node (lf 7379454317793767399558) (lf 116561319952468) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15503581351) (lf 107761266884616) (lf 15503581351) (lf 15503581351)) (lf 55531042054213) (lf 1974385)) (node (node (lf 5704458259) (lf 107214464286772) (lf 5704458259) (lf 5704458259)) (node (lf 131403519221927) (lf 8117504219226196017166) (lf 131403519221927) (lf 131403519221927)) (lf 14027432077) (lf 1711436586065756220)) (node (node (lf 6241394717) (lf 1080958478233501740) (lf 6241394717) (lf 6241394717)) (node (lf 1515687) (lf 103365904662576) (lf 1515687) (lf 1515687)) (lf 15101141145) (lf 3277077))) (node (node (node (lf 4630585349) (lf 3457383) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 9298167905236374257692) (lf 11208532131) (lf 11208532131)) (lf 8523358271) (lf 16040911015)) (node (node (lf 918828892453707908) (lf 1080971123154092056) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101716705222821) (lf 8117261023746805940236) (lf 101716705222821) (lf 101716705222821)) (lf 127008023109831) (lf 1007715)) (node (node (lf 10671562903) (lf 963880284506996808) (lf 10671562903) (lf 10671562903)) (node (lf 62125695688745) (lf 96767358402586) (lf 62125695688745) (lf 62125695688745)) (lf 16040714383) (lf 210015244632126)) (node (node (lf 121508719763613) (lf 1008916277358231624) (lf 121508719763613) (lf 121508719763613)) (node (lf 8120639513) (lf 8117459208518689669180) (lf 8120639513) (lf 8120639513)) (lf 1810525) (lf 3375401))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 88255274378863047984037892) (lf 7084333443002902364200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17114325151) (lf 131956832239784)) (node (node (lf 97316511015053) (lf 1135014318951071772) (lf 97316511015053) (lf 97316511015053)) (node (lf 128655344107682) (lf 107761535320076) (lf 128655344107682) (lf 128655344107682)) (lf 14027399367) (lf 8389566565)) (node (node (lf 10268893321) (lf 1135032463510175844) (lf 10268893321) (lf 10268893321)) (node (lf 106114751783057) (lf 8117360113933724549152) (lf 106114751783057) (lf 106114751783057)) (lf 6107619411) (lf 139654890127552)) (node (node (lf 88521357582479) (lf 8264852999531353325596) (lf 88521357582479) (lf 88521357582479)) (node (lf 16845856923) (lf 114362497499206) (lf 16845856923) (lf 16845856923)) (lf 139103053717661) (lf 3440955))) (node (node (node (lf 9740205152082650513412) (lf 3383707) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8412490009117514285188) (lf 8117206978352254140424) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12953559225) (lf 62129856897071)) (node (node (lf 114910844559497) (lf 878307491996762156) (lf 114910844559497) (lf 114910844559497)) (node (lf 103915460010125) (lf 7305631307199385174030) (lf 103915460010125) (lf 103915460010125)) (lf 745551) (lf 2056315)) (node (node (lf 981886983952629915) (lf 1026906486611935260) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094074917) (lf 8117360116132747804708) (lf 4094074917) (lf 4094074917)) (lf 134705007206597) (lf 3326217)) (node (node (lf 53330676293663) (lf 8264916049926136627228) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570810925) (lf 1949806) (lf 68723570810925) (lf 68723570810925)) (lf 15101304993) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 106113677861009) (lf 9297996768450533867548) (lf 106113677861009) (lf 106113677861009)) (lf 139100905971885) (lf 16443547845)) (node (node (lf 221195) (lf 126456924602470) (lf 221195) (lf 221195)) (node (lf 22542605918217) (lf 120955406614536) (lf 22542605918217) (lf 22542605918217)) (lf 11953940565910645915652) (lf 202317723467824)) (node (node (lf 5704687641) (lf 900827140340645946) (lf 5704687641) (lf 5704687641)) (node (lf 11745419407) (lf 1163278) (lf 11745419407) (lf 11745419407)) (lf 1695823) (lf 16980599005)) (node (node (lf 4093878285) (lf 900818891184865332) (lf 4093878285) (lf 4093878285)) (node (lf 1368215) (lf 8117459201921619902512) (lf 1368215) (lf 1368215)) (lf 117661972889752) (lf 3162395))) (node (node (node (lf 303109) (lf 3539307) (lf 303109) (lf 303109)) (node (lf 1859747) (lf 9298185919634883772444) (lf 1859747) (lf 1859747)) (lf 4228243487) (lf 1071983720075411622)) (node (node (lf 9961593105864873598986) (lf 878294296783290396) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416524453) (lf 7674566187574735667212) (lf 12416524453) (lf 12416524453)) (lf 8486466154191170060422) (lf 2056437)) (node (node (lf 14429642899) (lf 1080973874818842696) (lf 14429642899) (lf 14429642899)) (node (lf 62126769446957) (lf 107762474844186) (lf 62126769446957) (lf 62126769446957)) (lf 1513271052884099144) (lf 140204511707326)) (node (node (lf 990895282853224602) (lf 109960827437128) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12953526441) (lf 1540156) (lf 12953526441) (lf 12953526441)) (lf 68725987057749) (lf 3359023))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 125905424130211) (lf 8264952087519248678956) (lf 125905424130211) (lf 125905424130211)) (lf 11806208975238779568160) (lf 131956697792680)) (node (node (lf 114908697059465) (lf 878300893987373086) (lf 114908697059465) (lf 114908697059465)) (node (lf 26941055082509) (lf 8117504218126684389388) (lf 26941055082509) (lf 26941055082509)) (lf 13490512009) (lf 7852564533)) (node (node (lf 12416393353) (lf 139651063988344) (lf 12416393353) (lf 12416393353)) (node (lf 132503030833321) (lf 103364830920736) (lf 132503030833321) (lf 132503030833321)) (lf 14430134419) (lf 138554573062336)) (node (node (lf 7010483411371519295630) (lf 7379454319987958022172) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738222026797) (lf 1622086) (lf 35738222026797) (lf 35738222026797)) (lf 9298167940976811278492) (lf 3309885))) (node (node (node (lf 110511187370119) (lf 3506559) (lf 110511187370119) (lf 110511187370119)) (node (lf 1368103) (lf 84671522357256) (lf 1368103) (lf 1368103)) (lf 106115288670369) (lf 69826438291503)) (node (node (lf 7674638247921714299016) (lf 1026927928967725100) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 34637904994319) (lf 90169483231246) (lf 34637904994319) (lf 34637904994319)) (lf 1679555) (lf 8255266875)) (node (node (lf 2214830107) (lf 1144000076923781148) (lf 2214830107) (lf 2214830107)) (node (lf 134702859460773) (lf 107763145932836) (lf 134702859460773) (lf 134702859460773)) (lf 188022327394326) (lf 3260685)) (node (node (lf 10625612834976808796184) (lf 9297933718055750565916) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 95509714830349899516968988) (lf 15101206689) (lf 3490121)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624773784) (lf 8412670146501176623132) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 9298023808194401697948) (lf 1099004218327990436)) (node (node (lf 1206988891270258698) (lf 139651064135806) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 31338833158153) (lf 130851011411976) (lf 31338833158153) (lf 31338833158153)) (lf 8412634141899923931268) (lf 16175194321)) (node (node (lf 10182981059645553180690) (lf 1026927929907249210) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 16040452239) (lf 8117288053041151606810) (lf 16040452239) (lf 16040452239)) (lf 7449731143) (lf 16980549821)) (node (node (lf 88521223397517) (lf 954865385248292922) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825639465) (lf 114361021104176) (lf 3825639465) (lf 3825639465)) (lf 6241869907) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (node (lf 55528088969251) (lf 9372026939125384740892) (lf 55528088969251) (lf 55528088969251)) (lf 12953575599) (lf 16175128777)) (node (node (lf 113811198828687) (lf 878304192388087836) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416524425) (lf 90169349013516) (lf 12416524425) (lf 12416524425)) (lf 40136939708425) (lf 2056403)) (node (node (lf 7895918115861830975622) (lf 1008922877850550356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11216124835161333678124) (lf 114359544709146) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 132505178546321) (lf 17114734817)) (node (node (lf 18144022454295) (lf 1008923973939626070) (lf 18144022454295) (lf 18144022454295)) (node (lf 1531963) (lf 114362363281476) (lf 1531963) (lf 1531963)) (lf 12839366271999406669852) (lf 3309873))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 125905692598437) (lf 8855337969871575646252) (lf 125905692598437) (lf 125905692598437)) (lf 106115691421873) (lf 16846282987)) (node (node (lf 88520417976457) (lf 1035935127282958366) (lf 88520417976457) (lf 88520417976457)) (node (lf 12685025453) (lf 120955675049996) (lf 12685025453) (lf 12685025453)) (lf 114912455598217) (lf 16980549813)) (node (node (lf 85231410240267290920763402) (lf 900803498022076440) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7084346957107568115856) (lf 108862389141536) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6241820741) (lf 3252619)) (node (node (lf 855771900802154638) (lf 756690507358601244) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723570860085) (lf 120960238452816) (lf 68723570860085) (lf 68723570860085)) (lf 53332555735073) (lf 3440961))) (node (node (node (lf 92919001391241) (lf 107212988088350) (lf 92919001391241) (lf 92919001391241)) (node (lf 3154436131) (lf 7231916385199915925512) (lf 3154436131) (lf 3154436131)) (lf 7121298999747529801888) (lf 140203907735727)) (node (node (lf 1204243) (lf 954870335063883822) (lf 1204243) (lf 1204243)) (node (lf 61027123585039) (lf 8117414147233648443406) (lf 61027123585039) (lf 61027123585039)) (lf 1794255) (lf 16980598971)) (node (node (lf 1946378253) (lf 900812294115098664) (lf 1946378253) (lf 1946378253)) (node (lf 134152768102564) (lf 8117504231320823922724) (lf 134152768102564) (lf 134152768102564)) (lf 15101255893) (lf 3211535)) (node (node (lf 88521357631641) (lf 7822203199355556839452) (lf 88521357631641) (lf 88521357631641)) (lf 139101174472891) (lf 6913024035) (lf 3178833))))) (node (node (node (node (node (lf 155655) (lf 3342673) (lf 155655) (lf 155655)) (node (lf 106113677910161) (lf 9371729701549977747484) (lf 106113677910161) (lf 106113677910161)) (lf 139100906021021) (lf 1876069)) (node (node (lf 7379382255801213173892) (lf 107214867136570) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745419427) (lf 103363220307976) (lf 11745419427) (lf 11745419427)) (lf 1728707) (lf 9372026984762365821102)) (node (node (lf 14161240211) (lf 954870335466537012) (lf 14161240211) (lf 14161240211)) (node (lf 11879702671) (lf 8117459183229922230286) (lf 11879702671) (lf 11879702671)) (lf 1053962173398220994) (lf 9372081034554964132026)) (node (node (lf 51131384569883) (lf 954857688666898476) (lf 51131384569883) (lf 51131384569883)) (node (lf 319511) (lf 1343524) (lf 319511) (lf 319511)) (lf 15101239497) (lf 3178773))) (node (node (node (lf 872488965) (lf 3359079) (lf 872488965) (lf 872488965)) (node (lf 2617548835) (lf 8486511165991677591580) (lf 2617548835) (lf 2617548835)) (lf 4362592315) (lf 16040911075)) (node (node (lf 918820095555379332) (lf 900827138058944536) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11342766245) (lf 5903651734897633214476) (lf 11342766245) (lf 11342766245)) (lf 98530627489893313900199942) (lf 16174948529)) (node (node (lf 5838675991) (lf 954870336271843392) (lf 5838675991) (lf 5838675991)) (node (lf 26941189365801) (lf 7231916395095520575514) (lf 26941189365801) (lf 26941189365801)) (lf 14027448463) (lf 210015244730478)) (node (node (lf 121508719730843) (lf 900825488254632000) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120705081) (lf 130853695766576) (lf 8120705081) (lf 8120705081)) (lf 14832853147) (lf 3195173))) (node (node (node (lf 882795696314450053) (lf 3473779) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 55528894341157) (lf 954849990474891294) (lf 55528894341157) (lf 55528894341157)) (lf 17114325179) (lf 15369576617)) (node (node (lf 927837191354310790) (lf 1026927927893983260) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 102266259734690) (lf 103363488743436) (lf 102266259734690) (lf 102266259734690)) (lf 13490512069) (lf 8121131109)) (node (node (lf 10330428900450345598984) (lf 1135024766928781398) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751783081) (lf 130852219371546) (lf 106114751783081) (lf 106114751783081)) (lf 8855446076609906933904) (lf 16980385985)) (node (node (lf 88521357615255) (lf 138548129792120) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685107355) (lf 1605700) (lf 12685107355) (lf 12685107355)) (lf 139103322218709) (lf 3473719))) (node (node (node (lf 40134926082057) (lf 3441021) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905692565637) (lf 76974940848136) (lf 125905692565637) (lf 125905692565637)) (lf 12953575585) (lf 62129856929895)) (node (node (lf 114910844559501) (lf 1135014319756378152) (lf 114910844559501) (lf 114910844559501)) (node (lf 103915728511141) (lf 84671925010446) (lf 103915728511141) (lf 103915728511141)) (lf 14027399305) (lf 25233924212)) (node (node (lf 102815008776339) (lf 900805697045331996) (lf 102815008776339) (lf 102815008776339)) (node (lf 8855301943827363070096) (lf 1310752) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 14832804037) (lf 3178761)) (node (node (lf 53328528793629) (lf 6862963500321660567580) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723839311925) (lf 1802332) (lf 68723839311925) (lf 68723839311925)) (lf 15101304993) (lf 3227973)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 106113677893777) (lf 8412553052910864777244) (lf 106113677893777) (lf 106113677893777)) (lf 106115557073053) (lf 15369789637)) (node (node (lf 7379454317793767399556) (lf 117660831580246) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15503515783) (lf 107761266884616) (lf 15503515783) (lf 15503515783)) (lf 11953940565910847266882) (lf 62129856716849)) (node (node (lf 5704491027) (lf 1135014320561684532) (lf 5704491027) (lf 5704491027)) (node (lf 105015240155279) (lf 114358739402766) (lf 105015240155279) (lf 105015240155279)) (lf 14832738501) (lf 14020088513050675216444)) (node (node (lf 33537319477261) (lf 94567664648236) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515671) (lf 8117450194722365145136) (lf 1515671) (lf 1515671)) (lf 123159665344712) (lf 3326229))) (node (node (node (lf 106501) (lf 3506535) (lf 106501) (lf 106501)) (node (lf 1351843) (lf 9371954881531346681884) (lf 1351843) (lf 1351843)) (lf 4228341807) (lf 15503777959)) (node (node (lf 1171471) (lf 107212585238552) (lf 1171471) (lf 1171471)) (node (lf 97318121808009) (lf 84671790792716) (lf 97318121808009) (lf 97318121808009)) (lf 8486466157489772093634) (lf 1007699)) (node (node (lf 10268893319) (lf 1008916280780783688) (lf 10268893319) (lf 10268893319)) (node (lf 62126769446959) (lf 8117414153830718210074) (lf 62126769446959) (lf 62126769446959)) (lf 1712209) (lf 17114816751)) (node (node (lf 121508719730829) (lf 1026930675867746376) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953526453) (lf 108864268189756) (lf 12953526453) (lf 12953526453)) (lf 53332555817045) (lf 3408169))) (node (node (node (lf 1543626759) (lf 3375481) (lf 1543626759) (lf 1543626759)) (node (lf 88255274414894044026257412) (lf 7822257249148155150376) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1581121) (lf 1080990369708572840)) (node (node (lf 114908697059469) (lf 1144021518205829148) (lf 114908697059469) (lf 114908697059469)) (node (lf 128655344124066) (lf 8117459182130410602508) (lf 128655344124066) (lf 128655344124066)) (lf 14027399367) (lf 8389566549)) (node (node (lf 101715631349897) (lf 1144039662764933220) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030849681) (lf 96767761055776) (lf 132503030849681) (lf 132503030849681)) (lf 14430150867) (lf 139654889996480)) (node (node (lf 105014166282383) (lf 9371657643955939688476) (lf 105014166282383) (lf 105014166282383)) (node (lf 1126004373065261210) (lf 114362497499206) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 9298167940976811344076) (lf 3522875))) (node (node (node (lf 9740205152083657170950) (lf 3408255) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8412526037914533249156) (lf 78074452492296) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557105825) (lf 69826572574767)) (node (node (lf 114910844690577) (lf 900827139401121836) (lf 114910844690577) (lf 114910844690577)) (node (lf 846773498580074636) (lf 7674566188674247294990) (lf 846773498580074636) (lf 846773498580074636)) (lf 647179) (lf 8523849851)) (node (node (lf 981886983818403986) (lf 1080949682140479516) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 7852171301) (lf 96768029491236) (lf 7852171301) (lf 7852171301)) (lf 1098999269653364932) (lf 3178765)) (node (node (lf 53328528777241) (lf 8412490002516081475612) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810909) (lf 1843409) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 123708011454617) (lf 9371783744745506291740) (lf 123708011454617) (lf 123708011454617)) (lf 139100905971869) (lf 16443547813)) (node (node (lf 1155085) (lf 131954482741360) (lf 1155085) (lf 1155085)) (node (lf 26940786663433) (lf 120955406614536) (lf 26940786663433) (lf 26940786663433)) (lf 125908377182341) (lf 1974511)) (node (node (lf 5704687645) (lf 954870335869190202) (lf 5704687645) (lf 5704687645)) (node (lf 16040452263) (lf 130851414065166) (lf 16040452263) (lf 16040452263)) (lf 5436465223) (lf 16980598973)) (node (node (lf 6241361933) (lf 954862086713409588) (lf 6241361933) (lf 6241361933)) (node (lf 104465954029718) (lf 108863462883376) (lf 104465954029718) (lf 104465954029718)) (lf 123159665246360) (lf 3195163))) (node (node (node (lf 565253) (lf 3285391) (lf 565253) (lf 565253)) (node (lf 1351717) (lf 9371972895929856196636) (lf 1351717) (lf 1351717)) (lf 8523341871) (lf 16175128805)) (node (node (lf 87420906365063) (lf 878296495806578716) (lf 87420906365063) (lf 87420906365063)) (node (lf 11342749833) (lf 8117288045344570212364) (lf 11342749833) (lf 11342749833)) (lf 8486466157489704943750) (lf 2007267)) (node (node (lf 10671546503) (lf 109964249989192) (lf 10671546503) (lf 10671546503)) (node (lf 62126769446953) (lf 107762474844186) (lf 62126769446953) (lf 62126769446953)) (lf 1513271053890756686) (lf 17114833137)) (node (node (lf 990895282651873420) (lf 1144024266179592264) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526425) (lf 130854501072956) (lf 12953526425) (lf 12953526425)) (lf 53332555767837) (lf 3440943))) (node (node (node (lf 11208302727) (lf 3473785) (lf 11208302727) (lf 11208302727)) (node (lf 99517413499043) (lf 8855247897879028072492) (lf 99517413499043) (lf 99517413499043)) (lf 11806208975238779502624) (lf 1925227)) (node (node (lf 97317584773263) (lf 878304192522305566) (lf 97317584773263) (lf 97317584773263)) (node (lf 33538393350157) (lf 114358605185036) (lf 33538393350157) (lf 33538393350157)) (lf 13490512009) (lf 112434676557187076642734132)) (node (node (lf 828750302635278472) (lf 1144052856904466556) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751766673) (lf 8117450185926272122912) (lf 106114751766673) (lf 106114751766673)) (lf 8043744303020015894674) (lf 3162371)) (node (node (lf 720663361889681550) (lf 7822176177757792567324) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 35738222026781) (lf 130855172161606) (lf 35738222026781) (lf 35738222026781)) (lf 9298154428528259072156) (lf 3350935))) (node (node (node (lf 84122371432581) (lf 3539327) (lf 84122371432581) (lf 84122371432581)) (node (lf 2751782947) (lf 87970057289736) (lf 2751782947) (lf 2751782947)) (lf 12953526449) (lf 110620845065368920025317422)) (node (node (lf 7674638256168252850316) (lf 107213927415852) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 61027123601455) (lf 96766553096206) (lf 61027123601455) (lf 61027123601455)) (lf 1794253) (lf 17114833147)) (node (node (lf 18143888236557) (lf 756691608480841758) (lf 18143888236557) (lf 18143888236557)) (node (lf 103366442524836) (lf 107763145932836) (lf 103366442524836) (lf 103366442524836)) (lf 14430134471) (lf 3293453)) (node (node (lf 10625756950164884652056) (lf 9371720694350722990108) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115557187765) (lf 6913040483) (lf 3162443)))) (node (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624773776) (lf 954848890963263516) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9298023808194401632412) (lf 1892455)) (node (node (lf 9887652997285959254020) (lf 878287699444989976) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 10920724719606218145828) (lf 8117206980551277395980) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 8412670170696942895236) (lf 16175194289)) (node (node (lf 10182981059645553131524) (lf 107214866939962) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 131403384938639) (lf 87971265249306) (lf 131403384938639) (lf 131403384938639)) (lf 5302181903) (lf 16980353213)) (node (node (lf 103914654638235) (lf 1008908580776837178) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825639449) (lf 114361021104176) (lf 3825639449) (lf 3825639449)) (lf 8255152219) (lf 3211553))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 55528357404707) (lf 1134992876326813724) (lf 55528357404707) (lf 55528357404707)) (lf 12953575583) (lf 16175128745)) (node (node (lf 783713206245908614) (lf 878307490923020316) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 6789194545579406164104) (lf 8117360102938608271372) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 44535120453641) (lf 1859795)) (node (node (lf 1253401) (lf 1026937276360065108) (lf 1253401) (lf 1253401)) (node (lf 11216124835161333661736) (lf 114359544709146) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 8855446076609906966728) (lf 17114734785)) (node (node (lf 18144022454287) (lf 1035951069262037088) (lf 18144022454287) (lf 18144022454287)) (node (lf 1414197357364871227) (lf 114362363281476) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 12839492372788973043740) (lf 3391797))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 99517145063557) (lf 7379562416274619760686) (lf 99517145063557) (lf 99517145063557)) (lf 106115691421857) (lf 1958123)) (node (node (lf 97316510998665) (lf 1135014319085289502) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879686285) (lf 1146892) (lf 11879686285) (lf 11879686285)) (lf 1646789) (lf 16443547861)) (node (node (lf 85232590831888008332066826) (lf 774704907478728732) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8855301943827497320616) (lf 114359947362336) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 7852433477) (lf 3326211)) (node (node (lf 855771350710796430) (lf 9297915703657241051164) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723570860077) (lf 8781641085360360095824) (lf 68723570860077) (lf 68723570860077)) (lf 193520556802128) (lf 3522881))) (node (node (node (lf 110511187435657) (lf 107213659177000) (lf 110511187435657) (lf 110511187435657)) (node (lf 6912532515) (lf 8117360100739585015816) (lf 6912532515) (lf 6912532515)) (lf 565315) (lf 140203773452463)) (node (node (lf 188435) (lf 1135014320159031342) (lf 188435) (lf 188435)) (node (lf 11142112670088899641358) (lf 103363622961166) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 1925327) (lf 17114816747)) (node (node (lf 4093878299) (lf 810742500590780460) (lf 4093878299) (lf 4093878299)) (node (lf 134153036538020) (lf 114360215797796) (lf 134153036538020) (lf 134153036538020)) (lf 14430150857) (lf 3244303)) (node (node (lf 88521357631633) (lf 8412499009715336232988) (lf 88521357631633) (lf 88521357631633)) (lf 103916399665325) (lf 7181459491) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p25792 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38c2898cd8983f332c03583a9183d1ede28780e318890c061c487c510aa1edc1804d678a2606ac01d80a69abb12ec0198d5d0a6935960138d648edb1f5c3b64d659aba356a6b1c50f188935862b8813f0b21357e0d08c489abb1ffc3b880989ab712fc29a4d5982a2023e15d808d811a003c0474d578906143c2b380450935355632f8309059121160268cca8f870e2435988450f8509ce15a839684d709cc009826a9aa7017418f80c29aa31b643914d4f83a20e5a6a6c5a30d8134be6018cee979b34bc5e64d4b857a0e5a6a4c36d023d1f261c487e10f911e5e42f87969a8f0b8c6714d0b8cc2342a6a2c6550ca6180431a4c898906143c271803f1911350e241850909352c6e58d8ab3155605ec5624b1b963605dc0c88b2e96372d4c0c28b1a9a831da43b8c85f0ee134fe2f4853e9a7b120c022849c955f050c0354837840e1d4a408c811106e1fa20c3c0170181060e0c18adb030e2aba0c1c18303362d0258ec5f51a552ab618c8396954f1cc4190868683bb10fc69e81dc832711141e74179954e063c0bc819315592a9e58e819b030e2a9a58ecab703062c7269ec38f08f934ee228833c9a73198c3604d3785c634d611782cc905721544154d338cbe0b2a698c19503322b52697c51d17c534b62a786c09a2700641364789863a197c689407197aa145c5f0406f90be1e22000c071000201ba695c4e50a8d31fe3518c7e9a531dd4693c7a103f5349634c853e8f1721343c54d2390a620623cac79510ba1f8a405c85510153486117826e9a3f198c68d4d1d846a008a68dc6610d813466351853e9a2f014c06480c299df0c746774d1580a600ec06480889a270b3c00c80c69a23120c01f84e10939343e00c82ce979b2f34686c51917ad342e11a82ce9a1313a42a348b39166081c45f4cf5808233d2683c4890d81341632f8d0385c63132680c22f058d33fe117826899f7067467d80a68fa3217c3e84cfd876e11f267dc4f702d533e6008816e99ef14141674ce7808208bc67347d3906e1f4a3bcc7d70ef1323e2b385d089df13bc2768c8e99eb0b8c05647a1906e1e82679c65f19e30b3c66382ca99df197c3434ced8d2e1d4a675c82b10aa21c2674c65f0a0d339e171826899cb0314063805301f5338e18e865f1899338602980c90181337e24185110086337a63ac12918e9337e30c849c99bb197c1674cdb8a26032c66cc1ab014d335e013809a99ab08bc0114cd3835a088a668c0d7199f0c4c0614ccd86d209ba665c02700d933261e3816c8f3320dc3cc4cc7845e0bba662c22f059d330e01f808a8e2f1c5c38e86c09983016426584b2997f0b8465ec22f04d932ee34b87549973119c23c8396996f18ac26484b2996b1d5433e874e99670c7406147bd902a1ef2658c807102614cc27685bc990b00cc6424caf812200bc0c48098995b07340e78396995714440564ca9808a127a653c03f09c2127a652c6ef0cde1ca2651c3b306f53286035877b8ef621743b34c9f871e0e2c0ef47fb8ff613c264ec7e50ffd326e0198c99813614cc64bc7790fae201a637c09b0ee601b43b5c84d0ed521ae637886a992b056c1e04c938fb23246436886a991f04040af4c8d9906026a645c77d0fcb217c3f24c898ace126a643cc0b0edd321604c849119071de43eb87ea99031fc4426877e8fbf1f7c3f088688f9721b43e54c7f89ca14fa63ec151010d31ee0a8821c98f3158436041db8742076a63bc44b0d0931d6364854b0dd220266378808983f0a7c1c48c1f0f5931ce20683af18e31b741bd4c6f90da213a633c3ab18cd31b663182a28f6720fc3d94c6b8fba214e42a885298d31d8442c4c67854631963748c638f6620fc42b4c61875e0dea62fc3ab0d9609040edc6e906e21efc42841d783ae0e4c0ed4c5d83022a9a416c1f70f3f1dc442f879e8ec71d8c3ef479190aa1e42406c80d0fb720fc41647c18fb61efe43287be8ecb1d943e083888f6321543d8482790da209a41ec83f1079316e37b86c098b31b841be479382a2022a3b0c7610f25315e38186c098ab1bc41df4c5389d60222628c243053d313e4368808989b08bc1644c4b845a0a423c6c8370f1931262d3816a988f1b6c3914c458356310e02180a6988311dc23283968fcf21343f34c0180863002259c485096530fe0218511015130f617480a8987700c416a809b067630e63b8885f0f75301606080c30112021c09c84490772301261bc3090d091d7604d87730eba1f9c2494c358eea30ce41b88108f5720543d54c3185f230a2617c5250d32150a04dc091013530b601c829b097a30ae026806c9853024c0594c27860e030a612c0190026308e15d8088908b219442247ed90ba1fb2610c7a710be1da260fc86d0f813076178868d06c1306e15780889833008400c862b0965305e0a181f6982b01440594c13856e0222608c5250a85303e3b78c0d90ba1dea0a4c149072d302e42e879498131e5c42f877c8f53143405445498ee621343d445478a8e13cc2a44c078b6a1b3c387481b903a206a2a5c54b0ae5301614283969807111c38183ce84c714b4063425584aa098c0114c018a2212725ffc42b03da11625fec67f17f70a3431a4bf98af604c42cc4bf78bee18325fac0a3041606e25f9c39b048e0f8c1b842b985720aa41cb44b780c212da5f8c39b07a6114a5f7c5f70c45) (q (ReplayFast.packedGroup 6 0xa40258aaf0ed21d9c3cb8c0d09dd398e2b384c7093539862888cf49cbf0b7c0564e5d8086144472dc0df05be02a272cc0430a22159c26f849a9ca7014c7294d4b8556352a72bc155029a0e5a6bbc0c11aee030a556c315155935de2248d769cab00f402980d31835394e0698c269ca31da43b88d929c9f18645f94e4d8bca173a11dc23b0ead38d60c48e349c970c846724e4980b601741cb4e47808a13dc2d585a90c2612826a7c1d31a9d38d671a80988f0316840df878102bd391600c826e9c871a1c31b868a9c83018c1cb44ef837e13bc0584e3f9c6e1df271ec0510a3e06fc0bb8e3b8162303c04c4d83845e360a71cc04b00d5388e71180989c6f1dc46574e358ee61dac5574e3385920b341418443064538c601d80dd014d38be6418d9c9c5b1e343ba4e2b8c5e12d2714c2d50135389e11a8604811f03a40474dd7807a375a712c0d100a632ce2968cb299a314b46684e239906124a710c6e106fd387e30f86849c0b12f47024e1d8c0e124a70dc5ab079a05ba70ccda70ef601a270bc01d04d937fe16a829b1bfe211270ac2b10ca9384e2548c81182911d666b8d4119950c2e02f852b01ae217c061830b195a11d40a982229c230b4404d4dfd88fe37f2707c1c9018d38362d486c09c17035c68683131aa6073c0e68cad057211d41b24e09809a009c3b787730fda1dac3f384a9108a124c2488e078bee09ec31186d3105320a43fb860c9c0b12046fe4e038af6164a6d8c17d1b6137ee6fd80989c030b546168dff9a82335a6fec1970aba212a6fdc7730ed601aa432c52910c937e62ae811a9bef303c60a4dd5807e37526fac6e306f537ce2f987549be317cc6f7c7550ea61bdc39a4ded818607fc06347db888e1c0c39a43898fb60e226f5c0c100b60e5a6d3c5211b4d37a623f804d097a1d7c3f584909bcf36142484de587620dea0a7c5630ad61b020a4c14f0291378e3f587790131378624887ed0fc5377e22183ce9bbb1fbc3b880989bb715742484dd980820ba40524dd7856e02126eac4cb00b2021a6e9c5f30b313746080818102bd373e38281929b9b04cc09b80229b97303405847818f321e040584dc98d1a0a4c1b24dc78c56192a6e2c6df0add370e07182df1b82004c0524dc185be35526dfc62b095d36f63f185a10f4936ee24e849b0ac61b7c30786c09b73138424d4db7806a094408f86070ab212826dac4e3010d30262c084b082c334dc62682f1077a30a460481609b6736142494db18202057a6d7c151011936ae0208daa9b5b038c6d44dab85c60292621c511188536a616f8c3e9b4f012c6184d5b8462356a6d2c5711b4717cc2cb4da18ae2163a6cfc5710955186e00982c88c27184c30d86c09b3b157424a4d9b88f632ea6ccc1970139365e2d0810102c13656271808c9b27009c04c4d918a5218ac3424d65809602c26adc6110c4e1812686c0d7062614b40624cef809630a266ac4ff059132de295805f19653216295805f018d31fe0a88596983f18b41484c05805e026a5f8c2b701152f3617c8c14954f001c058486d89a612ca432c62b0965218e02f87e090bf14ac02f80c090bb01642428cd490ab009c60f484d80a63012425c09119091d76019875c9093145c6b248478a2e356a0edc6cb03b520fe16d8d90906b14b455348338bde31fa248c47f0921125623f8494891f11fc247449388fe124a255c4810955057604a815c82c302540b044a9890212a20afc09502bd02d604980b48163024c05844a78902129a412c42717e102660488098813b024404e409f8122027a411c81d179920862968cee903b145c68647e18a5232da3acc7e10eb11f3e3f087ce8f4721543d147d790aa208a3afc7d70ebd1e6e3eb879a8f1f1f5c3c747858fae1e12278c85f09e1003642f800c8f4f217c3d3480f903a203a3fac81d0fe9205641f88248fe720fc3f947f990ca218a3fbc865104108ae436822a8f6b21b43da47d5902a1f5236bc84d0dad1d6e426875a8fe321343f847a590ba1e923abc85d0ead1b5e42586d68d67212435947c7908e1aca32cc8350cb11f16419865889e31fe427847a58fee13c21c4c7c707111e8e3e2838884571e8c11547598f4a08aa006c75900191d7e3af800c8eb71d6c00647578eae003260ac51f01263052654c03f0939329e2418ca6994b10dc6524bf3890632a2257c485095d12de24284b68aaf121c2ab449b8906126a36ac6d517e512d624284b48963121425846058912181224cc4830931128624184a0893f120c24f449d8906127260cc529183135f62418d7c9aa714b46a94c01890630026c8c0d7060e072406284ff1899363e2ac85d09b1b035c6c5c05f0a56309a6c4c01d058a05ba6c3c2db189936163f287689b070b6c1364d818d4a1d4a6bfc2b104d935f6022850f0ada186c2504d7b8bce323a6a6c5a51a99335601e8cd4991f143c6474d7989e613f42e84d7786160e5a41cc815107135d609f85929ae7183c30a86c09ae30b6c183822f058e313427f86630326031211dc23b0231333e2968cce9ad3038c2898d689ab303a42758d588167014404984810ed21df43f7806b00da02c405984a7024e10d413c8c1e9adf1bf41664d6d81261da43be806b016204fc0dd821a99b3015466c446388c635ae18883649ad30b7c0554d65812235926b3c0dd1acd336602b8396988b) (ReplayFast.packedGroup 6 0xb2c78a8013045e08d4184848f06ee353438d8cb5040e096c4af895b022225fa12dc25b096f12dc5c682d916e112de16b82d516e5096e5608137958e0b4c55e413384ce169c6458133026e347438d8cc7197504de2d38c8b04ce04cc64f84f70026096c66e831706120afc7188079044611cc1774133993e14046e7844507f20b1417082dd03be088c1ca813702660afc03c802284cf322c2d3850104ce334425b8445058a37340ef44b799a2099c64584b71a3b169c2808f2f03be04dc0998f0f0582008a663c5a709ee1404103847308ce11ec05381df026e04cc663802299a3099c64585a70a0a123c6e782cd046a3cda247c5a70a0211cc38f8423083e174c371844503be04dc0998d1d1a99099e2d38c8b193e141400982671aaa0b346e784730e3e108c11185d30dc63c2c1be803d1e7203d2133c0131916169c13382dd061235c2133c48f1916169c0098f3303be04e413384730e3e088c6688f398d3a1d52668cf1f01e9099e1338cd11916169c00985051b9e337433f8e271e6f353425bc71b0ad2174a247c26719a2322c2d380130a0a028417282231b9e1cec66e85d31e1a389c798426799a2322c2d380131e66077c09c8c9f0a0a13f430382671e6a353425b86010d2e183c34282f106120b0c79b82ef1ace0284111873b0ba6194c2ac84b9091d3cde239871f06fa107279ac71b0dbe174a668c50509fa1a5c340874b0e363342799c449088a3372798c5691a99205e64888169e5f11247874f2d8a3602d2785c50509ee33d4050837d059a108c6e744b78c6212da645cf0b0ba615a46454f2b8a3614d2794c03709213c9e01e80811a413c963658e6c9e47214c41d4f218f96218278fc4eb0b2d3c760198c8d09213c6e28b853499171a5c6454f1980563c5e025806c9e2b141427b80ad00260b32784c0610965322e10e8f151e16169c2d284731d9a119c23c821b0a0a13f434283171e2e3c24166821d0a0a13f434282f108f2119c7848c8b1a93356c6a6475d88fe1d72645c21d08e611ec27e82ef1ace322c25b8cb8991714146a686050ba6322c25c85969917181c2ac85a70ace123e6458101091d322e6a4848f96722cdc573848f19163052745c04d1d6101c619e80710f7a3a2a6a4cbc7091e1f8c3f48c0d0f1a2f5460a8aff14e22bd40bf80291a913c5e2d385a508e63b3423d85a30a0a140478c857b027604d46a68235059a181401182671e2d3c662e985a70b4a11cc766847b08f2141427e8685062e3b5c2bf86531832192c15f825d05993c5e05082ee9e2b087423985a70b4a3b347858f0d1e1d3c4e19e87b918293c466068c149e1f342c6a64f0d8cfe19ec3a54f0b843a141427e871b0e761d1466886809e13140400e8019002604f41434f0799b2022a668c6271a991e262d285a709ee140427e831d19a21e246e78cf319ba004c66d4789843a3b343c44d258a4a3492782c19f1dd13c0e01d80dd010d30d60cb8ee5186a16f2780ceeb09763bfe3ff87e513791ed63da87ac9dfb014425445d990aa335a2e9c5d309ee1762277c17509dd3bee28685429df300cc74d4ef7810e02241418e569deb149c2a04ef3835e0bac0554ef1860e11bc1b14eef80a2129a426c03f099621326e8cd97023e0f742df48138b4237423cdc79b1025204624888110b793bb664b853690ab009c0258cef0162332c0358435024a0c9c13c88549dd712ec7494ee989f213dc1e3816f1dcf00741664ee5805e065c04c4ee3809a129a770cc9d09213b7e01980989dbb0f1c0b74c678d8e1b9a033c06718cd0a1e0118287072d1bee09281eb028d1be637c86fb0a0d3b6e21b87289db30c840e780c49daf135c02c88649dab12ec2994ed38906143c2834ed18a2606ac2e84ecf8cbe361a766c43b079d3b2e0ec81df03fe3b2602f852b01853b1e37787289d8b01642588583010d31a663486e89d8710b422a4ec18856115275fc50919513af620b8ca29d771b24750419382c6064a75cc42b1d6f0e9c3748eb598d61152759c5f30b253ac628d85350f0a30a26bfc0e301553436022822f0c3235fa668c3070cbe14b46688d0d0a0e00640e48d719b9e337241fc83f1ae13abe3f888469d1b06447468e929d5b113439a4c3d808230f2755c69310763aa6415880b0c461ac42b947af853e1ebc3064e0b8d36382a753c1a11d4b169c2e847af8fee1eba751c05b18813a863748c6b08a52abe0148aae9d3f3a7464b8e929d3b009c74dc19101313a6674885329d2f054c0a583969b97372c3b34e95808a1864250480788f60d9a3c2c785100d3a4e2ee85329d231db44034e8f809a38d60138e348fe31fc44004e8d992e0262745c8050a693a2664b809a9d0f16842784e85867602d43dccc0d0f7133363038ccc9d07037c6ec4e81805a147c25e8d651916124a738c6e11ce1308637e83ce849b30841264e7f89be181c6004e7b819a39ea73ec29306c139ee16f83070152030c27c8e7980320b2273bc0510a3e02c273ac579096139ce275808c9ce309941bc4ce199c2112468b4e6f85f202d2426c52b00b212cc42684b09cb700ec72d4c318a4230c2736c3a10dd139ae3f487eb0f1a1db46edcddb023526fe01b804d097a26fa734c4d310c9376e003806a9b0b156424849bf955e36144dec0371bb526b64d689bd094a26fa733c7f90e1939963c2881289df))) (q (ReplayFast.packedGroup 6 0x1c7c2ea4e51804e012c728806c9f9f0ec4370826106f93f36303841c9f971bcc39547d38fa61dd27e4c6e318c13f1e3b580689f8b22440114cfb8392067467d80a7002e13cc0604fc38cbe2f2a3d4c0e10f513f0619f8c3901393efe05a87b98f720cf27dec19101393eee0df8177016a1df43b887970132000c0ae42b3807a0dcc159826897572eac16b8acc9f730b942c84d3b85a634ea7c9c1af1f253ede0d280ac9f6b153c2bd4fb386da26627d8c0870c920212714c0311c513ebe1688ce29f5b0a9c3178c4a9dbb169c76e4fab8e421b02664c5a7034e33227d4c5e31de93e9e1cb8aad078a0b1a7d2c29b05aa0cfa7d1c373056a09a27d0c0d91de93e7e0a1829b00d134161788d049f3b369c17c8f9b8f720cea7ccc0e505ca02aa7c9c0411f253e5e28680e5014d3e562ee85369f270bb40564f91809a12fc5574c17831a305a33bc3b9057d195e32b86769ef3013425f8f789f1f0e5415f4f799ef2211a7c6c3b306ed38de71b87fe9f1701640444f8989f20b3230dc2df0c353e1e10f804b027e06ec6e5cdcb00d5344e0078d129f0b14747aa4f83807a360a7c0c52309a23dfe02c84b29eaf148c7ab4f7d858e00740b74f7b8a36012c29a8f799d2201b27bbc4bf108e3a4442247a980761ea27bac171003a0b1a7b9ccad017d3dc63be87711dc9334e2378cd2838f04140e3816a9edf0ec41bb416185c605827b6c2e11899219602f88649ed73bb47724f69807e127a7b3c4310f913d9621c872c8c4b17dc3124e7b878e0b2a69ec5091a79335628c85348c370334183861b0152003c0098cd50185186e18384f309f2186c73d442186d20ef438484209ec7114419f4f4d8a1a039c61e4ec589ce00ec07085231d8a3d320afc5a102f6057a6dcc03b0a2236e27b0c03b05ca1ea277bc18f013d345e01684c10921338668b8ce11ded3d7e0198490930b137c2b389849ebb012c42a8243199534fe2858d3e9eb708bc1e382cc9eb3148c2f18f57899a15027aac04d0951363e0b98d8e9ea73a5c1104f518bde151a35bc6b70add3d3e2f785989e9b143426880e10a813d2e09f82229e931afc35b8f490a1215ba7a4c6bf0d6e180424e856e9e8f132469e4f458252152a393c6ef0e4d38ae0318e2a9c8301847204f438a22126a7a0c02f0132325c78d4ea5834a3a9279fc4e5173d3cf603e83b902ad35d62b88d748f3f07ec3cf8cae9e7706540c48b549e73012c28d8e999d3201aa797cbf90b1d3c9e02684bd00d53196632829e9e1f34841774e118ee23842786c34d05913c2e0c4818b158d3bbe0bb8ede9c47017c29584b09b7f14a46df4dcf86b619526e6c7f710a1366e121824507e935c626384989a9313042994d2f801e391268ec4d30ca933b628c868f0a69334628f8eee998f146c2994ca180120922645c1950131262617180a8930b143c24c496d92ce25a4246896c8b8b1b2437445918a2606bc05644a1931214c44c2441f845a140401e805700450f3e309804509410b060258dcb00d904de25b8136846b12dc561412f8e361d52050c1ad083d011e28285910e3635242c8871f0e3604bc02385a50b4e14141778235014104be2d3850509fa0c2434f8f0f18061a1a050c3cf0591011e2c8871f0b4a169c0238ecd180633b2023c5910e36011c7878317014219fc33d8cd10ea502862d380470b221c6c787831d06362e342e28f150582141427e86970d021cec10f80a1025e322a634cdb300d52e3609681de8b8700b46d9895e8b23011c2d285a709ee31a42e18cc7171a33d45b98ca10b2234bc10a80a70026347466e4d2f89ee31a42e18b8d19ea169c2d28cc716e632842c88cb50ad23c3a650c47319412e365c6847319752e360238d9b0b4e16942c88b8d19e6347618b8cd1829632e2663c153008d3286172842298d3174c0d58c68825f1404097812b0045322e0a986e4879f0c2418d82ef079e0b32634c69d008e16942d385d31b3616441068b8d996a33ca4c3cc9d0a65257e260802d00d5256e019809a9007146c61447998a361e260258ca118511d4634b86548dcb0c5c18d83968d3b06b4318c71f0ba502de30786271c4d011e02381ad0b4e169434e831b079e1d443188325016e14140d585c50b861a5c3aa8f0d041e11e437282ef096e0ddc4c3895b022a25fa372c22f0c2e0b3432682590dc91a7631883250b4e169402381ad0356171434e4751808e06ac56f469d8b2233ca345c799100518c602385c51b362e922c8cc031d9a1d3a247c3ad18d2051a20ec0331c450b1631584d30ca5099e09a8022816f02dc7878309008e06ac0d68505046a0b346a482ee84bf134c3254235846a3532099c22f007a09ba05bc4fd0a0a169c2d28047035a06ac05b85c50b86168c0c98c03079e3b343a8839307160c6c110869d0d3e35341bd868b01ea08d43008631059215ec1778f270b2102de18e8ded0032337434b8d2e808f04cc3c4813304be168c2d3850108e61c7c17082e5044608742e980d1016e073413386e30ada10740848047058a008a133c71f0ba60b94170831d1e1e0b142d185a70a02159c08480470045097e18e85a30b4e141427e82c90596006411a80c304c6081c6e7871f0846174c3718c570e9d04ce2d38c8b193e099c099895f1b9e11cc38f8423091e174c12f8b738dc60df24afc1330b4e322c64f8505059a) (q (ReplayFast.packedGroup 6 0x429456f50a7801e32ca852ca99007613ac63e50a3839a42866a581490119427e18e86849aeb1dac3f68d7490db14ac436509d8b4e071a84dc1c91abd4266370837aa1133fcc1bd86dd0ba5416e38f875494a713ac0468a53057a0dda6ebc0d100a605446eb49af935e2f82735c80f0ae5387e0168143137a15740c68e6a935f26bc82d8adf1c3e2e92840c5171a92381e0268517005a1ffc3fe88010fca1fb43b58d1709263d54703806c9c3f387c5b3507f8c0e420270fd0891532426470f8ced0946425270fcced028642443b387ed17da41fc346852d17aa0c7432f85171c3e3d5284cc8010ed6050c000909785362e1a84ad08517d941fe83f8bd4a1270a6c14b8b7b1052145c7aa5091a03e000414d8b7aa11f421c5bd4d0389f2340a846c2310c0935d67718d75203d41fe026907ea1132a646a39089211733b45f65089805a1ffc3f284930c0e20043b5814321020002843c517009a3d540368297105142168038bd4a10726f43f3880119d942061498cbd80820b8c65e410d821a1d5a414c5f71052188a4c1c45113053e8e15a83731f4609ac0128e1ca0ff211c83ec80120f71dac5574bf1807a13ac5f849af935e2f82670c43f081e11f24dbc4eb056e3452082c105004526d663182a0935f2e9482d8adf0076032402984eb1a2a021c67082ab0a2a13cc2968e5701520b444d789b18d1e2fb24d7c2930a6a26cc40286450c7e1ef44d789b513620cec63385f705e20a0442780bf104e11343118675136d41e63478896a0ef13ac3285075825a0e5a80bc4eb202d41ce1708ce2a0e304e40ec4e4b889610f43a742638a5a0c74672805304c6074c0e882ef1a960f1c16780130466392a834c5a120d141be1788ec884e709cc70b506d86d2047a835c00b023d41a60bd85bc9f6f144c7db505ba0b62f8260fc233183d098e029852d063a197c13182c903a2074c00982331a96392e725808a8c630aac3168652854f069c2f2863084e70a9c1395067820a05c282dd05b20cb12ec5ea4e4b82aa395c6a78e4aa0b7416c5f04f158aba16f267cc2e5078e068c7748f1519f202b2831c1a50b4e05b2830c5e51e61416e82d905f89822a6282ec44503b1416e25c852b19c22b7a82cc05f0a5612c42bb857919c212cc317803d056e2174045810902aa353c5568ce482cf008c18e8cdd19ca059c79981d899c3014c064803b19c1415e79885d10e423532798c5d51e62174a82ac30f018a10fc1b14e178022385a829c18f16a5108e23784229aef01746bb4b53832e06545a9505181ae0c3c0e780be8f2b26f43ca88129907320c4de504f80663a267448534a07f147477142ad855a40fa59ec5a11679413625d85348fa712ec78d41a1813e1f4c1f94187834207240c38c48a09717bc29f50498dc2328a706c5ab1c19411e0be80989bbf0b346ef82c8a08b00740b450439dda0262820c015004209a281fc37304d540f637083789bd732b46f5503b8a4e394a64ec0330976327478d4ebb874e3aea6ddc4df1b7537a60168de88f0305ec3c045758d9615d27f2c3371fc93bae28b8eea8b8713042e14eb98d8a3ae2611c4e91845023e075808e991700dc64550398d8e1ba277bc0271ded011e2f68046907f035c41f4d9d806e36721b8c3a106e133ee0658cfa9f9310b47eb4efd8a3e3bf27adc2e11eb53d860708f60816f198405b469d8bda1a72779c5131de5343616d8d0c9db314b476c4d978302365a7c9c5131f253d0e2058fc89d7b010c7a14e278cc2389a5b9c3b316e5356e36e8ebc8cb7196c6ad5037993a14d281ac7570ece01b260dc05909a2306a64ecc9d092540ce2758654a063148c2688542a05f169c0d085d48397072c664502d887a0c8a815c2b70119308e0768c22983700f460d4fdb861239ea63bcc770d013f6601e8fda811f13a404786a705763f642a35029805e0262717c0331c5e3b926c7cf5f1b1e3b7a813c47f1095409601f8f690b02022a655c0431955408e2658ca89d7f137475f5021808a398a80fc04d12bd3bfe77f8e92a03b145c25f8f549f53142c7d4501b85ba0f1418282c6983703b460d4f598a163d6280cc03d1835366617c8c3a9907320c6cc50179cae022a7decf95192e3ef263ec05301a231f280ac1cf1a95404e01f84e3184540460e38396a01f148c258500d80760b7c06f80a4a01705ac27e80c09b0b36146bc4fa189ca3e826b6c04b1ad940262ac8f1ca00f017c7344d07890e341a658c0cd199d1e3e2ee84c1005a15740a1818d19621db43c78ddaa00b137c66f4d059a0a3052801c4db200539f61788e7c986f197c34d8c36a007186469e4c118d423042800c60709313ffe2d381a11af53ff601f84cb0935398e2878e629ff71f8c3f587e7181a1db44008c2900da0cb429a4ea58a263a927fcc0430ace3d0a7fbc51b1d2539b62ac8f5e901317c42a3468980a6034c6674575824e39b440485748d071a2427f86829d9f0c247674ff58de21c3a7f6c17d03022b7258dc6cd1fd905e60bc8b1a9fe71b8c6514ff1850219b45f74fef87561ba27f6c6f107be1c327f5c3ad0b893f2e2198fca9fd304e40ef4fe78f9631527f2c3a31fc71b2c7504fe18d8a1ba27efc279053d0dc636583709fbb1b741bc4fdb855e09b27ecc21706cd3f5e377872a9fab32443954fd38ff221422a4c549049d3ade3628eb69fa3) (ReplayFast.packedGroup 6 0x18ac61b4a5f8ee21f946c745f58d4a17d40778d2a8a8b13ec27a854494a715a463c4a4d8d463d42500c5a7034e17524d9c6a30ca926c622781fa8bd3142c2f48d1892fb0b3c6858d3892cf13ac4c3495d8be61d4a40bc473033e08723eac4bd10890436086806a845708ac40f860c8f87353c64241038b4e05c2004cbe1174a040c004868f097642521f9c6d90c39050643587288207259c004814102050a6639588170bc1050625c84bb20be014c67d80d102a202340a0852b096237ac42f4141852603440298b7b18760aac15e82f11ee5040e00484c11532259c00484bb0972040c16a814120b22e1a0a0c2d505ae0b440298b5d175e2dec01e8bf1056e08bc1348155029a09b45568fa718960b1c0c486370802280419389da820725745f68519001212e44d8852b00a612cc4b3803301361ddc4ae87710ffe2fb429b85db0c5e12c42bc87750f421dcc3f3878b0faa1ef45b390591f2a2e1c5f38189020612542ac8599027e055472b8aad190a06ec21f844d03ea1d3c228871f1769040e246860b0c1225f45a289b3176a11447b18d3b06da366c13c829905ee0fcc090811f0de2050408187c29367169c02981a7078e33240b78d4f03a6004415e901693634194004497d8202046c08f81f3048a0cfa4aec00909764212436c03301363c743b787730ab235d2410c61f203920766fe8ba2801300245d24167835a174a004c96702ce2084436800916d60b545c34009a00e002440e8a5312ba413c5c5831d85aa2dea004c0330cca25f454c831d0eee1dbc3b987ab0fda1dac3f390911ebe124c369908f21260b546658009022a092218ec68d0a5a026c1948335066612dc18e865f08e61a1452f8641149925f64be895d952229ec78d8c971c5121b6410816712ce257480389b300662dac4d8809921160b5c16880330ffe20043f2876b1ebe124c303886d1bfa044c0be8bb300022cc41498e17213521b6117852b00be21b42698fa30c5e12c42bc8fa69363401c4d84bb78cc60b225b5c03319c926ce0198a9d19da1ffc3b8809b01320b5c5b5495d846e20844b381670066257440e89b30d1a1a3c5ec8a9d0be642040268e090136026416b8333176e332c23987690eaa1f9438f8f5f0b6e2faa4d9c81d006614d43ff87710136026416b8b6b17162ebc0be89b316712e2e29a87ff0fca3d7c0198771013220043b58d5e96d72a1c0be8a75136707244d7495d92ce059c4ae497d9c0e2f52410c96702ce00cc04b80fb104225f465b8ce505aa2e2c6098b4a92fb26cc40e897d14a71a3c5c58bd91c022a724bec97d1c522dac5bd49b3953226cc1688cb3063a197c73c49b38cca00cc04d8f1d0ede1dcc3f6876b0fce424424986d3211e38044d3c14316b925f63bb87730ee21ef43b587ff1e3614e45488b5d16f642440f98fa49043059c5298821094625f4347909492fb059c4b3809701f6294c410885f1d921124295805f00663394168886d09a618bc25889b30af218fc31b897d04d60cc44d38dd7875e0e5a672c09b13631dc43ff908a9043259c4d8881d006614d43ff88010ee21f943b580991ebe33944108b5d1abf044c80f4ce5995e29da529c16714a6259a4aecfaf12b9294e7d7900712bb199411b803301363c743b787730fda1dac3f384930da62a648438bd482cf33940b389671bae0544068809708fe13ac63e808d12ba004415582bd1bfa32b45d18d5f0bce2cb410d817d035a212c25b82ef022a294a672c16702a203440298ce50a561354258885f011a37ae2bc901499cb259c0b381511c4a33946f5868f171613ac2f982d5201216626f5c96702ce389440e815101a200cc29a87ff0ee21f9404c8f5f09d6044c4ae4ce59bae059a671c6070ca9059e5d28ce312ce422c3ff87711c52059c6578b4a82cf059c26a905899c7401c0b3c1671749208671b853482cf259c0b3882116ba2f64609ce3719d920860b3881d12ce13ac41089b116d7024478d8d5d0ffe1dc471481891695208601e822f056e098c346868f16d606247e6865484c700cc64e8f1b0c0e1ffc708826c82cf2f544108967012e197c275816704c62d120b3c4eb0a5a259c04b831d19ca014c6598033007a08bc6718deb18263ccc17081d102aa3cf40b3847d11f623841958924982714b44b38097063a339428b8033045e338c6f582d103a23c7464d81670ab2176c2438e02930f00f460948218a5a259c04b831d19ca2f540ac80330a2e37ac76c868d1042113427581d9029a04e42ca85970ab2176c4c38f5e9db3145c0488f1b1aba1ffc0bb87711c522d2a6f5c31d045e338c66e82d105c2300c04d88210ee21a343ff8f1a99f700f463e4cdba01633ea4b3c96717c126be7ad83c7033e14140b64967935e2b7c4b38cdb0076417a3cdcdeb0f36204a66dc4c1097231f454c4967935e2b7c8528967174932ee76c89bc92cf32ec0658cdb0082259a805c00f0022032c0e4819d2015259e0168b8717da0a6c3478ced1ef21ffc4008bd50fca1dac68b89bd00022f9c08984d30356259a66dccbb19b6420c5f64cdb99b62f9a65dc0cb214e32ec5d24ed98fd230cc6f5c5a10aba06042de4cbb99b642a434680cb1aa63b642968e971bd617cc23c9007071e1d4c65d82230e5e06a43918c470d7215ec75950a98cca381c0658cb717a9381e0168f79108e0a6c70350a5935e)))) (q (q (ReplayFast.packedGroup 6 0x23e08782bb016a1a9c04784e90066026c3b987e719c5023e35382bb01da0b441b384e9011a113c2a385db027e37f404781890f3d023e35384e901da023c2a385e316c502d60878277057617e405a908716c20624188841c950f1dcc3f3909b092502d65f0810f04ee17e46fe8a87016a2f9a543c2bb0066212c3b987710fce1ffc2498f2b0c0e416a425ccaf19162d5205ac10f04ee17e415d884b214a09dc28d82d102e606240be8b21150e02d43f14a878b4e0b44543876f0ffa331c2ed8ee91b1d2a1e28d82d1016b303405a484b8a360b44019868d1e561ffc3fe8771181a32bc04c817302fa2c8405ac5a7199202d43afc3c71ef917e66ac810e84ef09dc58786a701da13a42a385f91906178c58945f984ee2c3c27486a701da0aec04682d106c20d9c21e83031cad09de6ac8af303120aec6578771083a1ffc3039094821f2a640878b15006611fc0488325009617e43af8daf19ae3c743b787730ed61f9c036849307521b4c13b475f8d4e012c019847f064a38d46fe8b6309ca178c69f884b0a2a00cc0b9875f1b0917e619285f9009600cc23f83251c6a2d84425851b009638d46fe8b6300661d7c0be819509222c845aa81132172372a115c6a72029043e2fa810f04560c9454c85f98066026c78e87730fce124c369876b0ede11fc0488daf00963c5c1d48277821a08f413b422b821e29c458790b519aa00cc04d87730ed61f9c24986070456407c0008d1d161508ae6418b130bce3c742ac813f1ba621b4849410f95fe2a1c115810f1bfa2f72087c03308fe0c94425810f08de37f413ec195176508ae6fe8a96821f05cc28d803308fe02440258c13092612443698113021e38e43c48769001a17e411f827d04552a1e019847f064a34645438a9317620654425c41d1c0e212a543c03308fe0c94598841d10960264303876f0ee230343f687ff1e561a348538e07150e2a4416c84d31c2a29ea703c0990ee61dac3b786d30122012c7288e39021a090c7ae4b31966206545434b318a360b44019817d032a2cc42d385e70ebe3e14248475f809600cc23f80910fd61f943b68e071c723c5c11c810b0ebd3e160258173006611fc04885590226043c2e88e390f1213e43b482f1001a08941644d1b88f637ba68cc47f1a3634627aec14504ed346e168846f216e3d74168846f1a36179c28d81ad08de0b440198c131f0a124285cc1bb1991304e02587e30fd61f9c606876d1002304a7c2c04b08de00cc23f80910226043c71c8dcb0f121da40dd82f1001a08741af82250296406c15c4d1b9a3605f453a4f5d80661a3434d8f85083a02643b787730ee230343b587ff1e562a4c5f285211eb93e16168846f1f0a42de0be8d1b167d3e1634682d108de00cc79587ff10021f943b5849102fa044c71c8d1b14e92bfe5388b0f216a335485b8aff032a0b64645841d15ea1dbc30382b11d9e1fb458c86550c9a134c30f8f851615346e2d381ad1a3542de6fe8b1308fe42dc573817d1a33346442550b7835a11bc16885a71a370f1c050816f0e321c8400e81071a360b3285acdfd162600cc3ff88010ee21f943b58c8b0132124457f8173022615640b3901f12be179c58580491af2134c25986291c4d35be6b78ddea0b3148c82c42498f4e0922859c0571a892ba60c8819b15d121b628b886c8baf14142eb50b18a322c5a857c35506960b22856c03301361dcc3f384930ede1fb46068f1d214e35d2843c03301361dcc3f384930c0e0aec84350ab981a1fb4853427784ee17e43d7423384660b3a854c4d70961429e842908ea14b107484dc6072065425666a903283cf079c0f78dcaa127134c5854e7d9e561a3473e4c139c72146c66380b1027e176c6094e7d9e2e39f46774c1d80963c5c28d8f2b18520a4c60e4cd58d1a1a6c66a8b18a1233034677508f9dfa334473b8c1505022fbc4068f44a1170e5c186836508821a1a671cce309250c46303908a861b0c34188508b8d4a40ca843cd7520b71a3481946a98d523d427c5c4d11f153fde238905a816b06ec17880b486230c441cb4ef99fee325e64b8ef89dbb069c76e5085982a19b477e50158a464052841c4e51a7d420615c8360a0bf0ae432a4a4d89ca29321fac70907e9387670e877c8a871a9c2728542a0b3133c29f504f809638d24d9c4e5136540562678d3ea017044c2484d6581361dc43ff876f181a146c6d78d6503d6331a804c6a51f4d401e352864c9f9b0c1c6424faf8d4a19527d3c47106bd38763f28e1c83c7146c3ff87fd10021dc4606876b1b2635940f18e389f471a9423883629c7f147c0288e3f185134761498d1c9f0704b40ab4f738a421e22156c2e7055931961d58c64907f035c41f846f060e0d727b1c2e706bd3b86003811e9db31fa43c6812092ff0db44bf4e798032004c04344b580b212d271bc6111c21389e38c87211a9a1b042b085771af2155c00b84b09c2318a47134e0d855e3e0a6decdbd137938260ca8bb09b97012c6e54403880605ba703c7690efa21520b3c5e702cd380e16e835c9bd700cc2498607197d36be66b8d411c71366e07482af1b5d35d628d8e889a73181c7174d198ab21a72685ce0d02e133ee2ac8ce59dc214d265bc4d71f1531e62a7856e989730dc36c8654986f195432986010c39304e0dd821c975f1d4c3aa8b8b8dee112c39a4b6b8a52) (q (ReplayFast.packedGroup 6 0x2c8628d8cee95ab130467687851b4d2b2e14d8c3a959315ec6d14ab582a213ac6e94ab181a60022544c571027e368a53bcbfd0ca508ee016823a9023177401b8eff0aba13b44084a658a2e3c024e4c0a912c713e469b47fb8976023a0f1c0970a3614bc0328027097e03cc0f187fb0a66079c6c9486d9a723eba425ccf702e1152601a85489043144c72d47fb804e146c3b787730ee230343b587ff1cf91e063b787730fda1dac26f84a91906332a28ecee50eea1e8428e8c168ef304fc0b98dfa8daf04043c046b3814606e2310c6e10d8114760dd8fcc892f0ae46a24361889a321202ec61b00b909ae76c849080bb125c069836114ca00a40268ab5028601746868ac9097a09ac3038c6884d7017416d805d04d614722d8c3b3211109ae158826b0cca0c1c11782c70fb61a942f2874b18e60d7a28ec49706c2034c5328ab515aa14744df8ac88a3b343402e4361892e034c5498361092e33221b0c05d092e034c1b08d0d15110dbe26f8fae86c30dbc0c481430a3a125c02e8caf0ee61e2c1b0861917790d8625c802709462ef41588665008a127c2ac812106d209bc118822d0c6a0d8228ece8f06dd125e56f849700ba2d6425d804d1c6a0ac425d851d1bfa16bc29a8d490bb61a345b18ff71e76212c20e876f0c0e1fb4410864c8b5f1ffc40087710fca1dac6c98d5f1a2d125e24b805d1a1a2b3224bc05d06de342424b454d8bba3daa24bc0d31a1a2a3a1b7c05d1a1a2d6a11fc619130907de30c84df0ca9017602e81f7157a034c5a58cd514f507de02e848b198e07dc56f423b809a12ec3ff87fd10021f943f6876b0926407403686070c3e0a4c32641f780ba07dc5ac84bb1d1d07de02e81f701a629da0fbc04d0976024401c848103ee0b4416c8b55060e37f45b1875f164205f40808d93083a1dbc11f875683ef12ec28e8c9b0bb621b202ecacb00ba2dfc0698a79097e013406981f7092e2ac20fbcd09169501765658b5900ba258c1b78ab905b20b4433280d309be2d54183823b03ee2d8a11dc4bf009a3b943b9876b0476332a1b7c963157212fc015804d0a3a1204048809b18de3a243b787730ee21de4149829d0d1a1fb43b587ff203a40fc03585330c3e188433381270ff615342b9880f1016216440c86eb0bc216c42cf85af0d660dbc36b86070c9f137c327496381a6342425f804d092f2abc25f851d0cca1dac4008e9315ba137c0fb43618d4a193a02ecb5f00ba2b5a127c85318cd07de2b385e50d4a16642c7813102ae0e2c1db8dee80bb2b2c5ac83610a3a07dc0a183610056013402e82d117ba0c1c74e87730ed601a411dc293201101760a18189012200ac026851d0902199404f876f0ee61fb43b5878b155e01a425c8293047603f424184a301a61a9432a86531a8a187c1ca838d00ba0a242558157004615c424b859483ef050c0c4802b009a2ec40dc896305b20db44e483451dee338c3bb876f0ee61dd425c87ab0fda1dac3c587a10f6a04840058559049e181c24c849f09e6003c06381bb03ee176c64b43619b1e2ec42b3850f1b0a0b4418384df130a1854307875f09363534008800f0026406c1638361079213fc36080c720e2155a6c2c1890056013404f87730ed62abc25c8567013e1dcc3b5876f0fda14746c24d8f8ace00ac28e82d91dee1dbc3b987ed0ed6137c6c2c5e5192d350627c8663002636ea68ec7170ea92d660698a98959734646638acb1a122d6268cc0d31519342625f8e8e99c73bdc6a08aae998f186c6634cd5897a3a3a663cbbf198e332625e804d16c238d456c4cc781a62a4a4b1cbb1037225661b689631f1a256264bc04d0d4a163c2cc8571027e12ac0348c838c3e0a4c3294c1385ba39ea4e4c9c91f1a2792597c4e51f512b1e1d5829e8ebf169c0d3875e907f0b6c41f4a19807e138463e49fb8c362b824eace57010d1ed601a818b06da04620ecc46f05fd034e0698053202607645e3454986da093a1b3c19506da152404f41d98c360764069805303f30aec62941d983b200f40fc8aba83b3186c6ac903b0576034c0ec81f91b162b4c25d8ad883b308dc0fc805301a613ac0468c25029a394c18384ff017e0d841678f8d088a07640b18ab9158e3c2c1b346899f1a02321cec17d165d0bfe1838e0284fb065c13e4275992e3baa0fcc4eb1ab20c1c0fc80d300a6030c27f80bf057602340a68155184a39543448065064a02bc1b082cf06ee3cec3ed8445072e076413a8163141228644fd89d5073a10dc17f87b5054507e681d81f894031c7c50047198e323eaa5d9c4a1131907e618380d3097207e40298c25018613fc1b0c2dd059107e60698d8b060e07e406984b91ab239542458053018602fc27f86a506c12eb6776809a86c30aec046814d184a0d9423282cf0bca40cc0ec81631e6a30da0fcc0d30972356472a80530d120c1c06180bf09fe1a945d681bb09720aec046813f184a00cc245836106ca0b4422782cf0fb6312c3a585db013e1dd43d081f916be12ec5ae4bad9c122d4c829819109762eb257ec171036d2ba65748af1031e2bf2598c04b155d2a9e8248268880709ac70b840282bf06fc553815e95ff2bfc0c7819b16c52bfe5aa819117652a1e02c84d1201d1e7e2f185f981da342220dc033150e026a1b3c36d14110c4628b8ed484ef041c0b7410f878e106a05ac36d14ad) (ReplayFast.packedGroup 6 0xe766eb843f03423fcc1ce84f90a0a05b40b8820d1ab6328c00886e11f1a39340dc90d799e232f267bc01d059d33c612c8f3d015133162d385ce989b1b9c2ebc86b1f950e7686981a1198a3e3203acdd7087e434c0d0817300ea05b47c68505198901d603a8465042e1d1c0b990d303423fcc084839d189a140c27c85d7015a003c00990d0989b068486982cb0baf3e341d98e7100ea1d2412c858d0ca90e760b981790bae33c203ac465189a375c21f90d303420ecc1bd81570dc21ae47f9807500fe3cf42c78bf9190a0e744d980f6873b0ecc1bd86e1197a3e3203acf8d0766055c01e817306f61ae47f9839d014e029427a84f704ae05b408490d100ea0164797439d82e633dc1ce4c4d82e6375c21f90d3034208546268cf782d205b400e8cf6989b05cc2d88f8d0306272602089c8883f05cc626841ea1ab06545da50d3887a375a868c3b300463e3401e81568c07180c269863482130ecc08449ed87be27b2867c8b904f222d2866c82b0c4536be1d98dae88cb1194865c3b308f63f62555cd0120790e760b985b1030508b6116826c8307060c555819707392aae0c18aaa9fb313ac0ab4f7384f23192232c6a508c9175e27c85d69d9b27ac50583df1441119665186e10caa119415c4e558882375a723c43d051a375a6d7c20d02ad329e6538156820706e408181b082130dec35c810893df28d450783df13dd06860d08f8c9b5716ec2dc893c989b16ec2dc89b8955b2b1c3628c630dcd06861d9843b034211f411782db1fb109ce37e8ecc8343083410a8217077a3fcc22783690b6231cc6d5827305a22ab40d08bb4955b2ed456e8199152b107c4b585b512d1107e4b989bb0b6e270a145c0291b5d06860178195034109ce21d83b306f61b84139828a854b19b4414428b840a08341d9837b0dc210ec6eb86b51d9a0a9410a8dab0d7231cc10b85b1045e3fcc09f816b09fa141420f8e47189a0bc4141828d155a0c5c145826d004a385c2c784b9152a2ed47b98add159a066472a4f7385ae20745c94b1195be0b5c5d24a95976a2a540cc89ed13ea16d44f54a9597d22a547b98b109c2f1614259857a854b0a941818e17189a14140b54fd987660dec0ab86e11fb1391614180bb1c893e3e1dc8f3d00fa3e3a7cbc0411f2d409e0c290269b2b05446ca50c982a2016426a8f02a18f13ac862cd4b210d430e2938832a16f199c7aa4e9d8b4e42da709c0510a3e384a694ce9d032234a2860c03b019202a2699c3091a6542fe12c8fdca17b0f443864e678cde10dc374886b0e59272617189c89b0f157461a46cb85060c8a1e7c045045e361c16d8bb709f2198430983cf0d821b8c13842518d963c947338850849700ac034400584a2001412550bb8e0a377a85cc6b50d76187285bc4850a46141a4c9c4270852264a85ac66517f542b641e8872a1570e441c582bea04f145c0198091204e320a852ce770f0a0c426eec0271bba3bf284ac7cb20b53a660268e98a12701ac52f8768a11f146c04880370132409e813841d1aba42ac3b75089803a05c2843c08d0112015c72b4f3b89f23cea2d5c5ab0b5235ca790cf210781314613c832718a13f761d88fdc8e231c44355871298ab10c462a445788b60e0422b5081879a25f2838c059099600fc6ea80890b0218ec25a50358902013425f9034985700ac14d8c2a9efb00fc2658059011507a61d281e89e9f13947a74c1f862e307a670c20119c1033e0678f7ca0b710cc64b4db58cbe36d27f0c3ab1fc102ce28f80b280e314bc0384ddb8052376a82ac4d91aad414e3978680a08f072406b885ea07f11ec6f9503b81d2404a6c7c5171b1e2f32807c14f1ba52a267718a8900d535862b38d60a01330343f6908e821b01b411e810c9bc315c42ac8de119a1384e343868105e2187c7094fdb81ce29327d5c4bb21593ea62658059056e18646618c09a0463da42798c089f4301644c34d6b81ba0544275902a82bf1ffc0af87fc988331046b54f9b89d6194a4e6c1bf13993e163ce81c49efb03340044f1985363c62748c5dd0052050c74c4e398a6a3a4471c4f5d89be194a79dc65d1b753cd623d86a51be53c2e667805b06261a6c82a90809d4713046fe424d8056093478b4d53999e354c751464f9996187c149864e9d33145c25f8e989e030b8c3d44eff8a4a20ca774c52310653b6628585eb1f413b562678d249cdf14847374ebb89b23fe23cfc6a70f3d3abe29184cf0bd136d616e8fda901300fc6da40eb81d613a435188089a6b0b8469a4e9f99023342747c011002e02225c6c449171939f600c8013011139562ae89689ca70b545c14e4588920c8a718c42d1d75378e0198de3092938567cd8c289b630b946554c87805e36c464390469ac7032c6b1482d831220b46574e09833a38c2703c61b0011380e014810c9bf70be419e4dcb801203d26c7c68f181a1ff47ca415f8f2e30340af4d8580b212cc31d80889aeb00cc23f80910b4235d26b2c77d0fde1ffc6b24d758f4a1dbc6414d65a10a3caa6afc4b91ff1352634785190a6d338e0df8e769993034c0474cc781ba310a0f4c1e91d812aae56281811555326e01e8e450115325e37983be9907061404c41e3804e12fc0f182d11ac9155625f85171d3d04d62aa8135021131be16f8d7e98d317947e84c17806235d25aaceaf20392d2e02f852b0965))) (q (q (ReplayFast.packedGroup 6 0x195439f89e7032e1a3404b818916ae2d344338c050d3203543bb8b6515e21ef46fd486781f62ac407b415b90ce01ec0b4821500ea0ecc09f83691e7a055c65380771b9e32fc017887305aa056c5c94873805e2ddc0adc55d02b5219e03d8169042a0e7403a83b31e7a055c03b80970caa0d6c5d18cbf0b6105a61d98867042e055c03a840b02d2219c10b85db00f6113c09f8f69005e065c4b680990eea349c5ad486780ea102c20681a102d111965108a0b143e2c6c7e98c6688bf16c45b64205855e094a0b4c07507ee10241ce807b02d22f0c24f849902db004c7c4416980f60e7403a840b12da05a4102839d03122d8a0b4c40908160fdc22f816d02d21414773445f968605dc2398b62858f3fb45a1408387660b1c1be407ba1960ecc03d821500fe055a03dc07500f6020c22f8dd681070ecc7ec407b80ea1034205858d034221cc1ce840907ee0f44430807b014a020c2d8898b1322263c23286cd10ce214c373408380f601d420483b3045a020c0ab487390c201d4206839d08160ecc43988c180ca055a439c87311823cfa03dc3b300f6055a460c58d0a5e00242758a7f01f20682439c58d09be29f45c7807f0341218623980748b77146c71c45b19ca62b72232c9911302263c3628ff4850f10f4143441f807616421cec5e500ea102c20685d316e6102c20683f7073a175427c8d34873b141469a42c7856e094e68989868343107c54a415b832e3b94716812080eb068403a815b0506094c7c6415b98e6056a0dec89711060cb443f415b8766119403a839108fa08540d0839d02b626941d9846500ea0e4423e82150342268c0de83b308ca01d41c8847d042a0684163897a85331bbc21c8298858f0ecc2328075072211f410a82170342267c23283b300ea0e4423e81e10b760964868415b873a0ecc2328075072211f40de8205042a0b1c2dd86cf07c21bc41e1886710c2214c3e5838102b611941d98075072211f4102821512f10e062188c9482b743442e283810782056c4bb42c78766119403a839108fa085410b89c3037a0e7423283b300ea0e4423e821503c20dec36185b7058e271a1cec3b308ca01d41c8847d042a3fcc4dd83b308ca01d41c8847d042e3fcc10a89b9037a0ecc2328075072211f410281a11fe616e41ce8a4714c210c40ad83e10de20f043e7886906f61b0c1e1439d837a16e41d9846500ea0e4423e820503423fcc362839d042a16c2437c4391fad16c62dc86c51fde21443fc899d07870f847fa439d948a293c218815b07c21bc47908ff4837b0ecc2328075072211f410682151fe625a41d9846500ea0e4423e820d042e06f410a896b0e1231440f085b512e20b1e37382599a4617820dec46500ea06840de424f917a230c46788cb0d9231320dec3b3072211f410a820d1fe625cc39d81bd12c908d64608022837b25a4364897080eb31cc03a41098cde3b6a03acff30342395403a839d021216c41d982351ce206f45078a37143a28cc6288c4c837b3fcc03a839d021216c40de86c70da6287a0decff30342119472a8dd7084a10fc03a839d021216c411a824f21a60ecc738887312c206f412c82ee837b3fcc0de8ff3058e258c51042c7858e284c51f86f11f9616d443787f90e150b1e3738c4d109e0b1c50a41bd9482288c50b8a43139e278437383ab0b6a1bc413c884f10b21f2c3b2881b0bc206f41e1496592ca25c4626897492c3286c5158a2d145e1b4c373884f192232947638a290cea289c31f896092c7287c67889d692c328ac4ec8cf1145d21ce4fe89f9140e27fc3698c4d1405093e1d982351ce20e7408485b100ea375c21f842521a6395423281a11fe6085c3a4824f10e627f45038a0313fe1b4c4b08cf113a5258612c90ab00fa2582439c3b31fe61094738824f10e628dc50e8a3114663294628886a90e70ecc2128e71049e1b344398a39147a33c44ed8259215601f44b7487387661094738824f0d9a10944398a41139e258c4f0827907563fbc42787650252160c512496384b242ac03e897490e719bc652887110e6214c41e86910d2614bc1968c6712e2277403e80fa849f28545218a05146a28ec51f86f30cde093c3944235873a04242d8807521a6395423281a113de2ed44f18963136a1d244ef823513e9277e4ef82359a0208d24efc9f713e219bc65290ad0d2526d67f98ecd0da6174c4da89df0b6a2e8a4efca151486313451f49638342434c03a839d021216c42328bb513c63fcc766896305ae0ca419389f30e92174c4da8add0b6a277c4b9821500fa1a8c07d49f394760f7c508496393de3fcc0d08075073a04242d88e55176a3b343698dd7084a258a127c24f10e127be4f78bb493cf27d44f589f713ce27cc4e886cf212a213c7f749ef873a04242d8807521a606841d98aab13dd278e4fc8a0507be278a628c6c90d9e28fa4b1c9f513ee27cc7eb886b90d61b9a2d8c20d036104264b18513021208346518daf0dc23e3401e90d685430eac13c82a084af0eac628410992c6042410b85b08213258c8698075073a04242898256a1a30eac2e24cf19fde283642782c799223f5a129c25304b20b1a4f6c5d718cd26d650689ed1459258e1ce8cb9036a042403a90d303423e344b182578766055c032837b0d863e34020823719e202b4053825700e6434445c88cb116a09e437383ab1369) (ReplayFast.packedGroup 6 0x1c6608b81131141184645a88bb048a231a302c01d19b917ae140839c8b77214c79245a3824a3d9a2b6c03919c910e621c81eb024a1bec3e48297169d0a36340828d0d0d150601882d90135057e28d815f0a6d145616b8bb489331dec78b4449983e405a0c7c451031e3f02211c03f1a850b9e141844882fb11cc6f940b18a362eb2050c17d014202c453a40ef8bda3f42058c0b1031205f46ac8b1e81630c2c058818902fa2c7c0ca817301de0024173435d89e613f463442e78bce2ed438f847302a213ac6d18c7b0e9e11347f440ef861606240be8b1f032a05cc077421f9dda38a2077c5ed01dd081609c857a81df2ed459b850f007e138c688849b0c1e18542b28d4d0e321752058c18902fa2c7c075817d14ea02860c4817d163e0c2c05880a11db22b9a050c0a102fa2cfa058c0a102fa2cfc0ca8bb502e605f40c48b1f0616142c2f580b11e62415c2b0871881630c2c0be821f040a41540588b39097a2cda058c18902fa2c7c18582050c22142c27285eb1a4a415459b818902fa2c7c1858205043e02c428585eb009600bc173908d0c3e0d743f28f5f1692044c07782f90f110d763be87ef18623bf459d42e78a0a297c3be8c311691087e0b9830b031205f458f85eb0a16139428a8e37040903be2908b46816313940b9817d005e062458f830b040a41542f584990a82142c2f5804b015e108c2b680ef05ce11bc669821f027e06ec5c680b106ba1dfc1498fc68adb2c9c25e8b288933142c2f585410846126459645418a1638dc28ace271e6112662f580ef08de3e1c66944238a2a147c2a080ef16510816185818902fa2c7c0b984231af6168c2d28204884705f40c48b1f0616108c59b817d03122c7c1858b250a1617ac24c84e51a4a2cb40258e011c520f2459d449982fa0c2c0c48b1f0bd6142c76a84991c522cb224cc17d0ede30345a4804b18622cb2211c0ef1eb202bc59b897116710f266078c3086fb16bc42340a181420c2e0be8197168102860ca8bb5031205f458f80a10ace1a72102cd731309059e28785a30b4a35cc24c856d02cd02860be80a109822cd20b3c4fd0a0a35343148605003212ca050c18902fa2c7c2f380a102fa00bc0c48b1f02ce05cc1028b2d005e05f459b8ae713b2345c08985bb06521e62102c52f00ca025c0b380f501361dc41028ae682cf14bc0048b34814306240be8b1f005e05cc16e871f08de37cc23780a108461a34185869b166e2d2428c8cfb02cd0c2e23784c1097e2ccc2f381670ad2158418583c90d8238dc5b9837d193e08724ffc3b90b2d273e171822f139e32f24fec48315d6121457684f509f612ec4198aee93770a6c01589ba93f304042d0855d137a1f8c3f48c0b0f1a30cc6e849f78a2e12fc74949f583460bac65549f384f20cb456349f1850219d45f749ef8262385a4f5c9eb0eca213c37549eb852e21cc22c49e788523ada4f1c5090931118e3f388010fd61db43f18c0d1839081628d8d6c81d30abc1028e7d154e0232044c69b057603a4231808893c3156480049df80b2135c04549db897e37fa4ecc04b0a3600b42608ffa909b0344426484b87960c1442543818de20e024ebc3b505060afa4e9c271056a37d2331c663079234d24e7cde504e127360168db31e2d18ce0318633096507de34681f6938f33b4414901c938703c452649bb80963c5c3bd8c30937341bc61d49b58a1a3ba24d2c4e901c2143461749a38a123bfa4cec4e31aad264602c84d52031263e2968f0a93170ea418042998b6a07ac14c4981874e07960f28ec092f70e9c0f88eb50b8925e618380088893112483a487584221aca407c4391e8a3f5c407887484cf058c05d81d6827704ec1334977880e30824bac0cd1879052615d8cb68113022402b8055214102260438089055605224b9c51b0a322a924b8c4bd011d25be0738efa92db1334259496b81da3042232c04b08c925a62668b4a92cb06a47cc496385f2148470a4961805213047bd48738fba214c37548619d86324c7e5470f8b721c3a32ec1a9188512761788465981a200a206c7e1001e13246df84f90cba126c24e854f1ae50e7621a81250ec9085e26085ba82db012c2e141578d4e34aa039c073076621840ab407589f2198c6dd407382a20e7403a816d00e6085c238840907ee098430c896709d6340472386530d46219c5e3439d876601d42308cd8850f120c244861c842f01cc1d98c5900ea1024205803b015a13e41fb8d34834300cc646849482f7121c24184f50baa15ba0b6c3b318b201ca0b4c4830c39020e7f083ab18d901de36486e680e701d41d9816900ea102403980770dc6162c041416988e6055a03bc07316e601d41d982151e7a055c03b8cbe815705ec4e640a5831a317203dc181155101ce039807b073a01d40b482170812102c1fb840d034202940b680aa8343068456e416980e601ec1ce80750812102c1fb840d0766055c653815b15722b74566816908c9056e01d80a480e70ecc03a821502ae01dc039840b08120e7403d8ca7050e056c232cab915ba2b342ae818d13d50a1e1d9821502ae01cc03b8ca700f60e7403a840b07ee10340ad8ab915ba2b340b4c55d031a119450e415b8812102c05684f909ea0fdc16582cd003a0a1a03dc07b073a01d4204840b07ee10341e883b302d208540ad8f3d02ae329c32a835b089e)) (q (ReplayFast.packedGroup 6 0xe9c36287db110e0f647504477875a1ba2219c6d10d8a24321a5c3fb10f50d0e33a8eda8187030c1a1873f11390d0e061889b0d2e0d0c21d86450c7e0aa4377834b0d962254449888313e219d46758eda86971a8c154800915d90d0e06186450e7e22741a18953129a27b449043438c8a030c39f889d0dde2264449888708662d6c63340c385521a8c34b80c30a06120c0108bc7001238ca061c343003613ec444834b01860b0c44d894b08850efe378842707b20efa221c899110e0e9c374842707b2287a1a5c88906861a5c32286490c7e0aa401080150036007c448889b112a222c44c889312960e9c374884f104e1f2c1a58883050210a44f88bef0c4a227417c84a50e7a223c7e28b8f10fa07b475b89fd07a20f9c52f822086970a0c1a583230886227423b88869123192444582a9175a222431f889505520d0c34b8645094a226c44c8893111e252c1d38b73171e1ba4855887d109e216c36588270ec6220c4f88bff113a1cf44484bad890a2e625c7c487090a08125b9c63f002a121c00d84fb13de3ec223bc3d920b50d0e11b86450c7e0d0644d88951132224c44486c5074e17dc3748dcd0c190aa61a18325113611dc15488990d8a1b9c42b883d06822c6c31d88950562225c24486930cca2a94336888308961cd435a81689637225c24484850c9618d453bc6650d250d061a1889b11321b1437388510ff2215c41e884f104e11dc44b83250c8e190444988951fe21a4c4418665154a0d044408b1b0fb6221a23bc503004242ba1bcc489090a0e1413c827b171a220c44a889d17f619947634343913621fc1928489090a1a9444b88991fc2213c42b8c91107a0d0c1bc889d194a220c349866517f62a921bcc87f0d4a225c44c8fe110b61d8c2448487090a1d04444836514422ff444386530c9a315c2c685870dc221e4446811511090d0e44d887f0d4a225c44c8fe10d8a0c9401080150036007c7e287550e9611c423b8b7310f229dc4458b8d18ca08dc1a186391126091444283790dc622342da830a8687226c35287550e962264362832510fe2e3463283431106225c7f08857107a2254336869294fb42e439a4343846e1a9443f8489090612141a18bfd110219341208a7d0c392e36244848504f209ec4418bfd112929de44c887f064a12e40338a7704f2220a5b9c89b0d4a1d5423d84770042007c00a801b1f8a21fc44b88991fc2213c6278b6516da222c2988fe110ae20f4192869496db162c2c2888d111e3d147c1887c9297122424186c30d9a1b1430e894a96cb005400d8c5296b73f544274b5787ce0f644804a218746109c1ec8a2096a7109c1ec8452969f17bc2a24243846e090a0f1c1e103c50d9e01a8366902302444084267805a3c9a077c1ad01dd07fe0ff8266969b00cc2494b418c323d1a4b6c52312d90e061f083808c070a24301467d8692391226ec0631f59108e26e84228c6714a4319434b869619f2059c0270165098e25d826283c702bc0f1426b806e09aa1b3c2d906cd204628b8d5c831b06344084b3f801203e259dc50300422cd61ab82c894ef12242428a7696672214440840f022221ea594c893111612344464b278502220a462c8c50426086443d48c58042005400d801f118a083c7e24765874a1d942f58279112a18fc43f4b1f926618fc4704afd8906121c578c6e30add1c6638c8907022222a233ec44b0cfa1b2a577c4190042101a121c48909060904121890f129a1b8430e4a958042005436c8a9495db120c5e34ac789ea00545634aeb830621ea563c0ad041e02a2562c6db0add19ee24484850cf62fea1fec3fd08220b3255fc6f71a0d2ae62da88c4956f140400f81fd15f90e261c4862295671a3c7444aab981a1fb48424789804e1e22554c2850c692a9644a866b11392a5636e826e94ff13ac07d4407880e0b3253ec6e1110924a648183dd12250f7e1ef83d507b223e21efc8ed07be24a21edca6111da0f6c4814a6187aa0f4c4744a5f9f1a2212527c4f5002a02a420780a682bf17740af4a47910a0f4c4434a459112226c1f3888494871a3c8264a418976147c01984911e3a33943f183291e2128fe25d908e947b3a5c1dd4a3b82a213ac7814a39981e369a4fcc17f006e27e2514c0592151289628785671ae11cae514818b1449155e00780110aee155c27e84b08d571aac3954a3799ee05ba51ac31b0cbe0b3c16483c505dd28ce1e69089210128c601f84e1210d1c4e2648dbe85cf0ee4173430b90a21fe442b88150d1a1d54389870b075e0f443568a310c1901ee185807b157d1c3e36286ef0e1d28c611b8376887f0e2c1c680bb064619943934201887e080423e4a2f874e40e46358a12945b10f41a682e094570cdc14f838508b10b8610a8cfc856708bc17082b294532d4c5128199156d289e37e8722944b28940c4818d158928965a98ab2820b01540824765824a10ac3b24a23875240e2152c2810549275e2058c60868f0d1c4eb4a21866e114a3efc33508b61f7c3884a1f9fce213a50ec3a70dd5286e2e68c46888b058c2228976942f105485f49eb9e4a21643b081f3074210ac09289eb0df528561068cfc86a30ed41a8847c848f091c0ed4a138852114a508c3af081211f2507ccfd07a2076a505c3a708b231ac81c4a07864e3f7a502c3ad2071280e72480c692e3227c45d81151185) (ReplayFast.packedGroup 6 0x9942e38fc50b5a22140f082590401099624184870add0906033807b111a1b6c120887b09ea0054053850300420ff4244848702f31b04280801f0dfa1c540b7817884a3227444288870bae0802120c06700f62234109c6db02ed0806792889882ef120c24385cd0add02961c38c4f0a9501ee03d829300ce13d42448483002a121c3a2873b0e8e225c44e854511320eac3648e67189a220c44386fd058602a444083330d821b6436e8a9511260a145bb8b71157a12344bc808e80f71564033887f00f61cec21480a5112e2a9444c86c90dce213c4138c9102ee224c323806700361d1c24384fb0b1e27bc2cc417788522254033873b113a2fbc1c2872c814b1d14033407b80ce1d1443f855900ce140c24384fb090a01ec34086410e8e3cba03dc73b00cf029443f807b00ce226c0bb88830402222419888810586226436282e68403226444d86c5014a21fc1d586e9109e324403382a90042005400d801f0e7e1d2444e8fc510de21f47e588870586220410983f107a20fb443d8201075e2212109c6ef0d8a0eac37488510ff2317c603870f110a22347a1887a82ef0cac444873f113a226421b83ab0d8a2834374407b80ce1a8c44d80a510fe019c01080150036007c44c83ab0dd6213c42b885110b6209c64887b30ff21d8c1bc82a3155a01ec7e281770e7e2274437887d04263f2c44342139136019c39f889d04262ed4387834a842708dc052848307a206f414282bf2172064a0dec3af06ed05de010801f002a006c7e28237014a21fc44c83ab11360aa4444874f17fe21f45a98887037a29141f48177110106f65da8457142607c4441887b058610044408241110905de27a80150e060ffc0c980a705dd01ee11b889b00ce1a3415487490e7a222444e842d08a629141f483d9050e22044438893173e2eb4161888313e22d52033c0a500f6019c43f889b112e22241d1874d11321bac42b885b107a1d8c510888714ee1f6a042c265050d019e033808507ee007c280840b02de293c03d82a908e621ec5a88ac302ee2cb2042c067037a0ebc03d837706f6021411b86c311063dcc44c41bd80ce0ebc154843d08fa01ec03380a50912121443f889b0be61d2c44c8b8d17fa2ab4326823720790216052887e80f7029443f889b00ce02940ed83af0552140427a80150036225c0de8333087a220450884091ce2224c1618bb50d9a221c1f086f110f623147a18ce1142a084c446887d010a21e42e785b507522a5c38582970b4621a2033c0a510fe2264033889b110a01ec44b8333110206f4161825080f7019c052887f112e0ccc44081bd110a226c1ee82c3110d019e05282a904de0d0411b887f1136226444284330482019c43c807b07a20afc52283dd142a10ec443407b84de0d0411b8899113610cc052887f110a090403388791fc2216c3b1888116ca0eac1548489090a2ed41a3865300f61d344448bfd1426220a03dc50109ea007c527840f07f221ec0b78c6900f50d1e052887f113622647f0884f189e16343aa846d08e62db2033c0a510fe226c7f0884f19220de4041885b0ec622041d58067111618e41a38bb51666050c22d8888868f2254442889b07a20afc1ee8887090642e40c982c310fa17ac4414341814a21fc44d8899110a3c944278c9106f22ab215fc89b110a0fbc43d426f814a008400a826f05522dc4052828590fe2214122889283b721fc44b83371111030e24484870c41029615f83d1094a030c44d80a5050a0bc4154850309ea120c0108015090a076c05488971112220419a82cd078e2e645c98ac3173e2cb41de80090976145c57c88991f76409c1d387de83b70afc1e880a503b6226c14282c31112221c37883bf0f9e21a44a5870c857f0afc5da80a503b6226c14282a909ea00541d88341058602a412d88ed07ce23a21a0cb5712510afe00d828505060aa40ed82bf0186029400a874d089613ac4ea42e788862222052c2850552076c052889a84a309443788886814b0ed41a3843d003602945278a3b08f9029605282ef07a210241fc8885110e1bc41288898814b140c0108881059a096c1fb888511320fb47928bb510a211cc5b383fb078e1fe443d8711032202920edc89b046e0b9c12e82611132220444283ed03b50b9e44d82850186122424282e706820e0c5fe874c870708dc43c8889112622541d286cd17ee1fdc428903911310d0606184a5050a0a0c1548483068240b40048b93179641e45df4341850a10f41da82e7046e226c06182a90912121443c88930d9a0e0c5fe874b113222743778a050be6214423e87f921790b9e061823711360a1414182a90912120c00d84fb090a0d0417380c1205a224c1c18bfd0c821d2c2c48b29178d0e0e3668665112a2fdc44c88290fee0e0c42886ea8683030c3a68489050a12145fe8237068112960618b4e828305047924285818613ec28182850d0e10a444d889d1106225c44a8ca510e220ac4298ff111262264792888504c20a1e3708286850b030c44d82850e82006c0108015003e220c44b8fc51132129436288970a0613ec33286850c821b9c44588570a6220f434844a58d8a10a444a866d0dce213c42b8827107a3fc44498647111614c434844298912121455442859136030c4448883112e0cbc214850309f6226436283a7094a1a1414286410c761ba47918b1a894b))))) (q (q (q (ReplayFast.packedGroup 6 0x6c00f8211041208d446c83eb03c90456033832506a60d2447788fb07d2284a061c11500f624d404289370e7224e43a089250d8a0e9c37488510186216c3b187f910ae20f4033807d090a06dc47783e9066a115c3888b990d2a2a0c11d8eea836f019c12e8f8e818724dc36283a70dd2215c41e80c2822b24dc03d80850e8224941d3873912721b14453811512561ba442b883d018624dc39c89390d8a1d0449283a70dd2216c3b188510ff2213c3e585db0912121c36f8c57122a1bc41ec8ff5084e0f040f4879a822b229c49289371fd6215c41e8115120a3f3c061c935091212143258bfd085223ec332832f0d25021649b807b0caa01ec49a88e1010a24943a38741127224ec3628fe10dde213c4288c910ff2329447d85ef087a019c1a689390e1a019c10c801500360f44170808b167d021647083ab00f624d42448487066e030c49c86d90e7224ec21686eb10b61d8c22986c10e2a0f4436c81b7120a021451388ef07aa24520dbc3d10db20f4c51389148187113c49a848900420054243801b003e1c247f0874d10b61d8c51089150e06315c06186df120a24ac1f38fe518be045c21588ef046a23642028192828324dc470893111de095c47d867b0ca101ee49b87490e861cf4492893912760e9c36286e9109e32447e44067836e019c24484870e861ce413782470c3e22641d381410dba01ec44b889d154a10b40ed84530d821bb437e8729110e21c41ea8853110240e415f41db8fba214c1378a1d113101ee0a0826f00ce06dc3a1807b03b505060db80670e72227444c82470c3e09bc0db80670e721d0c216828505ce0a1c3798897110a2a940a0428591320a1444282a90b7621c2154c26f085a22641d382470c3e06dc03387390e86225c55288870e523c947f186ad109e0f8c41388810c460b0c593428584de10b444c8885074e09961e98fe2848f22641238067036e1d0c44b4247912a0994123826f036e019c39c8489090e2274442887f085a3c947f2885707c6291c3d988810dfa0b0c36088830db20a144f9424784ca09bc0db80670e721d0c2818489090e13ec214863b0d0e1c5c1548885112622041f18246855309bc1618a471769076e0ed8a1705cd09960db80670e7209bc36e8489090e1b0437e834b0dda1214132884f192222740848729216a220a132ca1d04dd09461f188ea836f019c0db87150e36341a0dbc067002a13d40db80a9014e106403d8487090a222413288990e6e0aa444282511e4a1bf422282c3109e286c43e8883189e22347a28765111e21e42c28bf8855306dc132806709ea005405380a90e6e227403d88890832226436e8d5b02ee1c8c43c888d0dda0d1c7f542658042007c00a801b1f8a01ec0338265110a1b7455f875284cb01ec444826500ce005427a80a9014e10641308286836f0aa40db42bf810a224a154c021003e005400d8fc500f60c940338265110a1b7455f8d8084cb01ec4448899074e019c792885b0ec62ffc412887d110e111443d81f107ca115a130c3d3176906de03d81b71111088651382cc836f0994033822108322ed41328221036e0aa40f08261050e019c20c88870dfa11146a8887d112610ac5058898850f221c44b82c3065e220a130c3d3050e06dc03382650442106439186f7112e019c132822108320bbc11b83d30552078444e88851f96356c50b887110ee21e443f87b10ec60e94515422180ce1224243871704421b7451382be844306dc15481e104ca0b9c243807b00ce122438b8bb514c2008400a8753157e1b64138822104b623d4130842b14150986475844511a1088648683e311ed06de154826500ce1cdc13781b70c7e0984110434184263c9437486c9120d088603d8067090e006c27d8251088a088410989ef113221f44468383111d098603d8067082e356c7ee822104c211141a0434b885a109c49143419132227444389ed112506de1a080670552099403d8503004206dc6ad8221088a0b320dbc265055209bc1a0834b00420054134806700f6140c243801b09f60de41b886b5036e064c11082c90cf627bc12d88f711e223444798383874e31d21bcc0210a06101a1b8c2650696019c51381b784ca06dc1548501003e2adc0b88b8f0b250d2e10980668683019c154826508320d0436c8a270c862adc0bb8dd305510d06033826508320bbc137873706822a5439186ed02ee22641d3834b20720d1c44e434b929e239449f90d1068f10b45ad434180ce285c31f826508320bbc11b826f0e6e0aa403d83410dfa064c51382c3188e08843618899003613ec24389ef074e1ba44278c91111e22741d3842d068e1cb44a0867511f90d1e63a872d11ba19d4469434183c20d1c1d38341121624744a783d31d861f041b84347921a255448f839b07a621821a0c3a703c240e4427885b19221d8c1a0890104262adc48b811511450d06213845507a63f2c48842e791020cd444b42bf976a22041ea88868553099403381b90a062bba151c419080d0a1e03386dd110905e624484870e2e05e2137c07b111109961378021003e005400d8fc5050e01ec444887b07a2019c55f889d113210b44bd826511190a1e38e806684df01ec00f8aeb1c36222443d826f110a0f945da426f80ce090624484870dba1b02100c183118501ee0338c730042007c00a801b00ce01ec44686db0482) (q (ReplayFast.packedGroup 6 0x80c0b58c0303e6045c0ea890c822f01dc427885b189e1d8c10281171176240c46a83d71301045e1308116840b235c7a2891883e7241c48b8261124d07c624384850b26081410e41e985be03ca0f2c4eb00e5077e1ca81de83b7019c28180210dfa219c1a282ce822f045c45f41d5822e232a0dbc8b5117e0cdc464419389060fca0bdc8bd118623342ae8ff482ef1224243871680e701cc35184fb00e613d482541638d4a058a039c07317c212148324163967e019a0a0c07d0ced04565fe82c882130d2416440c38a021b7c0bd407b8db22afa039c07b125e01cc49280c3021224dc1d38141022a1cdc49c816310e6008400a801b003e2d4c22b8bff122a0f441f588d90e06064c11a41639272249449b83a700ce140c01080150036007c0f081f103da08d446c844d025a1bac42d876316a6245438181630326075420280bb05910506492892f126e0e9c01080150036007c3a7814103e207b40f9823511b2229c6ad8445120a0d0448a8c6b1049050649d842d126e0e9c22c87d919221f7442989370d561ba2084c07b00e6030c0848925125e24dc1d38737127204540a086eb109e216c3e58763036e05dc46c8ec107a20f9c7f9890482ef01ec03989250186042449b8737127204541d386eb109e1f2c0968067040605da0dbc06703c207b446c812d02ef3cf44708331065623bc47d82c3077e24520a0c937127224941d3892f125616d42e28859103605040f688d9171e163a0a0c5e1125d04562cc89250e6e24e42448487022a0f9c1ec8905122a1b8c62b4115925e24dc492873712721b14453847710b61d8c42b87b303e60e9c0338489090e3ae44f3845511b223ec2138cb5122a19f462b82c30dbe0502084c9250e9e042424484870e2e2ed2084c937074e121c2428109022a24ac2e2884f189e05dc6ad890507a6245422288d917f23d14496417787a2140427a8021002a006c00f82350ba20f941eb8905122a1b74513411587a2008400a801b003e084c7f9823507ca2412084c48900420054243801b003e166436d86c10dfa24541eb81770469030e039807b0ea6030c039807b0ea9030e039892500f624bc49a8937074e12240108015090e006c00f8abf0e2e1b6436e8931120a3c94428885b0f7e1d8c36a88ef04c2245416188fb065e28bc5ff83e511b2111411a407380e61cec039874500e624ec49a89370a0613ec061811511f61a1c337832d065223844778429142e24cc48282811e4a213c4138c910c461ab4084411580e6020c27d807b09ea14fc49a81e503b606dc1da811483cb019c27a80150826104423980ad10cd06de49a81db00e601ec27d84f50a7e020c0338489002a121c00d81e4818701cc49d807b126a13ec27a853f0106019c2448015090e006c06181db036e079638b8009145a0454045847901f1076e24484850cca19ac5fd8932836f0ed424484870e2e045621e893700ce28b423e88a7040e0eb437588d9109e32447b240c380e624ec03d893509f613d429f80830a061224241848711f61a1c337871700122bec06182930852192c30386d9139a187415b8a84818724dc49a8067090612144708d45189609e41d5838d072208dc23e82e113e6081c45387ad073a2362041c08300cd02161a68b3480e7019c0398083869a076a039c0c3010a01ec39f8489090e121403988fb17fa020c3978bf90d821b7c325408380f6021427d84f50e7e14fc03988fb090a12245fe80830506194a041c009205901ce0618939010a24dc362844100ce01cc17088a708ee213c3e58115010611f208ac0670a02008400a801b003e081c10788d9046a05ac1c08c031229020e2438485071e15ea039c939010a24dc362873f126a13ec03d84f50a7e110449783d108e601cc4538477036e214447787f916ce0ca45cf85dd0e2101ce0618939010a24dc39f893509f601ec27a853f088224bc2808485027e160409881151256173c03988e10b6a24141968279172a2e6c5078245010601342e140c39272021449b873f126a13ec03d84f50a7e019c2448485018624cc5fe88fb0b2e085408a88e1065a09e40418065167e076e59d80668187021403d873f09f613d429f80c3022a165a0dbc021002a006c00f8a11081e24140888234822b019c1ac807d042a2cfa061c61f010a1cfc329408580f60214470893912761bbc0618933126e1d2c1d5867b0dd623ec42784371fa9030e49c893b0dde24bc0338021002a006c00f89370e961b141ad86e7109e214464887f9068621bc47d88d91c96081c21f847d07a23f2c387891507f608d2042c93912760a4c0428935163e24dc362886b0dde019c1a1886f0e4e23ec46c86650cf9021603d868d0e9501ee03d8085126e030c49d8115074e0eb41d08925114e24143a3858900e624e44958131025a24b440788d8822b24dc49a893b00ce0454492835904321d1c1da89390d8a1bbc374884f10a232443fc8ca511f610f485e847c822b24dc49a893b089e1d34375884f10b6209c3e58763022a06dc48a86fd03b6090448241db836e245437e83d11276140c0108015003613ec00f83e507c608d447785c90586354434388fb126210a44f88932836f0f4c1ea8905142e23ba08ac42d08a60cbc19a88fb11de0b0c64b89148187021449b87390e8224e449286c5074e1ba442d8763022a030c0338021002a) (ReplayFast.packedGroup 6 0x1a5c2c581630b0e13ac3a78177003f019c28185010042007c3ed82cd059e028c2258323043a05bc0ef407180f6005403380730a761d5200dc01500f60f7c489892107d223aa00ac07700fe01cc033853d0b16192425c835b0d1a113c27a8021002a006c00f863d0012020c04280ad05a215fc2758163040e119c23c813d072e0a44178807117c1021603f806700e614f40bc407f810a01dc03d80670a060084039874b088201fc1078f43018602ec7868162818701dc039806700fe3d0c10780c306ae028c03384f509f620cc53f40c38dbe1224010801502d2191c134407f80ee021403d80c30a02021403d84f50baa01dc039858b00fe1d2c066847308e2058a066cbb50206033460188bd07ba2bf445d40cd8882019c2808489090e007c0b7816b18ae081c37188bb07da22dc16183510199040e5da80670a021224243801f07de040c0b7816b18ae081c37189090b7222840f78b6282072ed41f08c03123616e45f340bb80ce083c00a8357081e028c1a88f0e80ff01ec4a9807b00ee01cc03f86490b16239c45880bb0c8625345118857102a18f44a885f715fa01ec473894d0d8e243c122860c817701ec04280770a0213d42ea8f43121e3c9403b80730afe01ec4a3885910361d8442b87b3109e324442d80770a02021427a85d51e86243c033820f0b5a2524039807f0b1622c432488e707560d6c34684b90ab21cfc4ab84390aea3f2c2ef85e111be248428b856d028607fc15088fe80ff01cc042807700f6019c28084f50912121c00f84850e9611042bf858b128e22c41d681270dd6215c42d81110f6617542b4820f1e86315c487892100fe239c0898357081e028c23e810314a60e34397863503ba254405d827b11fe10bc3e4411180f601dc42b811115fa243a088c7b300f601cc03b858b11620eb40338111119a083c03f8183022701ec473806711f2090c5038163069a23fa03fc06700f601dc039858b11620444466820f06b2058a03bc07f0e8201ec0c98083021201dc4a28943127a22a446186c50dce07bc12c407780fe045403d81930106042408b8489090e157c08988cd1196232403b885106161fe446386e118ae31841e8817a8227044c45788ad00ee22c442887f90912121c367830b11560f0c3708c571145045e0418193022d020e039808300ce083c0b1419380e6019c041821502c5060e20786b282c7019c27a84fb106606da08ac73f00fd04260848945119a16dc4a441099b562ae4461407f80fe021603380730a76086408a407f80e601ec0338109010a01fc10a81630e950216084807b0a0213d42e7874b0c92060c2398479010a190c0bb8193197a0dda0c9c0670306083c08b418380ce01ec084874b06b606da042c44f00ce140400f80dd08e6083c103816b0306080446288b3010a227a084c07b00ce14f43a54085919e0a64466407b80f61394039407b821201ec0c98753010a140c01082a3010a019c281802103ca05dc0b180a3033a35ba0c9c08500ce083c0398115810606da042c10900f6019c281802103261d4c042811500e6019c0dbc4eb167d064e08a81e502c5045600f8073022a064c2c280150afe13d4056810900f614040db816b043a104463982730e32093a0dbcb8f03272f84084807b090a01cc033811501ba12e40db820303261a342c985590d2e208c672802d153106de5f0807300ce045406e80e3097206dc346806701ba2a642428bd5005a145c4238ce5100215643b58eb303ab04fc80f41b7974a2a642428bd5021201ec27d80730972019c281801b003e1d4c11d821508f2119c676813d072e0a345f64193906e019a038c48500e22a045cb8e8b15ed05de0bb8066822b0454039817980ce13ac0bbc6a51b950456084807b022a11ec3a941098be6064c0848177082a1b741bf84f519ea140400f8193021201cc0bb84150dba161c12086fd02de1c5450b874306fe08dc3a3806702f2219c10088cb116a06dc1a286c9219e31920c9c10902ee019c10880a303b609020bbc07300f604240c981d50e86007c00a858718e613d405686dd0a0205dc1bd83b104821bf438a816f0402060c46788b7036e232c45e83d51c610756084819300e616342c38c73114a22fc08989268327042436e85c9082e140c01082208213019c0c981090b92106443a410983ca1d1c3a1819300ce0844281802103aa042459f41d58906122482083f3090a019c244864d167e0d7c1848bfa832701cc2c68587022f1c644b8411580e6045403340cd9176232446588b50c2222e47928c6313e502065ee8b611c3e2a4a03dc177002a01ec37b8241004201cc066864704e2019c04084f5032600245da8dcb01f242ac056819d158e25dc08b419380ce140c0108108822f0f6c4898251120104562758dca819b01ec37b82412082033439b85030912008424281150c990336244819280f71cdc37b824100e612e438480670a06008400d84fb0e7605dc06681731436028c0f28dcb06a60d14683807b0e36193430f82cf088a031c079808f0416121408b87e30fd21fb461981d50aba170448388a91286249c46d89eb11c507565678efd153d045e4de8adc819b05dc39d87390dee09040398abf0d861b6c36c871b00ce13ac08b81d5167e03341928353068a1cac30888b511723dcc46541d580ce07a407c4117803e019c28081f10b0a))) (q (q (ReplayFast.packedGroup 6 0xadc135cf690116070665f8ff31a41041605782890011006e00d8ade810b0cac571401b810a006c0e040a78b4e0962052c2fd151d01be27582bb1895006e5b3806f05d6199425d8b87003600e42ed828f153213ac052855909221f8c6068ce31cee2d140dd8104814b3a942c78b450ae23a7c671406f85d62d9c052806f0532144c2978e071cb629c2037c4bb0cca145c14387d305320c94349883b10162c540268513019e32c4779800f176a029c0b98aaf02860db43b4876704d601bc3f687b51dc603fc2a542998a5e002458a40a5850a396429780a5059229ea052c4bb0cca145c026802d014a05ec349883b155e050c3eb87690ece170c3f287ed1a2e12a42af8bf6814b12ec28b804d155e050c3b487670ed6170c3f287ed1002345c25484a70abe2fdc4e380a5103d0a3e02884bb155e050c3b487670b861f948048f28838302145b3828f03820a64184430b85ca107a14cc513050a0cd414c803b066e396c18543378d1e0be45e687830f7a34ec7dc8bb4866b014425f84ef155e1d9c3b58aab100214e419881a50bb6169c6478bc68663396459b42859cb22dda0e0c28f16ce2fb428982851cb6070454c4285851e2fb40f88ba4838312ec0288287050a1f4a010c5130041006e25d805100724294188801b03821ffc3fe87e5181a1fb42488493182a334430482810a962034311432b80ba0022185ce5917250c2672c8bca84f32ac413c428f851e0bae72c8bc685333964547428f8a5e381c58a4279851e0022137c02d04f106f616e83c71ee90326192825b05de03220b8c60502e1056e1e382dd1cf60b341338c24810b021456f40c9976a06e4228836d13d206f44f2408781be0322042cbe705322d9c04382fb170e02142888e5b1749021627185111a22056c75e85590c0e00ec04286151cee305417885ab037614446dd8563146502163be806f0f4e02120adc5dd1d7a15645a28ce31cca41a2064c2eb0346056a043cbe705320bec5b385dd162a138c75e85111a2200ec06480531a2a021c31d826e810b021416142fb85f62f9a17ecb0501a62e4a17dcb6714ca2f1a173ca6516090b8658c8ab117950b2657a8ab116ed0b0e67c8bb4857f0a4c7d34085806a0b4c04242a980161522150c9f5034603e4621429996ce2f9c1398a98810b062c042429194e20a3e02e8a9c851b3a040f5816c85132fac02e8b12850f013425d907c850b2aac3b38aae84c314b4130427982863a62139c4bf009a41f44fb426f8b1216044d64269812a3a1a121c2d105b234cc6aa8bb5078a0064121426785760d3c1818d4484c318ec84f425d9a9a096209dcf711799005600a813a84b300546744255802a1be2129c01504a9094600a850680470054011406789c6186432d82b704a240ac6888f6904a634bc27b84f91fe6019c1d9841519b2053c399870684af28d4862425189c6261a127c3c71a9e419a123c2af007a259c1208019154e344a121c2bb1aaa004c2244241857639ca11dc2d9176908d67b78688844312ec664421986fe2652109c68f0425085e2708db903cb07944ca411d8aba26f408e8ce483e3146c0f84215a0c23cdc38a8a530ba1084e17c8eb084230dfc7c685690b31041600a803b034a3edc2d38d89020a418c62483cb002e352c224420f897632ea104c7fd181a3412102ce571e3d08063ff87fd00de30340ffc11f000e30c20f9d0bb059907c65e68785148507be03787a71b6d07a6189852d018a333c00c8f3300b61a6c15c8d5306c907962b5837e83bf0bac2c841dd8fda1dac0edcee300d6137c6b0410d80561ffc3fe88010fca1dac249810d092106de11e8e028327024c0158517097e12043ff87fd181a1fb45558c151cee40747718f7905f619cc17e8129053a064a0d7c0930056013428b84bf09021ffc3fe8801181a1fb43b58c151cee4074771806d050210d4094829d0f461f243ce88310c4617ec27885a10389064e27887a30b423e120c1c2b104da19343018fae82f7145c25f903719ca1f4c5aa8f790bee1b4c400827b0ed61ebc1d4826682f335f47c9804302ef18644e7416f832a364a0b4d03719ca1b4c41441638c3e3d7209ec9d91379048614b89c6823b2aac3f14117985a0a6c4ec8767139a40242484115805a145c25f855d19c9044e288804309be36ec60087011c8504462cc80bb0b2d042631a9006820719fc5c540cd8f1641aa061cc89160502ee36f8d2c815b2a1c7c08ebf084618ec2c08f7c8147032c32e408586da41ac2a440839722002457b40038242000c08e40818c3a143c6b98d4d0aca174203fc01505120a3c011407b897e30aa03bca311cae368c07b40738996388a038d045059d019e1ff8ff2804306bc634401f8b42321a00ac483178e01cc00a84eb1531006e28b83110fe212a200ac485003601ec00a80730eaa12e40388df30bca007c5e78b5d031a2f4a00fc01b00f600543aa807300e201942f28df30bb612e40408517047614ca00dc0730d4a006c2f98162803701ec00a869700ce01cc29e848510460084352800909721a343a787db02c613ac0bb801b0a6a20043b5801f00f6140427a85cf00ce121409f820b021201dc583826714d901de54b802d042d006e00a801b00ee07c200dc067014606a400d8bb080ef01ec28084f50b9e019c105810917b5008603d80150d4a019c039853d0012) (ReplayFast.packedGroup 6 0x88a036c085033a038c62181e102b2145c03680cb015200e44de855d0fc63394084caab002d032e8068a8e80db078428b8bc7005a047428b806c8153356453d4095810a06746e1800a80f71d9c00bcc0d0fda0712005cba5001601441098bec801702140ce8017012a32ac1688cf9176a2e940058b831cfe0932005c0430a2206645c3802900f60a6c1b680cb0ed2002c1244095802e199404a80a91706045c5e140a9827a2f1a04ac0170cca078428b8b93174601b608a89bd00da14d200bc09509e613dc27c8a9901ba00ec042819d038e145c05485350ffa303473b81bb02d6005c51d40a98d1a384c39890c6812b02147048a98810b025402081450a26128c0428c3d188a02a204ac0950549033e2fe82168153037c7678108812b05140d5851318de02165d280851cb20512042c14501520254042851302ba0c94067415d80820194192852f038102565a28145012a05e4054c085054902560a28085012a0a947c98b67064a144c28b852f05c602a48608009151d02a602082e3015233d4192852f01f22c145da82b7006e114465e8ce70c0e185c4eb84eb206e29441998a5a812b02145b3809700a2338c0df877d0f2e04040ba815d00360ef41098d370cbe2fb2042c145010a02542458330812b02140a28d67064a14bc53a8b370052002457381f113b2179c5a48047092102160a281ab0a26021467a80430916144c08082ed176a05fc04a80cb050902566b38a98810b05140d5851319ea0c942978085028a2f1c04a8d6715322e1c0268037090201ec086876919da0c443f285db022e124458c80478ab2011c7684145812e019c113814501ba30fc17180a302c22e020c0c2e3170505861138145046e037466381a9043105161138dad01462d0c11380a3152e2e8c1768101044e010c28880a3176a05fc06590051705032e14d807b05a607ba051c09700ce089c6d680a3028a025c03380cb200a2e4a065c0cb200a2cda065d00502c22c140658d4713922f2c1de8ced0d16365a0b0c1810202168428b805104263f0c0b042178eb220c431141e58bba2d9a051c145012e019c10b8b9116562dc413f81e5176a028c57b41e587a20db40f280cb15f109fe5b7827f176a0bb60d48db084ff00d40c0810107a20db40f284df1d7a15642b5811f06fe1e1c50487ed041636946684217842e025c033814504fe2f1a10cc51104310bae1b68bb484ff2e1c58a80cb01462ed41b681e589be079475e41ef86da07bc3b44217842e2d1210ccbb51a22138c1b686150431085e04b8067044e09fc06e865d176a085c1b68b8684ff0bac3b4827e85d70144109851709021e5c1348d970dea08a43b3827f95323c645c34229981a1fb460a8efd05e617ec311882b0f89089e5e38145812e051403341c59cee305477e8cd1086a0a0409481c51d521e720a2c14517cd01b63f187ed203a00b402687eb0eda01b413d895f0a2e3b8c09389d915563aaa0a2c145168a168401b89bd0aba04040c089f90fc61fa45da8c0b0f1a30cc0d482ed1b2e047c21085be828b05145a1822701c605141758095020208a430d8b12845312040268b83021a1f4c01682df08c6345c249827f001a089411e806d1b821d9c5558bea844f05145a182eb009a05140f08481012a04045d18b83021a0c44016804d0a2e30b414d8ced0ece40d42f087ed0452089c40c90cd09510516175802d009a145c0a280e3137a15743f58ce50eda1a34036829305be201a13fc77d0fde1ffc85387d2828b0bac0a2852f137a1fac3b68009164a2b9c78c8b2c828b00b40268517090202544de855d020206043ca8dbd0fc61fa43f58ce51bd2302c3f6878d0eda17fc6cb84a9094e376c37a84310cce09fc09381450f921962175cb45153203740a88be7041e1e544fc85db03762ed40d4821a849b26ec28b802b1e320a6c12687690ece0b0411482270f4e30343f68005182a3b8c80e836b05ea04a41c442e79ace0a9604b801a851b0b4c5da42879d9e2f1208bc02d022d045601687ff0ffa06bc3f28c0d0fda045468b8493182a3bf42ad82a484f32be4538807b15e909be25d84bf151508c62ed8d6c845b340c67a4177897e1a3c67687fd181a2f345828115162504260208f93020a35f40bb41058082144c13c82e912ea3edc1588b67020a042453a8a8f19c612ec01b8e1d1b05042625f810909de2cda084c2b104de0a34303826d045a08c40844105864a08dc5388b05009a00b40a1817b0b861a3408242798082144c29780cf038303e44c440cf8a5e02160048bc680cf006c04280cf041209e476780670a5e03dc30c84e31ed20adc01e8053038109ae01e8619056e09aa104cb670412006c04280cf050e27dc533428790021dac5b3801b010a033c7c88a6684d7138c13542098036021456d80cf96ce033c5f38517050e337c25c8208850f2d9c0678be7050e0a3e25d8bc6850f145c104c2091d25033e8028d4716ce0b9c58990050a5e2f0c0c180cf05d2263a0c1c00917850216042801b030609e45b38ae315ba2a8c6c78d0d158509e600d818316ce2b745328acc8307401417d41058c0e060a042c01b020a021413c80450c320a1c53341c18382330a042c01b020a14bc0428acc84f32d9c0268e9100362b6c082d005020a0a3c2978279136e2a3a147c27316cd0416802852f020a2f0a143c4e300a6)) (q (ReplayFast.packedGroup 6 0x92083c0310a2e3a247bc82d9052607645da4081802e00c40838081178d041e2f381070d1a3464287856709be126c705800f20a2346a040c04d0bce145c4c286150c1e35346bd81731b261dbc0ee8772804b005c6ac8117004a29c4026868d0bce00c423d903f025e1c5458185e7130a159c26f860f01021de46e940258062024428b84811e363a2401287ff100201347bc88490ed608e40a2c00d00d5045e25f8017022e051400b85310d1a035c19285e708f640fc086812f12ba26a41bf89c11c161f6c5c5899313320e9c132899e828b14c425c868d1ab2179c535850f130a159c3078215021a374c1088a6904163eca08bc4bf002e0094083c0d7064a179c23d86a5207e0434097895d13561c541bf89c51c161f6c4cd83a70e6a26842128264804b3564538401b8902009200bcba50016041c55d8017020e056400d84bb001614bc53381170289006e0ac8017020e006c01c815d097605442f98ab51bc23c7a0aec00b15c2002c7128aa082b314bc0058017020e07c40a2c009154504864ad87710ffe1dcc3b5876f0fda12ec78e875d0da604843ea4107820e2e1a09dc4bb0a2e1f4c3fe8c0d0fda305477e82f302d1041e00b82d51f560a6204ac18916cd005e00b8ba4804b1e943f690b6802f2f1c0388025002e041c6448094820f38a416a851700622acc25c868f0ede30345e6809517ce3ef45b3803f18fa2c5200bc01717d900965ba8071002e2e24012868f191229ec25f804d109238d45b38fff014100963478517004a2d9c2a68b82819317740c89042804b009450c802f14f21a3c0058517097e2124559819708bd009657a813b1705005e5e38071002e0324644810715060094094cd0916cd041e26f850f0ace126c0078c89001614bc01280fb196629c44ed8af4804b137c28785670936009400789850c1e185464485e71a9a323c0b980990ee61dac13c852d1bda0c7c1908e971ba503265d2801700e2041c5f38517170e05145b382d500163ef43468b670bba2c5402984df0c6206447148775186600fc79d80c9106a405c15e8d4b025215648348c35168a166c127412989be04a20a2ca19162904a61308f68820f041c03841098a5a097200bc109002e32245e3410d8e3e05f2084c01700e2041c5c8852f001602bc07a8051130a137c30a860f150612fc6a68e3516ce179c7ff8d7b014206b47a0825b05de1282083cb87012b276c54c401797ce2e9400b8071178e02541788f711829025602880af0016145c297809516ce03dc2ee819109c600fc5c38e2900621dbc3ba9043181a1e84614832f03f604fc4048e7900aa095a04ac0510a2e05442718b871c521dbc3f686971b46374c2b8854f0956187c341864b0e5e35ca038c00b15bd01b603883cd029e00fc24d8f6909ee01b46b94017953201443328517097e0254013801702e6364c7288ddd109238ec3b7877304f630343f6876b18523b8c0358435065a04a44c54017812a14bc00580af01ea199400b8ba313b62e0a082c32d1bed005e01384bf00a2145c2aa8b67020a14cc2ed8d6d0ee2320c04c801703361d9c5da806b08e63d2a082c555097e145c3ff87fd100206bc3b88c0d0ed61762065c7ff10021dc43b58cd70666332a051c027097e145c7bb88471d121ff41938f10812b002c560800b15ba199400d81e1012a12fc028851709023c64015829b0ed21d9c1608c0d0fda005c6148f551dc6070c13482f30bf608a431186af1cd620ba04ac00b157902161188b668017128c0058513012a02140518041187a311406f8ecf0209028e04b80a30016025c0d5801a8147006c04a8d690015021604a800b0086028c1748fb71abe0212051c00b012a1edc1524095801602540518c89051d028e04a84bb097e2a3425c8ff9001502560058085034a02546b3851319ea0a9204ac00b010a06942898cf5012a021404b80a319b6006a04ac00b010a06942898cf5012e002c04a8d630035025604a8c890015028e051800b010a06942d38513012e032c2ac85d10bce006a065cb0504f200dc6f340a3801602140d2851319ea002c17380a2812b002c04281a50b4e0252051c00b0a2602140d28cf501460144049800b010a06942d381590a26025c240801b03c2032c5b88b93150604343e985e70ba2156479481090fc5032e54c80970036002c04281a50b4e144c2f385d10ab22f1c4ec8f288147002c04281a50b4e02bc04ac52f188635ec07c406d820e05aa033c1831625002e04a80cb028a01b40058041046e025c033819d19b6028c5898ba3152e00a47308bc302ee27645f58493030208bc67a822d0c0e09c427b831b062e09b41d89010819701b4005809700ce35ac25c8cdf04dd028e071819d1bb1025600580971ad6019a036c09700ce01b46b5800a80db025c10480950196057403680a282bb0254065800b014602540ce80510a2e08b41788c290efa1f944de8bc6801b042c00641158d960c8c6738cbd071a426204ac00b19be12e404a40a982a20452005c0970946002c03384b9015228ec0a8811d80aa04566e98fb51b45032e25f84bb151902a600584bf153102560058085012e019c0ce8e6080170214005809700ce01b666d8b148017025c0338085033a002c0718c43012a01b45f58bc3170602a48068a968153014404985170902043429a85331556176c23d876703aa) (ReplayFast.packedGroup 6 0x145c3e98ce5193a1ff43698c0d0fda305477e8281105101760388053002e14bc02e87fb021202dc148405d8a5e04ea00dc05d00fe006c5e080a303e20252051c071015e1fec5d14095897e01c405189d914823eac5a6833320121d9c3ea401b80e2017403f8197097e01c46c9884900360414728407f82b201740298a8d00e228fc03f8c0d1cee06ec050827516ce066c00b89af176901fe25d80710fc61ff47af85b70621017600b80a900fe025458080b700fe0254580852f0152005c02e8286812b01c404a80a9064a065c00dc071004e013425f8091002e08dc28b8d9310921dbc3b987ed0ed63b8c7aa8ccb00d609ec1d48127053e1eb44138c4f0ae61ac42ce801b0c450256083807f81520c940388017046e00cc03f817b0d1a056c3fd809501ae00944ad82b105a2201a0adc071002e08dc0128ede80ff01fc0acc053152d04ee0048a7082670df403840a981522f1a083c053151d02a6297806700ff12ec6fe807080ef01c476f87730ed6204425d8017046e013466583330049014e00b80771a1a014a03bc07100a6034c3fd8bc680a7014c038801700ee02840ca8189176a056c5b3407780a601fc00b899d01522f1a029c017020e186415b803d00e2014c65f827c80a7145c00b8071020e138c30c8f69056e00f4005852f045e32fc099826d04d61b8c1bd82d10092014c02b838b0ca2027430f876f00ee1fb46cf4107978e005c15b807f00e202a408381971745041e03f868f02b102a6038852f102228fc347808280ff02a409d8071064a019403f810700e202a4192806500fe005c157851709c2366c5b381f70a9904ee08480a981522fb2083cc8917d502a60548107002d02a65e380a900e204ec51f90d5002e01c451f818916ce02840adc1cb056e00f4275815117e23c1c02b846b06e628f209dc52f0976005c15b807101060b840ac868d02762ed416b841a827704ec00b4159802e00f4038822f04c504ee32f82b7007a0acc69a8f6d078a336418b901681532f1c0ac8071006612ec00b82b7007a08dc0548fab02760b5c1948bb5182a1df43f28dea815314bc03880170946019c13a80a916cd056603884bb1039045e38a8e4c82133b3c00b40a9807a0adc0a884eb0116015427580a8820f13ac15b86190ea102de158883e814b08fc00b407f953a2ea41108bca80f71c546b9401780e2005c5c3406d81ae01fa012c4bb0a2e1dbc3b987ed0ed61f9c7aa87d5203e3d7c5a6827b075217dc36987ae802f009400b8cd500d9005e0128b6700da01ec2a08017004a12ec047895b05a2056203fc173009a00cc25d85af01420c440e481870b4e176c10d84f3027e424a03dc4bb009a0244240876f0ee61dac3f387d51ebe06dc5a6406d804a12ec00b8cc9153100965c38017064a2f1c08380250062145c26f806d097e078c5b3811705b22f9c0ae85350a660584349847b00f620ec421829d10a61d8c375845714c501b65e384df002e041c01280310a2e128c03682d105b202945b38e3d00fe06442ee8e9b20861dbc3ba868d181a1e8460a82f115320aec01f8bb506be113c22e846903f604fc783407f85b2137c54b803f176a2d0c03a824302b501b65e38107004a04245f38017153200c404d876f181a38f473b8c1505e201fc0f081bb00162d1405b803f1e76137c6da81b900d901fe018809b0ede303471e8e77182a0bc428b8fbd0d1a0aec26f803f00ea06ec2518b4520663d746a2860f00fe08cc0b2806c8213042400b407b9ca221140c2807a82c312fc0488517090235943b880990b6613c43348667182a32047aa415d832606ba0acc0d7176a11bc18382ff06c60a4c3468f76820f005c5e3802502b205740b081070d1a15545b380d702c6150466b8bb505a23bc20b1c04d097e145c3c041078aaa2d9c06b84bf020d05860b08e0b0251058629781610d1a0a2406b847b207e030c4ae9051039e1bdc007830f018a13cc6dd4161897e00c428b852f1d123de416c829305122ed406b81d882bb2c4c26f8ee50aaa2d9c02684bf0062145c3b787730fda1dac5444159962a2d6400b4109814a2d9a061c47b1be102966ac8a98804b009400b80c305b22d9c01880a503c638f40ac810904862a3a0acc50f1912159c26f8bb514ea126c0088edc821300c471e81e305b2128c1688bb5151e2cdc15d84eb1dba1d7c1338e8e814b0b445b38109014a143c2b384df0936004c6aa40a5864a3424052410996ce14bc0848c891a120a42084cbcb00ba2c12061c03101361dbc3f68c0d004a005c00580c30212014473b81bb09be143c2b3849b002600444c2860f0a2e1a942f28ff70b32163c10a81b10ae204c442584ab0572058a084cc890062026c28b81091932176c54c87730ed61dbc3f6804d03b5042664484bf02b2143c4c2860f0c2a32240848a6e82b314bc14840c38062026c3b787ed004a2d9c00b8517018601440f18a8d09d6179415d86a520663e6c61b861f0dbe368425540c3804a2d9c00b8d09151a034c06140818d723cba012c025002e02045e3412586da0654001408189be020208bc0510062145c04d8e89051611d43b78aab053a0a546068c151cee10d40928300811300fc0444081806226142b386150c1e35346bd8173035a02643bb876f0f56303460a82f10476181c23d86a51ba6082c1b2829305d60012012c1170102)))) (q (q (ReplayFast.packedGroup 6 0x3465da8b8706da0b4c068886315322fb414d868f14963dbc52b41178a1e028c077401780422f8400b8be7022e2f1c0048b15023a2a64260813c823b002c8648bd4822f144408b8b1500162f545a08b87023a2a6414d810917da1a3c7ce82ed0519047628880dd0265017651d8151219213ac08e401780422f8400b800b17aa2b7c5f38a99004e04845e3800909822c5456a89d917da124c315805c82432a6456f800b17aa048458a804b02122fb41e48ee4824313244318e23169618bc2f98579197237cc4ae8def02060d8200bcbe100422b7c0058bd500b23b5c5f6868f02422f1c0838b1502a22ad45f88559170e0b546cc8017034104860058bd51dae2fb4347803f1f5221345c38b151b320a4c042410b807a0adc042410789ae0344764885f06320c54851402180422e92041c00b172d00860858be10242041c0938b67162a008454c81431cb2134c5e38ad502da2fb43038dc680432c545b3803b00b23b5c5f6868f1cb200845e38bb5006e020c0978b8681070be411b828d06da34ec04187bb05261e9c6508962825f0adc5f890332092339a041c5e509ae277c7cd8c37189605540a6862f025e1d2c22083968043179401084fd0105049e09d8be0820f04840858be10276049c5b38bc717ce2c54083878f1531041e2ee8ed717da35240a287ff170e1f9415b810682b3135c329412797c2042c090813b0a222d045b38be7170e2c5409381458bba1a3c17c8d4902be20145a287bd1a760b0a09dc00b17a904860048bc717c2042c08bc00b17aa144429584c91d7a300402f84b30c52388c05d85810c2a024612a857d0e961bfc048825082172e945f08b6715be048458a80f7022e2f9c09d8bc702162a64260904e8217002c5ea8adf1dae135c7d08bed170e1a3c16a810b131904ee0058bd50a1e40845c38e2900621dcc3b581331532012c7cf41339a2241c47fe41178a36002c5ea85dd0322045c5e380331df213048218a990d1e04a676b8bec822f146c0058bd5022e1a3c093c10917d904865b3800b17aa2b7c0048bc710c62fb428c868f022e2f9c8108c89170e03ec54c829b1371045e0058bd50bba064410f9043170e009c7d48a9882171794177808306ba1c7c2078754802f181c00b408389a628a47bf85770c5e18a438b875508c211b404140b7930a159c731860f0c2a02dc2ab86c08213137c3f08dbf0c5614a400785770c963cec8298d72820f426c6ce400d8c0e0032065c02d098240da00ecd0b003a032a012c031004904162cc8c7918fd03a60cf8276819f15dc25740cd8a322aca065c6bd210102de2d281168113138c04440b38a0a07ca054c2d7031d029601e80e8814713240b34095872a35da048c7010d82154c2a88594802b00542bd408580b213543c9408389aa01fe7208e75072d01de6988bb080e31b6c62d406d80be3b2470780fa80d70bc46f6406199ae11d4744876f065a119202ec60704bd014e734806105720b12026c29300d1009616a80b0803717740df879a801b15640064017852640ca006c36d0a820d9c0668772801701b428b8053097e01c403580251b26009c00d853303ce2d9c66b853500ba1a341688077009a005c0058045012208dc2408ba304fa11bc30c82b101663d8c13682f1044a00343cc406b802e002c11f8017001601ac03b8d0d174501ae03580770016005c30c80850d1e08fc5f5406b80ee014c0058071002e01ac30c8d0916ce0214346807f1b26335c0b9819501420b445da808308de0ab4158835f06260c3484e8b12810b01c40298027009a12fc00b800b008a024428b84811eee212429a8e8905261ffc40082d104da1dac112814481073ffc5d1406b80a601c4041806b176a01fc0b7406b8cca01c4029806b1091020e00b800b00ee01c4029804d097e145c04180cb0a66176c03f8d93014202142878a00810b41cc589407f8d1a005c005861900e2014c02684bf0a2e01fa041c017001618640388053008a3ddc1498cbe80d701c40298027009a12fc0488017046e145c2408f770a6a2d5414b87fd10021dac035810b019e1d5a03bc053097e145c038804d0016005c30c81971dca21243b787730d1a01da03fc76f0ee601de3f6876b0c9e3d52029c053153101b6052800a80bb0ccc19488450ef63052012c071009a12fc00b82370a2e1dbc3b98771181a1dac3ff8c15199614d419680b2803701c466b84bf002e08dc28b87fd100230343b5885480172f1c02e84bf00e20094057808f00e2009451f8173015e017401384bf00a6002c28b852f01ea006c3ff8cd5010a0c4200dc0710ee2006c6458bb4803701c402e84bf0fca3d7c2ac8025147e006c15380a0804b017425f801b00e20094192815b19aa2d9c036808e804b01dc02e80710a5e00943b8807f12b500960388017046e020c5da80251915020e28b8071097e1ffc29a87690faa005c11b8333024101fe5da82d7010501de03b805d064a056c038801b0ff601b4094407780e2006c02e804d097e005c11b852f010604cc0908333019601dc3ea831102e61c7c3b485db0ba61f94736405d80a62a3402980710976017405780510ff601fc54e8213150501fe038805d015e1fec00d80531502199403f80711f560b4402980170a2e290416b83290ab22ed4117865f059a3d6c34e83bd14ea3eec5b3407f80e200cc25d8017046e) (q (ReplayFast.packedGroup 6 0x11c09d85190a5e36b402682a100962d9c36b8b44809b36b42648ebd0ab22ed42888b41008616b416f8e5f02e606d45b3804b008614445c3836d1b7601d40a183cd00060b2c24e8786808f14bc026807715be011c07985ad15d2343457a8af3176a06e403d40478a5e013456f80f3008e2d9a03dc14312b1013656f807702762c540268d0d170d013602584c9004e16b45da8541009a1dca03bcadf0a5e01dc0798b150a323b943b78c0d19de0bc416e8fa280ef1994352846f05ba3cd44ae80c317161f6c80d8d410595019e03b808500f627ec041806716d101ee03d8085978e01dc431813a8107382c6c6807a80ef2f1c03b8bec809b1dac79a86a508f6257437b8c470e46374c30a813f009a0dba03dc00b17ad01de03b85f30d3e11ec26f895d0e621cbc03d860f0222052c74b82b90c5a3d7203dc69f08f62574397873109be417c325814b0c4e403a03bc52f00ee03cc03d808316d2011c570408380f601dc29780f30016014c5b3804715a1014e294869b0c56103463b805280f72c5c0058b6b161101de6d6807716ce09cc5ea407796d62fb2033c5dd0a39011e2ee81431a52113c77287710ffe1dcc3b5876f181a00bc025851b164201a47ca82f11b9100e601c8c89002b019c01c84e3007e054400a8bf11c9e006403d401580722864033801500ee011c0b2800b172e020c56840478072005403b8ad700720034033816509c62ad42b180b5007e05442f98f1f0af60e4c783801508e604e463d81730526205c2ac8a1907a21a34032802f01321dbc3b9877518162f8c3c58c3316fe2e7401780471b322cf457281010b79020e005803f02a213845eb8b7901162c2203bc0dd0cb9005600a8a190071005600a8067807200fc006805d0109005600a8083173d017631f8645198213cc8114015807200fc00684e1002a021431f8645198213cc6544015801a00e402e801502d22b6202ec4e101ba30043228d94802b00e4006868d00ba05940a885f3002a002c01f8bd916f6058c585405d8072145404b800d191201dc04e869700cd00e65d2805d021600e202ec03900ba17b400a403980722ac4083810515622ef2027c36d032a046201ccbc700ba05945f0809b1ace00342f6816900b2135c0778d6705de04dc2f68d67156a15642b4837f157625cc551803902a211fc34681e100ca024c57182f9176a0db452a8a5913960eb437588590ec21bec0a38e6f1d0a048c027877d0efe1d6c3f2823d0929026e5f0816500ba00342f680b100b2135c04d80ef835a03bc34e84730e3e12c47bf854f0c7e18bc3a7856918f602143ed844d00260c8c4be409b801a1a3402e816517c2359c1778137016203fc019809b0ede30343bb87bd156a15a42b085591a3e06843038e111a9a0b2455a85ed02a23c7c5c482f91cde0cf419d81bb089e0a4c63d90770b9612b412840ff8066026c3b9878b03c2019455a85690ab20dfc0d0860b176a0db40ca812514b2047c07f848e816317b40058033063a026c3b78c0d016206b42398b0b17b2046c73740b1801600cc18e809b16f61dcc3c5876f181a2ad42ac803316162f645da8c3106da065477040678ede30345e7810d161d017602e8067020e02c45f0810580162ee2058c00900cf2f1c0828add02ca2f84082800d0d1a019c00580b1007a0adc0428bd2816316c44ad87730f161dbc606877710721ef4019851b1d1212e405885db02a22ad46d185590a9e2b146e2816b03423cb4401833b067a06ec0038293089e087483b874f02e6187c392811f0cf209145c2410595be2c540828e2f0c0e059a082cbe10a360034346803302763b5c0b68f6b032e3b943b787730eea302c3c58c330bb6157423983d109ae3b5c0328151156a3c7c082854f158a1ad43a78ead102e04045a2416d826e15740cb895b0ee61e2c3b78c0d00662ed45f6816d170d05be6078e6e82db0db40ff416b85f22faa0b4c00b15a5059e2f981511e3e0adc5f88ab50a9e2bc469741658d2e00320b1c2d5182e12e4045411b837631ea045c2f90d1e38a461d876f052630340458049186104062d081011026365c2df811b023e31541cf87cd0f221bea0b0c2b71935057e28d90b082bb30e419c40d19baa016426580d081df13cc27e80ee82b7179410a4153807a05120a7c2ef046a25fa0a2c2b713bd005601e815117e213ac00c8014827b32f46738cf92091032e01680cb098241fc7bd40158b3200542cb41338eaa11043a540158a9e0052097c00b17a5049e025829b051a258a05bc4c9016d048616b8cd6823b3dac5c140d181a241c42c0902309e612c205bc50f016d045e3aa81030ea504365e68be481eb13cc7fe40918a56388c5a5857d0b021804048811081a33ff4279803f0996361424f40b5871e054c564407b8ac600546d1404796fa2c346cc8bde8043053c5f9400d801a2e9200bc4d71f410036006801700422f845e385ed00122c5403d8d671532276456a8d17008e2fb203dc00b17aa2b7c03d8a990982276456a804b1ebe2fb42ac869d176a2c4423a8293058901ee56f800b17aa016476b8bed0d1e05440868ab517e22ed41778569170e0dfc25b80b4806b0bc46c8400d802e143c0108be100162f542f6811701461324810800d03563b4460085d50aca01ea006cb87006a2ed416984c915be0bbc0ca8bb301a203d4688800d1ff9) (ReplayFast.packedGroup 6 0x2b7a013c13b0046146c0008021176a11440c584d5008e00dc5c3828d06da3b5c5f682f91f7e0cf40df87bb0bca2d143e883f5004d00de5da80010a5e0014010832500722af44338137029d00b60028037004208046a44023804214bc000832500722d9a010c0050042000401180610a5e002c5cc81e1005a219c00b402d800200840058b99009a008a010c0230002012400280010a5e2ac401087fb17a900860118061000214bc0028ab1005a2a8c06f8e8305d200844c88b131616177425d824703460242016c001004600f4030800b00a600b4275800500362b7c06f8e83007e3e840d18b3880a700040118021009205a2016cadd01be019a011cba5004600b400082bb0a5e0014558808f0972014a016c001005a04ea029c86d17cd00b6002852f1562023c76b84b900a5008e5d28061000214bc0028ab1005a01ac55180230076037c04385dd15ce083c02c406b801600b4002800115be00ec06f81df010e019c00d81491671019e0a48bd280b30524585402d805a00142ae8bb50bba00040c684b915be00ec06f82350292002c0008b7b04820db44cc8589132d00b600080590076037c0168149025d0166000816915ba016426a8e6900a71a9402940239546008c589406196ce00046ac80010a5e00e45a84005800a2f1a02ec2f91cde07b419e4049807a051415782db1c1a33fc024904880a7000415d80051f5e1794037874b026629f2026c03b028a135c02c82b710ba32f4673813d209204d47158a29202e13fc1e28d36804f144c2d38026809300f40a2822f2036395c18184dc807f037c17480a4805b20840004027834a1752011c03b03bd008606f851318790016297802102ca0012010c0010042034c58a4021800200b40028ecf00020014011800b16f6146c013802116ce00c40c881e520863a3419286650916019426187f510821a4a013c00500023b5c013402d9dae0012013c00b000232245e840238002001472e805302d100860028089000100160008c89000900560cf810e800b04ec010852f000a005200fccf91689005600a80210a5e007a010cbe7004200545b340218002034c58a80010996016415d8cc31f52009c2ee80d302be008c00a802d009200840eb81b301562d12010c0010996016415d8cc30d1a0564317814d02aa0e5c01080d1007e16ac03a830507960b2c51b8c1317e9012600085830b1203d4514402d8bba0324018811c804f00040118ade802b000402c852f2076005200fc027003e03da013c0d10001008e26580df180241c475e402180b2132c604401f801a00042658ebd1802016402e86371986160425a4005801a00042658b4b00e6016431f86372049000609d8a99000a018402185110992126c600860f19be0084000801f008e008c294862b0cbe1f843898c1904b23c2402480bb0b02042408987050c8a0bc437282cd05a20b947108b150776200c22787b88047000400f8047064a14bc0118c3f195603e40d48b15170e0a6c1468f9d17d9008e1688b1517da011c84b8f9c8043001403084c90a2230040268b4a800b000400f8005178e2b7c05b8021009630c43be87711dca2f9a010c3250a5e003434b8bec800b00040138b1500c2008c56f84c9169618a4711852b004200b45f684c916962e1c000801f008e18bc29583d1064a14bc14d8e2905aa2b2c3bb82f105ee1ef43d58ec9190a01b40068fa501f6073c0e68cad040e3b2c101863f03c20e641dd845506d21f740028853207227740cb82c68043198c30c802080c300045e340238002008c013cbc710c62c52011c001003e008c03b8047004e12e403080b716090186711852b00022f1c016c0a300cd009e192802d00c240842648aa304b60bbc55e8b4b14ba0a6c31f8a48804701ec25c8b150002007c295805f16962b7c0238077064a14bc28a8cd70ee61dc43c587ff0a6e00345e386370c7e2f9c0138bb50bba066c5b3806b045e2fcc02285590046348407e906c80d71454023832505de2e1c14d8c3b00d6274203dc0770002007c0238adf00c3009c28a8e88805b2eac5e58acd004e0332000ca99010614bc0008325011600b4023896105360182016c02d0a5e0c940b28ae080c3059428d80cb171100b6025851b005a130403d80608117000419280830a5e00240b28b16808f0c9402340839532020c00040859dde06fc0b740838a5e0c940048ad5162901ee01684c10a3601ec79589610ffa0c9c848407b86520ccc24c8cee80032e94041861b00162f5400f8083010a2b7c2608caf028606243b9841d0ed6181c269807b000102165b38e0b01ae0c1c35280c3010a073c27f80c4810b0c1c23d86a50186257482887db1a1d020e58a8083010a007c04584c1005a050c59884ef1e721da42ed87e5092215647528b448117020c16f808501062d9c28981ab1afd0216045861b0109024665d8ae6810b2c545f3808b003e024400f84c101090246071802d09820b7c23189bc8117007c56f8ea317cd02160c68b668107007c260808f15bd019e0338ed280f70a4c7d7401f803e2f1a03bc51917d9019e51285770c2a347a00fc13b003e02dc5f3404d9d7a185431b8090803f007c5d240478a5e1a34006401f95322f1c03380470c362f1c03380470276007c56f8fcd037601345b3401f81ae217c0dd9047168a007c56f404d8bba050c4164047962a))) (q (q (ReplayFast.packedGroup 6 0xc4e14007974a369c5f64003806a0004008852309a217a400880130312000403284a3004e00f4657876f0ee61dd4606878b18662f9c6fe8e2f00461fcc5f680030c12182c5d28c311cde00dc0038f1503d60082001c003170d009e35380ed004e17e201ec011000202b45e340378b3a167c3e34003808a004476b8013031200dc01f8caf0ee61e2c3f38153027e3b5c15b803d045e000c5f44045800200440a982b71f0200f4543850b0b0205542c190150c6e217465f8d21026a31c4662403f802200040568bc8806f004400080ad178e004c657876f181a000400885210eee20e401b8c31000e3e0430f82f9010a2d1401f8be70a16405474e868d0cad00fe0098caf0ee61f9c3c58001002213440c4802f0aba3674010811f0c0e04fc1b48160806f306c5d240038aba36746668002806300042848ee90021009e54385830481008601781971bf100460088013802a2d9a008c01300220084012cc891531004e008802700420004284814309b2178c2b390551a86278c00986a70c2a183c69f8d4d09fe35e42e782a3000213642848bb500622e1a008cbd5005e2f9c74d876f181a30541788001004213640138011008a350c2b183ce80232f9c00880010042136433280270a12009401b8bb5170e00c40a18a98806f000401380110cca0084012802f1d361dbc6068c1505e21dcc3b5818900a2148471d81bb1c7a00dc35382dd007e29cc0a182bf049500de01f8b228023009c0108011006e00d45f4800109b200bc71e80510a3e062474d8e3b0ede2d1c0dd8c0d182a0bc4027806b1535013e26c85090286400c01f804e8023015c010803517ae00d40008509031200bc28f80511c7a13642b390551a86004471d8b47153606ec0a18c49034e013a02bcc89004300845e3402797aa01440138057005e018474d876f181a30c45d2406180da2e8202bc03500420624000802f00c2015c0368bbb20aa322418e8a911472027a036c2f91c7d015e02b80211791015e0008015012e02bc02b40618042000400a8097015e2e4402bcc891385008601080611749008600080210f3e2f5466a8a9880432f5466a8021153202bc04784b9195e1dbc6068c1505e206243ba87a1000203b435382bb0bf2176c02b402180c22e8400a848b0042000404b80af1c5e37f430384b9149a26cc35180f10c960aac03c807d0c6a3d247a7406b81da1aa2030c061091600845f64061995e1dbc6068bcd17a9013669c89b2802b0054000401d8d6a1aec1e6801c802b00d4026801517d900ce01a8ba6802b00cc00a8f711b4d01362fa8ba4806f00d45eb4027806a2fb200ac0330096148461882f90efa1dc43f2801500d6335c0d6850b064a17c401a8033005e02bc16882d5004e018476f84bd014240bc75381cb0e4215642b084950c0e00dc18e8d1f1d3900de2d384030d961d7a013cbc720aa2e1a00ac033002a012c618877d0ee202848144015806613940358015178614240cf85f1078e01340138b83006e00ac27e8523027e071c56440158066012c0358c310efa1dc417c85210be2025c0308cd7097a0b442d883c717a63c144d78f5b009a3d5c1038d1f06ea0052035c033009630c43be877102422ed2030c02f19de1e243be87710fca402c76f40278cc6009a02cc035153500ce54c8d59006500ee16b8ef6807311440548039067219c46ba4039867219a419f40358042268c000403381d600e2010cbc70042000401d8adf006a00cc0308dfd097a01645ea4061800200cc5f3403580761a6403280af09ca00cc0308be701e23b946fe8c2f0a8e1dbc25e84f90bb630346c384ed19de00d45ea4061815e023c25e8b6b17a9016627285f11a4a13e434c85250c5618cc0678c771d2e192c6e2859880ab06ac7cb402180422a6201dc50d1dfd00ce2928699210500865e38001004203ac5b3402180d62f5401080010076139c0198e3d195e1dbc6068e770376014460a82f10a3e1fb42928097168a197c02c8be70d321a1c342861f0c5a12ac2b8805519e6018427b859b0a7e176c6c34055888e015201dc0af011e1a8407684b912d613e4292803a80af02341b2813f1361008601089a515bd01562f7820480770aec1208155029a18c4845402182ca008406f803b0d360aec27581f9210e015c02a8c4080d73b5c54c40678a1a2592030c3c702e101760df8b4680b3149402c404f809e2e2202cc50b014d014e7b08bb4809f00c45da40278c2634f2002c00509d2009a002c0ed000901362d480e880930e3404a404793a609b201fcc130a0a06f201bc29b0096148417c82d51376385425c868d0a7d00c616c85410eee1dcc3d5878b024a27841548031009d00ae015804b05363862016c523099e1a9c4b740278d4e00ec15d90b31845009626d82bb01da1a9c8599012800300045f0402380021312010c00115ad007e0008b5e803700045de401780022e72005c00116fd0016286803b0f5240c41aa8f8a80030004297800515622c5401080470a5e000401083250072001400d809710ce002c00f801717a9007e011801b0002008409d8ed7170e38a416a80250eee1dbc3de8c0d00ba2fb200dc00100362b7c026813a8037006c000852f000a2ac458a401b804604ec013802d176a2b7c0028be70036007a016c0050002062c5c38be706da17742ae802d0251009e00080270616) (ReplayFast.packedGroup 5 0xe62748a98806700cc54c402d85ae00e2010c3d10041005e016807e8017002c00b4037806e008c00b4049899e0122018c0311499017e286803a80bb142c01dc02b10650086228851502ba00ea005c28d0015000e0108002803325a4001400d8032003202dc7c300050166839800280af00640a040559406000a029cb2f000501465a58002809f388c001400980060064004404d990a000a025cef5000501264328002808f074c0014045803203ea021c0bf000501060638002807f02e4001403d80322e9201bc0191721005e00c8016806b0064177403381aa000a018c0d9000500be0608002805b14ac001402b8a4e000a013c05f0005008e0118002803300042fa80010006036c293854309f2000c06d8527004e0c1c61380c50032016c82e82ce8053159c2878e4c804f0004353800301b6362c00180db0a4e00a401381e90006036c293804909ca125a014c00300b6074406040278006036c293830f03a60312011c5092185008618c80bd062a3d4a002c5ef0009007635f86b68027396400d400380062c52003c4e5002500163518752800700145f380031d5e0002001c0070002000c00a80e1153100565268000800f00d400e8015000e2e645ec802b134e000c000801501ca019c58e868d024d001e00e8ba5000200540018ebb006a00745e38c2d0ece3034003401d8002000c073800517ce178c0ab401580022e1c01a800300823d3428680af003a0b8c11780150bc63edc059802109ca008c65e8ce70c2e41241bd8111071604545db402389ca178c1178e33056a13fc69f864504e2011c63885ce80431aec3308dde802b00140018015136a2f4a00ec003000a3e4c5f3401580063c0454c805100063d340028be7006a401402a8007178e2d9c3bf84bd20f5001600080031fb600145d282f9003a000c0008015153203843d48ec509ce3d441688bd50d1a3c4c2288052802b00042f7801d174a0014001850d0d4641645ea8143137e00ac5e39005170d004e3518652800b00040018005002a039c6d48022800b004c01a8ba7000600040108035000a2a6a010c035003a000c0008015137e00b45eb40158066004e0108013003a26fc00a829b006a000c01190051711005600e80210026012c4df802902860004001850d00d21d9c6068e77182a06ec1788027002a008a013c03500ba0072011c0351791008601a8bd7000226d400140138026016200ec00316ce00040728a4c802b010c00e8dba8027000c00080e114990046031862f12d9000e56f801100062a62008c0130286012c0088001005e32bc3b9876b00d20a4c00a8031178e08ac0268be6802b000400a80af012e)) (q (ReplayFast.packedGroup 4 0x37ba002c005000e04fc0fa81bb008228b408b400b80020044266800b08c211b400b400980122f1a006cadf00be0002004c0230001001e0158000800b000422786a30bde00143aa86f7000e01247568baf0099001e001800f0012113c00285ef0d461d54272802303c2001c00e80710a9e165c0068def07260e2c460400d800617bc27280070046007422780050d461d54038854f0b2e2934004802b001e0784398800d1e7a27fc01f812d00a90036011844f000a17bc35187550dee139400680591895001e007844f000a293401d85ef0d461d5437b84e5001a13e401181e11e9e163c79781310d7e3cf4625800717fa3db2007cb6700620002006c0030e46311c040400b809e15dc2f786a300723472004c0331499000e00480230016007c00485670a1e137c24d800f0bca16644c2860f02b6082c0fe820d005e000c021400980120034285801a801b00ec00d400b80ba002c012800903c2006c72c80448017002401b801300a6006c00684df0ace143c74a802503c217942c78f2f0b3204c42a988c100520edc38f8bb5001600d44c1400d898e2894006863700a1004e02980128013017400440398c520142012c0250002142c01c40258bc60024012801a807300cc01c804a807f0a0c01f805707722304095810304a6192a022c0650089) (ReplayFast.packedGroup 2 0x2a000c019800080070004001800d000a00240188e0519aa2d8a002cbd5000201240058bed000600040088bb5001a00240188aff00321334013803d16ce2f9c76f85ef0d4629343bb87750f7a1e840028f4f0ab2378c30386550526008401682f1168a013402d8047076a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25792 : (runProg 6 (evenMask 217) (s25792,get4 s25792 0) p25792).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h38 h47 h54 h74 h85 h108 h111 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6677 u47 47) u54 54) u111 111) u118 118)
  have u89 := (R (R (R (R Z6678 u47 47) u54 54) u111 111) u118 118)
  have u59 := (R (R (R (R Z6679 u47 47) u54 54) u111 111) u118 118)
  have u123 := (R (R (R (R Z6680 u47 47) u54 54) u111 111) u118 118)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s25792 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z806,Z5111,Z806,Z806⟩,Z1532,(R u121 Z2516 121)⟩,⟨⟨Z186,(R Z3992 u8 8),Z186,Z186⟩,⟨(R u27 Z954 27),(R (R Z6824 u47 47) u111 111),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 (R u1 Z1672 1) 37),Z2853⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4424,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1170 u21 21),Z7131,(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u101 Z1898 101),(R u121 Z3143 121)⟩,⟨⟨(R u10 Z678 10),(R Z4801 u8 8),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1363 27),(R (R Z7552 u47 47) u111 111),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u108 Z2253 108),Z3386⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z828,Z5163,Z828,Z828⟩,Z1551,Z2606⟩,⟨⟨Z285,Z4072,Z285,Z285⟩,⟨(R Z1013 u52 52),(R (R Z6896 u47 47) u111 111),(R Z1013 u52 52),(R Z1013 u52 52)⟩,Z1763,Z2895⟩,⟨⟨(R u10 Z485 10),Z4508,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1194,(R (R Z7304 u54 54) u118 118),Z1194,Z1194⟩,(R u37 Z1974 37),Z3203⟩,⟨⟨Z701,(R Z4845 u8 8),Z701,Z701⟩,⟨(R u27 Z1398 27),(R (R Z7673 u47 47) u111 111),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u37 Z2285 37),Z3472⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3831,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z894,(R Z5191 u124 124),Z894,Z894⟩,(R u91 Z1586 91),(R u116 Z2683 116)⟩,⟨⟨(R Z348 u69 69),Z4152,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1069 85),(R (R Z6977 u47 47) u111 111),(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z1831,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u10 Z566 10),Z4604,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1228,(R (R Z7383 u47 47) u111 111),Z1228,Z1228⟩,Z2059,(R u128 Z3300 128)⟩,⟨⟨Z729,(R (R Z4886 u8 8) u124 124),Z729,Z729⟩,⟨(R Z1470 u25 25),(R (R Z7754 u47 47) u111 111),(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R Z2355 u38 38),Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z924,(R Z5677 u124 124),Z924,Z924⟩,(R u128 Z1636 128),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z392,Z4276,Z392,Z392⟩,⟨(R u85 Z1126 85),(R (R Z7029 u47 47) u111 111),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u108 Z1859 108),(R u121 Z2981 121)⟩,⟨⟨Z643,(R Z4754 u8 8),Z643,Z643⟩,⟨Z1250,(R (R Z7465 u54 54) u118 118),Z1250,Z1250⟩,(R u108 Z2144 108),Z3337⟩,⟨⟨Z777,Z5087,Z777,Z777⟩,⟨Z1510,(R (R (R (R Z7809 u47 47) u54 54) u111 111) u118 118),Z1510,Z1510⟩,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3716,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z812,Z5117,Z812,Z812⟩,Z1537,Z2551⟩,⟨⟨Z190,(R Z4008 u8 8),Z190,Z190⟩,⟨(R u91 Z977 91),Z6840,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 (R u65 Z1704 65) 101),Z2857⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4444,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u85 Z1178 85),(R (R Z7140 u47 47) u111 111),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u101 Z1932 101),Z3158⟩,⟨⟨(R u10 Z682 10),(R Z4806 u8 8),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7559 u47 47) u111 111),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u108 Z2262 108),Z3413⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3786,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u1 Z840 1),Z5174,(R u1 Z840 1),(R u1 Z840 1)⟩,(R u27 Z1558 27),(R u116 Z2623 116)⟩,⟨⟨(R Z296 u69 69),Z4088,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u116 Z1022 116),Z6920,(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z1788,(R u128 Z2905 128)⟩,⟨⟨(R u27 Z531 27),Z4548,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1205,Z7334,Z1205,Z1205⟩,(R u101 Z1996 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z711,(R Z4852 u8 8),Z711,Z711⟩,⟨(R u27 Z1402 27),(R (R Z7685 u54 54) u118 118),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u101 Z2320 101),Z3491⟩⟩,⟨⟨⟨Z88,Z3840,Z88,Z88⟩,⟨Z904,Z5317,Z904,Z904⟩,(R u91 Z1596 91),(R u116 Z2692 116)⟩,⟨⟨Z380,Z4176,Z380,Z380⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6993,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u116 Z1847 116),(R u57 Z2949 57)⟩,⟨⟨Z596,Z4668,Z596,Z596⟩,⟨Z1233,(R (R Z7395 u54 54) u118 118),Z1233,Z1233⟩,Z2063,(R u128 Z3310 128)⟩,⟨⟨Z752,Z4906,Z752,Z752⟩,⟨(R u85 Z1482 85),(R (R Z7761 u47 47) u111 111),(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2371,Z3579⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3879,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z930,Z6737,Z930,Z930⟩,Z1643,Z2810⟩,⟨⟨Z396,Z4320,Z396,Z396⟩,⟨Z1133,Z7071,Z1133,Z1133⟩,(R u116 Z1863 116),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨(R Z665 u69 69),(R Z4759 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1307,(R (R Z7481 u47 47) u111 111),Z1307,Z1307⟩,(R u108 Z2155 108),Z3352⟩,⟨⟨Z783,Z5091,Z783,Z783⟩,⟨Z1515,(R (R Z7835 u47 47) u111 111),Z1515,Z1515⟩,(R u128 Z2475 128),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z818,Z5134,Z818,Z818⟩,Z1541,(R u116 Z2571 116)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4024 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z985,(R (R Z6853 u54 54) u118 118),Z985,Z985⟩,(R Z1734 u38 38),(R (R (R Z2880 u52 52) u54 54) u64 64)⟩,⟨⟨(R u10 Z471 10),Z4468,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1183,(R (R Z7158 u47 47) u111 111),Z1183,Z1183⟩,(R u101 Z1938 101),(R (R Z3182 u54 54) u64 64)⟩,⟨⟨Z686,(R Z4811 u8 8),Z686,Z686⟩,⟨(R u91 Z1387 91),(R (R Z7647 u47 47) u111 111),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u108 Z2271 108),Z3434⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3792,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z866 65),Z5179,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u27 Z1565 27),Z2632⟩,⟨⟨(R Z322 u8 8),Z4116,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u116 Z1028 116),Z6932,(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z1813,(R u57 Z2926 57)⟩,⟨⟨(R u91 Z548 91),Z4568,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1212,(R (R Z7350 u54 54) u118 118),Z1212,Z1212⟩,Z2028,(R u128 Z3246 128)⟩,⟨⟨(R Z718 u74 74),(R Z4863 u8 8),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1422 91),(R (R Z7707 u47 47) u111 111),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2332,Z3510⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3859,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z909,Z5363,Z909,Z909⟩,Z1620,(R (R u116 Z2697 116) u124 124)⟩,⟨⟨Z384,Z4196,Z384,Z384⟩,⟨Z1095,(R (R Z7004 u47 47) u111 111),Z1095,Z1095⟩,Z1851,(R u57 Z2953 57)⟩,⟨⟨(R u108 Z609 108),Z4704,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1238,(R (R Z7431 u54 54) u118 118),Z1238,Z1238⟩,(R u121 Z2096 121),(R u128 Z3314 128)⟩,⟨⟨Z761,Z5073,Z761,Z761⟩,⟨Z1500,(R (R Z7782 u47 47) u111 111),Z1500,Z1500⟩,Z2377,Z3599⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3883,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z934,(R (R Z6745 u54 54) u118 118),Z934,Z934⟩,(R u128 Z1647 128),Z2816⟩,⟨⟨Z400,Z4336,Z400,Z400⟩,⟨Z1148,Z7076,Z1148,Z1148⟩,(R (R u37 Z1888 37) u38 38),(R u57 Z3112 57)⟩,⟨⟨(R Z670 u69 69),(R (R Z4765 u8 8) u124 124),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1329 u25 25),(R (R Z7509 u54 54) u118 118),(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2170,Z3373⟩,⟨⟨Z793,Z5098,Z793,Z793⟩,Z1520,(R u108 Z2479 108),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z823,Z5156,Z823,Z823⟩,Z1546,(R u116 Z2583 116)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4040 u8 8) u124 124),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1000,(R (R (R (R Z6875 u47 47) u54 54) u111 111) u118 118),Z1000,Z1000⟩,Z1759,(R u116 Z2891 116)⟩,⟨⟨(R u10 Z480 10),Z4484,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u85 Z1188 85),(R (R Z7170 u54 54) u118 118),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u37 Z1961 37),Z3194⟩,⟨⟨(R u10 Z690 10),(R Z4831 u8 8),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1394,(R (R Z7657 u54 54) u118 118),Z1394,Z1394⟩,(R (R u108 Z2275 108) u124 124),Z3446⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z884,(R Z5187 u124 124),Z884,Z884⟩,(R u27 Z1572 27),(R u116 Z2676 116)⟩,⟨⟨Z332,Z4136,Z332,Z332⟩,⟨(R u116 Z1033 116),(R (R Z6943 u54 54) u118 118),(R u116 Z1033 116),(R u116 Z1033 116)⟩,Z1818,(R u121 Z2933 121)⟩,⟨⟨(R u91 Z557 91),Z4584,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1222 u8 8),(R (R Z7367 u54 54) u118 118),(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R (R Z2037 u8 8) u38 38),(R u128 Z3293 128)⟩,⟨⟨(R Z723 u74 74),(R Z4869 u8 8),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1428 91),(R (R Z7736 u47 47) u111 111),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2345,Z3545⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3863,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z920,(R Z5440 u124 124),Z920,Z920⟩,(R Z1631 u64 64),(R (R Z2722 u21 21) u54 54)⟩,⟨⟨Z388,Z4216,Z388,Z388⟩,⟨Z1112,(R (R Z7013 u54 54) u118 118),Z1112,Z1112⟩,(R u108 Z1855 108),(R u121 Z2977 121)⟩,⟨⟨Z618,(R Z4733 u8 8),Z618,Z618⟩,⟨Z1244,(R (R Z7448 u47 47) u111 111),Z1244,Z1244⟩,Z2117,Z3319⟩,⟨⟨(R Z773 u111 111),Z5081,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1504,(R (R Z7794 u54 54) u118 118),Z1504,Z1504⟩,Z2381,Z3614⟩⟩,⟨⟨⟨Z179,(R Z3976 u8 8),Z179,Z179⟩,⟨(R u27 Z941 27),(R (R Z6801 u47 47) u111 111),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u128 Z1651 128),Z2831⟩,⟨⟨Z404,Z4364,Z404,Z404⟩,⟨Z1158,(R (R Z7115 u54 54) u118 118),Z1158,Z1158⟩,(R u101 Z1892 101),(R u121 Z3136 121)⟩,⟨⟨Z674,(R (R Z4781 u8 8) u124 124),Z674,Z674⟩,⟨(R Z1355 u89 89),(R (R Z7534 u47 47) u111 111),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u108 Z2205 108),Z3380⟩,⟨⟨Z800,Z5103,Z800,Z800⟩,Z1528,(R u57 Z2497 57),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3692,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z808,(R Z5112 u124 124),Z808,Z808⟩,Z1533,(R u121 Z2529 121)⟩,⟨⟨Z187,(R Z3996 u8 8),Z187,Z187⟩,⟨(R u91 Z967 91),(R (R Z6826 u54 54) u118 118),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 (R u65 Z1692 65) 101),Z2854⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4428,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u85 Z1175 85),(R (R Z7132 u47 47) u111 111),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u101 Z1899 101),(R u121 Z3144 121)⟩,⟨⟨Z679,(R Z4802 u8 8),Z679,Z679⟩,⟨(R u27 Z1364 27),(R (R Z7554 u54 54) u118 118),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u108 Z2256 108),Z3388⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3778,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z829,Z5164,Z829,Z829⟩,Z1552,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z287,Z4076,Z287,Z287⟩,⟨(R Z1014 u52 52),(R (R Z6898 u54 54) u118 118),(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z1765,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨(R u27 Z515 27),Z4512,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1199,(R (R Z7315 u47 47) u111 111),Z1199,Z1199⟩,(R u101 Z1985 101),(R Z3209 u118 118)⟩,⟨⟨Z705,(R (R Z4846 u8 8) u124 124),Z705,Z705⟩,⟨(R u27 Z1399 27),(R (R Z7675 u54 54) u118 118),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u101 Z2307 101),Z3477⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z896,Z5192,Z896,Z896⟩,(R u91 Z1590 91),(R u116 Z2685 116)⟩,⟨⟨(R Z349 u69 69),Z4156,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1070 85),(R (R Z6979 u54 54) u118 118),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R (R Z1842 u44 44) u52 52),Z2946⟩,⟨⟨(R u10 Z576 10),(R Z4612 u124 124),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1229,(R (R Z7385 u54 54) u118 118),Z1229,Z1229⟩,Z2060,(R u128 Z3304 128)⟩,⟨⟨Z735,(R Z4887 u8 8),Z735,Z735⟩,⟨(R (R Z1473 u21 21) u25 25),(R (R Z7756 u54 54) u118 118),(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,Z2362,Z3574⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z925,(R Z5714 u124 124),Z925,Z925⟩,Z1640,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z393,Z4280,Z393,Z393⟩,⟨(R u85 Z1127 85),(R (R Z7034 u54 54) u118 118),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u116 Z1860 116),(R u121 Z2982 121)⟩,⟨⟨Z647,(R Z4755 u8 8),Z647,Z647⟩,⟨Z1251,(R (R Z7476 u54 54) u118 118),Z1251,Z1251⟩,(R u108 Z2145 108),Z3339⟩,⟨⟨Z778,Z5088,Z778,Z778⟩,⟨Z1511,(R (R Z7810 u47 47) u111 111),Z1511,Z1511⟩,(R u108 Z2472 108),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z814,Z5129,Z814,Z814⟩,Z1538,Z2561⟩,⟨⟨Z191,(R Z4012 u8 8),Z191,Z191⟩,⟨(R u91 Z979 91),Z6842,(R u91 Z979 91),(R u91 Z979 91)⟩,Z1712,Z2858⟩,⟨⟨(R u10 Z460 10),Z4448,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1180,(R (R Z7142 u54 54) u118 118),Z1180,Z1180⟩,(R u101 Z1933 101),(R (R Z3179 u54 54) u64 64)⟩,⟨⟨(R u10 Z683 10),(R Z4807 u8 8),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1379 91),(R (R Z7564 u54 54) u118 118),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u108 Z2264 108),Z3415⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3787,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z852 u21 21) u25 25),(R Z5175 u124 124),(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,(R u27 Z1559 27),(R u116 Z2626 116)⟩,⟨⟨(R Z297 u69 69),Z4100,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u116 Z1025 116),Z6921,(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z1791,(R u57 Z2915 57)⟩,⟨⟨(R u91 Z541 91),Z4556,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1206,(R (R Z7338 u47 47) u111 111),Z1206,Z1206⟩,(R u101 Z1997 101),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨Z712,(R Z4855 u8 8),Z712,Z712⟩,⟨(R u27 Z1403 27),(R (R Z7694 u54 54) u118 118),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u101 Z2322 101),Z3495⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3845,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z905,Z5323,Z905,Z905⟩,(R u91 Z1597 91),(R (R u116 Z2694 116) u124 124)⟩,⟨⟨Z381,(R Z4180 u124 124),Z381,Z381⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z6996 u47 47) u111 111),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,Z1848,(R u57 Z2950 57)⟩,⟨⟨(R u108 Z598 108),(R Z4684 u124 124),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1234,(R (R Z7408 u54 54) u118 118),Z1234,Z1234⟩,(R u57 Z2067 57),(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z753,Z4953,Z753,Z753⟩,⟨(R u85 Z1487 85),(R (R Z7766 u54 54) u118 118),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2373,Z3589⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3880,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z931,Z6738,Z931,Z931⟩,Z1644,Z2811⟩,⟨⟨Z397,Z4324,Z397,Z397⟩,⟨Z1135,Z7072,Z1135,Z1135⟩,(R u116 (R u108 Z1864 108) 116),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R Z666 u69 69),(R Z4761 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1318,(R (R Z7486 u54 54) u118 118),Z1318,Z1318⟩,(R u108 Z2157 108),Z3353⟩,⟨⟨Z784,Z5093,Z784,Z784⟩,⟨Z1516,(R (R Z7840 u54 54) u118 118),Z1516,Z1516⟩,Z2476,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3749,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z819,(R Z5135 u124 124),Z819,Z819⟩,Z1542,Z2577⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4028 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z989,(R (R Z6860 u54 54) u118 118),Z989,Z989⟩,(R Z1735 u38 38),(R (R (R Z2881 u52 52) u54 54) u64 64)⟩,⟨⟨(R u10 Z472 10),Z4472,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1184,(R (R Z7160 u54 54) u118 118),Z1184,Z1184⟩,(R u101 Z1940 101),(R (R Z3184 u54 54) u64 64)⟩,⟨⟨Z687,(R Z4814 u8 8),Z687,Z687⟩,⟨(R u91 Z1388 91),(R (R Z7649 u54 54) u118 118),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R u108 Z2272 108) u124 124),Z3437⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3805,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z5180 u124 124),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u27 Z1566 27),Z2639⟩,⟨⟨(R Z323 u8 8),Z4124,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1029,Z6935,Z1029,Z1029⟩,Z1814,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u91 Z550 91),Z4572,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1214,Z7353,Z1214,Z1214⟩,(R (R Z2033 u8 8) u38 38),Z3252⟩,⟨⟨(R Z719 u74 74),(R Z4864 u8 8),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1423 91),(R (R Z7720 u54 54) u118 118),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2333,Z3512⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z911,Z5433,Z911,Z911⟩,(R Z1628 u64 64),(R (R u116 Z2698 116) u124 124)⟩,⟨⟨Z385,Z4200,Z385,Z385⟩,⟨Z1106,(R (R Z7006 u54 54) u118 118),Z1106,Z1106⟩,(R u116 (R u108 Z1852 108) 116),(R u57 Z2954 57)⟩,⟨⟨(R u108 Z610 108),(R Z4724 u124 124),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1239,Z7438,Z1239,Z1239⟩,(R u121 Z2102 121),(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z764,Z5074,Z764,Z764⟩,⟨Z1501,(R (R Z7784 u54 54) u118 118),Z1501,Z1501⟩,Z2378,Z3602⟩⟩,⟨⟨⟨Z172,Z3884,Z172,Z172⟩,⟨Z935,(R (R Z6774 u47 47) u111 111),Z935,Z935⟩,(R u128 Z1648 128),Z2819⟩,⟨⟨Z401,Z4340,Z401,Z401⟩,⟨Z1154,(R (R Z7079 u54 54) u118 118),Z1154,Z1154⟩,(R u101 Z1889 101),(R u57 Z3118 57)⟩,⟨⟨Z671,(R Z4766 u8 8),Z671,Z671⟩,⟨Z1344,(R (R Z7519 u54 54) u118 118),Z1344,Z1344⟩,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3375⟩,⟨⟨Z796,(R Z5099 u124 124),Z796,Z796⟩,Z1521,(R u128 (R u108 Z2480 108) 128),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z825,Z5158,Z825,Z825⟩,Z1547,Z2587⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4044 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1001,(R (R Z6876 u47 47) u111 111),Z1001,Z1001⟩,Z1760,(R u116 Z2892 116)⟩,⟨⟨(R u10 Z481 10),Z4488,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u85 Z1189 85),Z7296,(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u37 Z1962 37),(R u128 Z3196 128)⟩,⟨⟨Z691,(R Z4834 u8 8),Z691,Z691⟩,⟨(R u27 Z1395 27),Z7661,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2276,Z3449⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z885,Z5188,Z885,Z885⟩,(R u91 Z1580 91),(R u116 Z2677 116)⟩,⟨⟨Z334,Z4140,Z334,Z334⟩,⟨(R u116 Z1034 116),(R (R Z6954 u47 47) u111 111),(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z1819,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z558 91),Z4588,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1224 u8 8),Z7368,(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z2055,(R u128 Z3294 128)⟩,⟨⟨Z724,(R Z4874 u8 8),Z724,Z724⟩,⟨(R Z1446 u124 124),(R (R Z7738 u54 54) u118 118),(R Z1446 u124 124),(R Z1446 u124 124)⟩,Z2348,Z3546⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3864,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z921,Z5454,Z921,Z921⟩,(R Z1632 u64 64),(R u101 Z2738 101)⟩,⟨⟨Z389,Z4220,Z389,Z389⟩,⟨(R u85 Z1122 85),(R (R Z7022 u47 47) u111 111),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u116 Z1856 116),(R u121 Z2978 121)⟩,⟨⟨Z621,(R Z4736 u8 8),Z621,Z621⟩,⟨Z1247,(R (R Z7450 u54 54) u118 118),Z1247,Z1247⟩,Z2134,Z3321⟩,⟨⟨(R Z774 u111 111),Z5084,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1505,(R (R Z7803 u47 47) u111 111),Z1505,Z1505⟩,Z2435,Z3615⟩⟩,⟨⟨⟨Z182,(R Z3980 u8 8),Z182,Z182⟩,⟨(R u27 Z945 27),(R (R Z6803 u54 54) u118 118),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u128 Z1652 128),Z2839⟩,⟨⟨Z405,Z4384,Z405,Z405⟩,⟨Z1167,Z7116,Z1167,Z1167⟩,(R u101 Z1894 101),(R u121 Z3137 121)⟩,⟨⟨Z675,(R Z4787 u8 8),Z675,Z675⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z7536 u54 54) u118 118),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R (R Z2222 u111 111) u123 123),Z3382⟩,⟨⟨(R Z803 u8 8),Z5105,(R Z803 u8 8),(R Z803 u8 8)⟩,Z1529,(R u57 Z2499 57),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3694,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z809,Z5113,Z809,Z809⟩,Z1534,Z2537⟩,⟨⟨Z188,(R Z4000 u8 8),Z188,Z188⟩,⟨(R u91 Z971 91),Z6827,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 (R u65 Z1698 65) 101),Z2855⟩,⟨⟨(R u65 Z443 65),Z4432,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1176 85),(R (R Z7134 u54 54) u118 118),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u101 Z1901 101),(R u121 Z3150 121)⟩,⟨⟨Z680,(R Z4803 u8 8),Z680,Z680⟩,⟨(R u27 Z1371 27),Z7555,(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u108 Z2258 108),Z3390⟩⟩,⟨⟨⟨Z35,Z3780,Z35,Z35⟩,⟨Z830,Z5171,Z830,Z830⟩,Z1553,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z294 u69 69),Z4080,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1016,Z6899,Z1016,Z1016⟩,Z1773,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R u27 Z518 27),Z4516,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1201,(R (R Z7317 u54 54) u118 118),Z1201,Z1201⟩,(R u101 Z1987 101),Z3211⟩,⟨⟨Z706,(R Z4847 u8 8),Z706,Z706⟩,⟨(R u27 Z1400 27),(R (R (R (R Z7679 u47 47) u54 54) u111 111) u118 118),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u101 Z2310 101),Z3486⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z898,Z5199,Z898,Z898⟩,(R u91 Z1591 91),(R u116 Z2686 116)⟩,⟨⟨(R Z350 u69 69),Z4164,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1073 85),Z6986,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R (R Z1843 u44 44) u52 52),(R u57 Z2947 57)⟩,⟨⟨(R u10 Z579 10),Z4616,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1230,(R (R (R (R Z7389 u47 47) u54 54) u111 111) u118 118),Z1230,Z1230⟩,Z2061,(R u128 Z3305 128)⟩,⟨⟨(R Z747 u47 47),(R (R Z4898 u8 8) u124 124),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u85 Z1475 85),Z7757,(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2365,Z3575⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨Z927,Z6723,Z927,Z927⟩,(R u128 Z1641 128),Z2806⟩,⟨⟨Z394,Z4292,Z394,Z394⟩,⟨(R u85 Z1129 85),Z7060,(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u116 (R u108 Z1861 108) 116),(R Z2998 u124 124)⟩,⟨⟨Z650,(R Z4756 u8 8),Z650,Z650⟩,⟨Z1252,Z7477,Z1252,Z1252⟩,Z2148,Z3341⟩,⟨⟨Z780,Z5089,Z780,Z780⟩,⟨Z1512,(R (R Z7815 u54 54) u118 118),Z1512,Z1512⟩,(R u128 (R u108 Z2473 108) 128),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z815,Z5131,Z815,Z815⟩,Z1539,(R (R Z2563 u52 52) u54 54)⟩,⟨⟨Z192,(R Z4016 u8 8),Z192,Z192⟩,⟨(R u91 Z980 91),(R (R Z6843 u47 47) u111 111),(R u91 Z980 91),(R u91 Z980 91)⟩,Z1726,Z2859⟩,⟨⟨(R u10 Z463 10),(R Z4460 u124 124),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1181,Z7146,Z1181,Z1181⟩,(R u101 Z1935 101),(R (R Z3180 u54 54) u64 64)⟩,⟨⟨(R u10 Z684 10),(R Z4809 u8 8),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1380 91),(R (R Z7640 u54 54) u118 118),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u108 Z2267 108),Z3417⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z859 65),Z5176,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u27 Z1560 27),(R u116 Z2627 116)⟩,⟨⟨(R Z298 u69 69),Z4108,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1026,Z6926,Z1026,Z1026⟩,Z1808,(R u57 Z2923 57)⟩,⟨⟨(R u91 Z544 91),Z4560,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1208,(R (R Z7340 u54 54) u118 118),Z1208,Z1208⟩,(R u101 Z2000 101),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨Z713,(R Z4861 u8 8),Z713,Z713⟩,⟨(R u27 Z1404 27),Z7699,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2329,Z3508⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z906,Z5329,Z906,Z906⟩,(R u91 Z1598 91),(R (R u116 Z2695 116) u124 124)⟩,⟨⟨Z382,Z4184,Z382,Z382⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z6998 u54 54) u118 118),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u108 Z1849 108),(R u57 Z2951 57)⟩,⟨⟨(R u108 Z600 108),Z4688,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1235,Z7428,Z1235,Z1235⟩,(R u57 Z2076 57),(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z755,Z5066,Z755,Z755⟩,⟨(R u85 Z1493 85),(R (R Z7771 u47 47) u111 111),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2374,Z3593⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3881,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z932,Z6742,Z932,Z932⟩,(R u128 Z1645 128),Z2813⟩,⟨⟨Z398,Z4328,Z398,Z398⟩,⟨Z1138,Z7073,Z1138,Z1138⟩,(R u37 Z1879 37),Z3105⟩,⟨⟨(R Z668 u69 69),(R Z4762 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u10 Z1324 10),Z7506,(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2160,Z3359⟩,⟨⟨Z787,Z5095,Z787,Z787⟩,⟨Z1518,(R (R (R (R Z7846 u47 47) u54 54) u111 111) u118 118),Z1518,Z1518⟩,(R u128 Z2477 128),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z820,Z5136,Z820,Z820⟩,Z1544,(R u116 Z2581 116)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4032 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z992,(R (R Z6869 u47 47) u111 111),Z992,Z992⟩,(R Z1737 u38 38),(R (R (R Z2885 u52 52) u54 54) u64 64)⟩,⟨⟨(R u10 Z475 10),Z4476,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u85 Z1186 85),(R (R (R (R Z7164 u47 47) u54 54) u111 111) u118 118),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z1958,(R u128 Z3187 128)⟩,⟨⟨(R u10 Z688 10),(R Z4828 u8 8),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1390 91),Z7654,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R u108 Z2273 108) u124 124),Z3441⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3809,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5181,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u27 Z1570 27),(R Z2646 u123 123)⟩,⟨⟨(R Z324 u8 8),Z4128,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u116 Z1030 116),Z6938,(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z1815,(R u121 Z2931 121)⟩,⟨⟨(R u91 Z554 91),Z4576,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1216,(R (R Z7357 u47 47) u111 111),Z1216,Z1216⟩,(R (R Z2034 u8 8) u38 38),(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R Z720 u74 74),(R (R Z4865 u8 8) u124 124),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1425 91),(R (R (R (R Z7724 u47 47) u54 54) u111 111) u118 118),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2341,Z3536⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z913,Z5436,Z913,Z913⟩,(R Z1629 u64 64),(R (R u116 Z2699 116) u124 124)⟩,⟨⟨Z386,Z4204,Z386,Z386⟩,⟨Z1107,Z7010,Z1107,Z1107⟩,(R u108 Z1853 108),(R u57 Z2955 57)⟩,⟨⟨(R u108 Z611 108),(R Z4728 u124 124),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1240,(R (R Z7441 u54 54) u118 118),Z1240,Z1240⟩,(R u121 Z2106 121),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z771,Z5078,Z771,Z771⟩,⟨Z1502,(R (R (R (R Z7788 u47 47) u54 54) u111 111) u118 118),Z1502,Z1502⟩,Z2379,Z3603⟩⟩,⟨⟨⟨Z176,Z3885,Z176,Z176⟩,⟨Z936,(R (R Z6776 u54 54) u118 118),Z936,Z936⟩,Z1649,Z2824⟩,⟨⟨Z402,Z4348,Z402,Z402⟩,⟨Z1156,(R (R Z7092 u54 54) u118 118),Z1156,Z1156⟩,(R u101 Z1890 101),(R u57 Z3123 57)⟩,⟨⟨(R u10 Z672 10),(R Z4767 u8 8),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1351,(R (R Z7526 u47 47) u111 111),Z1351,Z1351⟩,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3376⟩,⟨⟨(R Z798 u8 8),Z5100,(R Z798 u8 8),(R Z798 u8 8)⟩,Z1526,(R u128 Z2481 128),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z826,Z5159,Z826,Z826⟩,Z1549,(R Z2592 u118 118)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4048 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1003,(R (R Z6881 u54 54) u118 118),Z1003,Z1003⟩,Z1761,(R u128 Z2893 128)⟩,⟨⟨(R u10 Z482 10),Z4492,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u85 Z1190 85),Z7301,(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u37 Z1970 37),(R u128 Z3197 128)⟩,⟨⟨Z699,(R Z4840 u8 8),Z699,Z699⟩,⟨(R u27 Z1396 27),(R (R Z7662 u47 47) u111 111),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u37 Z2281 37),Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z887,Z5189,Z887,Z887⟩,(R u91 Z1584 91),(R u116 Z2679 116)⟩,⟨⟨Z346,Z4144,Z346,Z346⟩,⟨(R u116 Z1035 116),(R (R Z6956 u54 54) u118 118),(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z1822,(R u121 Z2940 121)⟩,⟨⟨Z560,Z4596,Z560,Z560⟩,⟨(R Z1225 u8 8),(R (R Z7372 u47 47) u111 111),(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2056,(R u128 Z3298 128)⟩,⟨⟨Z725,(R Z4876 u8 8),Z725,Z725⟩,⟨Z1447,(R (R Z7743 u47 47) u111 111),Z1447,Z1447⟩,(R Z2351 u38 38),Z3550⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z922,Z5469,Z922,Z922⟩,Z1634,(R u101 Z2740 101)⟩,⟨⟨Z390,Z4236,Z390,Z390⟩,⟨(R u85 Z1123 85),(R (R Z7024 u54 54) u118 118),(R u85 Z1123 85),(R u85 Z1123 85)⟩,Z1857,(R u121 Z2979 121)⟩,⟨⟨Z639,(R Z4741 u8 8),Z639,Z639⟩,⟨Z1248,(R (R Z7458 u54 54) u118 118),Z1248,Z1248⟩,(R u10 Z2135 10),Z3322⟩,⟨⟨(R Z775 u111 111),(R Z5085 u124 124),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1507,(R (R Z7805 u54 54) u118 118),Z1507,Z1507⟩,Z2450,Z3616⟩⟩,⟨⟨⟨Z184,(R Z3984 u8 8),Z184,Z184⟩,⟨(R u27 Z947 27),Z6819,(R u27 Z947 27),(R u27 Z947 27)⟩,Z1653,Z2841⟩,⟨⟨Z406,Z4388,Z406,Z406⟩,⟨Z1168,Z7122,Z1168,Z1168⟩,(R u101 Z1895 101),(R u121 Z3138 121)⟩,⟨⟨(R u10 Z676 10),(R Z4789 u8 8),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R (R Z1357 u74 74) u89 89),Z7540,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u108 Z2250 108),Z3384⟩,⟨⟨Z804,Z5106,Z804,Z804⟩,Z1530,(R u57 Z2503 57),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z811,Z5114,Z811,Z811⟩,Z1536,Z2541⟩,⟨⟨Z189,(R Z4004 u8 8),Z189,Z189⟩,⟨(R u91 Z973 91),(R (R Z6836 u54 54) u118 118),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 (R u65 Z1703 65) 101),Z2856⟩,⟨⟨(R u65 Z450 65),Z4436,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1177 85),Z7139,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u101 (R Z1904 u69 69) 101),Z3155⟩,⟨⟨Z681,(R Z4804 u8 8),Z681,Z681⟩,⟨(R u27 Z1374 27),(R (R (R (R Z7558 u47 47) u54 54) u111 111) u118 118),(R u27 Z1374 27),(R u27 Z1374 27)⟩,(R u108 Z2260 108),Z3412⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z833 1),Z5173,(R u1 Z833 1),(R u1 Z833 1)⟩,(R u27 Z1554 27),(R u116 Z2621 116)⟩,⟨⟨(R Z295 u69 69),Z4084,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u116 Z1019 116),Z6917,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1787,(R u116 Z2904 116)⟩,⟨⟨(R u27 Z522 27),Z4520,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1202,Z7333,Z1202,Z1202⟩,(R u101 Z1988 101),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z707,(R Z4849 u8 8),Z707,Z707⟩,⟨(R u27 Z1401 27),(R (R Z7680 u47 47) u111 111),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u101 Z2311 101),Z3489⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3839,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z901,(R Z5282 u124 124),Z901,Z901⟩,(R u91 Z1592 91),(R u116 Z2689 116)⟩,⟨⟨(R Z352 u69 69),Z4168,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z6989 u54 54) u118 118),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u108 Z1846 108),(R u57 Z2948 57)⟩,⟨⟨(R Z590 u44 44),Z4644,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1232,(R (R Z7390 u47 47) u111 111),Z1232,Z1232⟩,Z2062,(R u128 Z3306 128)⟩,⟨⟨Z751,(R (R Z4901 u8 8) u124 124),Z751,Z751⟩,⟨(R u85 Z1481 85),(R (R (R (R Z7760 u47 47) u54 54) u111 111) u118 118),(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2367,Z3577⟩⟩,⟨⟨⟨Z161,Z3876,Z161,Z161⟩,⟨Z928,(R (R Z6728 u54 54) u118 118),Z928,Z928⟩,(R u128 Z1642 128),Z2807⟩,⟨⟨Z395,Z4308,Z395,Z395⟩,⟨Z1132,(R (R Z7065 u54 54) u118 118),Z1132,Z1132⟩,(R u108 Z1862 108),(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z656,(R Z4758 u8 8),Z656,Z656⟩,⟨Z1253,(R (R (R (R Z7480 u47 47) u54 54) u111 111) u118 118),Z1253,Z1253⟩,(R u108 Z2154 108),Z3351⟩,⟨⟨Z781,Z5090,Z781,Z781⟩,⟨Z1513,(R (R (R (R Z7834 u47 47) u54 54) u111 111) u118 118),Z1513,Z1513⟩,(R u108 Z2474 108),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z817,Z5132,Z817,Z817⟩,Z1540,(R u116 Z2570 116)⟩,⟨⟨Z193,(R Z4020 u8 8),Z193,Z193⟩,⟨(R u91 Z982 91),(R (R Z6845 u54 54) u118 118),(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z1733 u38 38),Z2869⟩,⟨⟨(R u10 Z466 10),Z4464,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1182,(R (R Z7149 u54 54) u118 118),Z1182,Z1182⟩,(R u101 Z1936 101),(R Z3181 u64 64)⟩,⟨⟨Z685,(R (R Z4810 u8 8) u124 124),Z685,Z685⟩,⟨(R u91 Z1381 91),Z7646,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R u108 Z2270 108) u124 124),Z3420⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3791,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5177,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u27 Z1564 27),(R u116 Z2630 116)⟩,⟨⟨Z300,(R Z4112 u124 124),Z300,Z300⟩,⟨Z1027,(R (R Z6927 u47 47) u111 111),Z1027,Z1027⟩,Z1812,(R u57 Z2924 57)⟩,⟨⟨(R u91 Z546 91),Z4564,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1210,Z7347,Z1210,Z1210⟩,Z2011,(R u128 Z3239 128)⟩,⟨⟨Z717,(R Z4862 u8 8),Z717,Z717⟩,⟨(R u91 Z1421 91),(R (R Z7702 u54 54) u118 118),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2330,Z3509⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3858,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z908,Z5354,Z908,Z908⟩,Z1606,(R u116 Z2696 116)⟩,⟨⟨Z383,Z4188,Z383,Z383⟩,⟨(R u85 (R Z1094 u69 69) 85),Z7003,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u116 Z1850 116),(R u57 Z2952 57)⟩,⟨⟨Z608,Z4692,Z608,Z608⟩,⟨Z1237,(R (R Z7429 u47 47) u111 111),Z1237,Z1237⟩,(R u121 Z2093 121),(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z758,Z5072,Z758,Z758⟩,⟨(R Z1496 u89 89),(R (R Z7773 u54 54) u118 118),(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2376,Z3596⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3882,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z933,(R (R Z6743 u47 47) u111 111),Z933,Z933⟩,Z1646,Z2815⟩,⟨⟨Z399,Z4332,Z399,Z399⟩,⟨(R Z1147 u118 118),Z7074,(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u37 Z1881 37),(R u57 Z3106 57)⟩,⟨⟨(R Z669 u69 69),(R Z4764 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u10 Z1327 10),(R (R Z7507 u47 47) u111 111),(R u10 Z1327 10),(R u10 Z1327 10)⟩,(R Z2168 u74 74),Z3372⟩,⟨⟨Z790,Z5096,Z790,Z790⟩,Z1519,(R u128 (R u108 Z2478 108) 128),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z822,Z5137,Z822,Z822⟩,Z1545,(R u116 Z2582 116)⟩,⟨⟨Z247,(R Z4036 u8 8),Z247,Z247⟩,⟨Z995,(R (R Z6871 u54 54) u118 118),Z995,Z995⟩,Z1758,(R u128 (R u116 Z2890 116) 128)⟩,⟨⟨(R u10 Z478 10),Z4480,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u85 Z1187 85),(R (R Z7165 u47 47) u111 111),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u37 Z1959 37),(R u128 Z3188 128)⟩,⟨⟨(R u10 Z689 10),(R Z4829 u8 8),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7655 u47 47) u111 111),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R (R u108 Z2274 108) u124 124),Z3443⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3823,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z883,Z5182,Z883,Z883⟩,(R u27 Z1571 27),(R u116 Z2674 116)⟩,⟨⟨Z331,Z4132,Z331,Z331⟩,⟨(R u116 Z1031 116),Z6940,(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z1817,(R u121 Z2932 121)⟩,⟨⟨(R u91 Z555 91),(R Z4580 u124 124),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1219,(R (R Z7359 u54 54) u118 118),Z1219,Z1219⟩,(R (R Z2035 u8 8) u38 38),(R u128 Z3292 128)⟩,⟨⟨(R Z722 u74 74),(R Z4867 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1426 91),(R (R Z7730 u54 54) u118 118),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2342,Z3539⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3862,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z914,Z5439,Z914,Z914⟩,(R Z1630 u64 64),Z2700⟩,⟨⟨Z387,Z4208,Z387,Z387⟩,⟨Z1109,(R (R Z7011 u47 47) u111 111),Z1109,Z1109⟩,(R u116 Z1854 116),Z2972⟩,⟨⟨(R Z612 u74 74),Z4732,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1241,Z7447,Z1241,Z1241⟩,Z2112,Z3317⟩,⟨⟨(R Z772 u111 111),Z5079,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1503,(R (R Z7789 u47 47) u111 111),Z1503,Z1503⟩,Z2380,Z3613⟩⟩,⟨⟨⟨Z178,Z3886,Z178,Z178⟩,⟨(R u27 Z938 27),(R (R Z6790 u54 54) u118 118),(R u27 Z938 27),(R u27 Z938 27)⟩,(R u128 Z1650 128),Z2829⟩,⟨⟨Z403,(R Z4360 u124 124),Z403,Z403⟩,⟨Z1157,(R (R Z7113 u47 47) u111 111),Z1157,Z1157⟩,(R u101 Z1891 101),(R u121 Z3132 121)⟩,⟨⟨Z673,(R Z4768 u8 8),Z673,Z673⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z7528 u54 54) u118 118),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u108 Z2198 108),Z3378⟩,⟨⟨(R Z799 u8 8),Z5101,(R Z799 u8 8),(R Z799 u8 8)⟩,Z1527,(R u57 Z2490 57),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z827,(R Z5162 u124 124),Z827,Z827⟩,Z1550,Z2594⟩,⟨⟨(R Z272 u38 38),Z4052,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1011 u52 52),Z6895,(R Z1011 u52 52),(R Z1011 u52 52)⟩,Z1762,(R u128 Z2894 128)⟩,⟨⟨(R u10 Z484 10),(R Z4504 u124 124),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1193,(R (R Z7302 u47 47) u111 111),Z1193,Z1193⟩,(R u37 Z1971 37),(R u128 Z3200 128)⟩,⟨⟨Z700,(R Z4842 u8 8),Z700,Z700⟩,⟨(R u27 Z1397 27),(R (R Z7664 u54 54) u118 118),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u37 Z2284 37),Z3470⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z890,(R Z5190 u124 124),Z890,Z890⟩,(R u91 Z1585 91),(R u116 Z2680 116)⟩,⟨⟨(R Z347 u69 69),Z4148,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1036,Z6976,Z1036,Z1036⟩,Z1825,(R u121 Z2942 121)⟩,⟨⟨Z565,Z4600,Z565,Z565⟩,⟨(R Z1227 u8 8),(R (R Z7374 u54 54) u118 118),(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2058,(R u128 Z3299 128)⟩,⟨⟨Z726,(R Z4884 u8 8),Z726,Z726⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z7745 u54 54) u118 118),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R Z2354 u38 38),Z3564⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z923,Z5532,Z923,Z923⟩,Z1635,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z391,Z4248,Z391,Z391⟩,⟨(R u85 Z1124 85),(R (R (R (R Z7028 u47 47) u54 54) u111 111) u118 118),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u116 (R u108 Z1858 108) 116),(R u121 Z2980 121)⟩,⟨⟨Z640,(R Z4753 u8 8),Z640,Z640⟩,⟨Z1249,(R (R Z7463 u47 47) u111 111),Z1249,Z1249⟩,(R u10 Z2137 10),Z3327⟩,⟨⟨(R Z776 u111 111),Z5086,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1509,Z7806,Z1509,Z1509⟩,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3619⟩⟩,⟨⟨⟨Z185,(R Z3988 u8 8),Z185,Z185⟩,⟨(R u27 Z951 27),Z6823,(R u27 Z951 27),(R u27 Z951 27)⟩,(R u37 (R u1 Z1666 1) 37),Z2850⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4416,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R Z1169 u21 21),(R (R Z7125 u54 54) u118 118),(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R u101 Z1896 101),(R u121 Z3142 121)⟩,⟨⟨(R u10 Z677 10),(R Z4800 u8 8),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z7541 u47 47) u111 111),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R u108 Z2251 108),Z3385⟩,⟨⟨Z805,Z5109,Z805,Z805⟩,Z1531,(R u57 Z2506 57),Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25792 ok25792)
