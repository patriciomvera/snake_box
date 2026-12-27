import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s17988 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1044916484389896200) (lf 57349) (lf 57349)) (node (lf 4362543145) (lf 8781650071668893925418) (lf 4362543145) (lf 4362543145)) (lf 7315693613) (lf 3449251)) (node (node (lf 10671562903) (lf 765693303332175886) (lf 10671562903) (lf 10671562903)) (node (lf 17114325151) (lf 999917870841036888) (lf 17114325151) (lf 17114325151)) (lf 16443547861) (lf 878307491996762156)) (node (node (lf 8338730055520019054755) (lf 81370035027988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 122610110881991) (lf 141304358985919) (lf 1035953271707844708)) (node (node (lf 1941677) (lf 999892582073188384) (lf 1941677) (lf 1941677)) (lf 130307497681061) (lf 3195179) (lf 1144016568389795898))) (node (node (node (lf 4630585349) (lf 6174277640) (lf 4630585349) (lf 4630585349)) (node (lf 1531963) (lf 1062968266563715120) (lf 1531963) (lf 1531963)) (lf 131407344877742) (lf 878296495538143256)) (node (node (lf 972878684850667668) (lf 118753161936910) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 47833655336967) (lf 9445777922907221852254) (lf 47833655336967) (lf 47833655336967)) (lf 113643491687329514818043960) (lf 1116999921649516590)) (node (node (lf 8412526040113556504708) (lf 999880487445692436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14564384981) (lf 70926621089857) (lf 6198808653873847435288)) (node (node (lf 62126769446959) (lf 1062968266563715104) (lf 62126769446959) (lf 62126769446959)) (lf 131407143297191) (lf 3359035) (lf 16576643080))) (node (node (node (lf 9740205152082650513412) (lf 6174408712) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12953493661) (lf 999917870841004100) (lf 12953493661) (lf 12953493661)) (lf 1007733) (lf 878307490923020316)) (node (node (lf 51129505521691) (lf 7969687075554907602964) (lf 51129505521691) (lf 51129505521691)) (lf 1794243) (lf 8389615675) (lf 1116999922454822970)) (node (node (lf 89464347826474012186542088) (lf 7969732114849716273178) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 68725718556701) (lf 3547567) (lf 1134990677303492632)) (node (node (lf 11363446580124630417428) (lf 1044925280483311652) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 57731273269289) (lf 3473749) (lf 16576643104))) (node (node (node (lf 46731190542357) (lf 118753430536200) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523358271) (lf 1071986461069115460) (lf 8523358271) (lf 8523358271)) (lf 8121131109) (lf 878296496611885096)) (node (node (lf 122058542669978) (lf 738671708923527188) (lf 122058542669978) (lf 122058542669978)) (lf 51132995510293) (lf 14020102025499227553884) (lf 13087146056)) (node (node (lf 1053944579064430763) (lf 972862188082102298) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 2105561) (lf 3490073) (lf 864783494948585512)) (node (node (lf 1515671) (lf 9445795905419894161444) (lf 1515671) (lf 1515671)) (lf 136355080093924) (lf 3359079) (lf 135805658841156)))) (node (node (node (node (lf 1106053) (lf 972862187813158920) (lf 1106053) (lf 1106053)) (node (lf 8120639529) (lf 108856349327408) (lf 8120639529) (lf 8120639529)) (lf 138554371817644) (lf 3187075)) (node (node (lf 10671546503) (lf 84666958954510) (lf 10671546503) (lf 10671546503)) (node (lf 11806492703664705568800) (lf 1153040260453335128) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 1040503) (lf 1116999921515298860)) (node (node (lf 55528894308389) (lf 1071938082557165588) (lf 55528894308389) (lf 55528894308389)) (lf 9076798002144061472918) (lf 9445881521099733975230) (lf 1144039662764933220)) (node (node (lf 61026184060943) (lf 6174408736) (lf 61026184060943) (lf 61026184060943)) (lf 134706081079461) (lf 3178801) (lf 125351842578504))) (node (node (node (lf 1220741) (lf 999889283538255880) (lf 1220741) (lf 1220741)) (node (lf 16845856923) (lf 130849266434096) (lf 16845856923) (lf 16845856923)) (lf 62129856946225) (lf 107212584845336)) (node (node (lf 32437673631771) (lf 129749620391950) (lf 32437673631771) (lf 32437673631771)) (node (lf 117661100425350) (lf 8781713156148537688168) (lf 117661100425350) (lf 117661100425350)) (lf 136905641238745) (lf 878307492533633076)) (node (node (lf 6912548903) (lf 1153002877057990676) (lf 6912548903) (lf 6912548903)) (lf 16711885013) (lf 17249067257) (lf 702645112269930520)) (node (node (lf 62126769446953) (lf 129749620588576) (lf 62126769446953) (lf 62126769446953)) (lf 9076870068535266164902) (lf 3375425) (lf 16576643086))) (node (node (node (lf 1417373) (lf 6174572552) (lf 1417373) (lf 1417373)) (node (lf 16980123805) (lf 1153040260453302340) (lf 16980123805) (lf 16980123805)) (lf 1007699) (lf 1116999920441557020)) (node (node (lf 10537361557) (lf 9445426601454356086804) (lf 10537361557) (lf 10537361557)) (lf 761925) (lf 16980599003) (lf 954870336271843392)) (node (node (lf 101166412513444) (lf 8781415875692177211418) (lf 101166412513444) (lf 101166412513444)) (lf 192420910907422) (lf 3162383) (lf 8412471988117571960860)) (node (node (lf 11363716796102272647188) (lf 972867685640241188) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 66527500738633) (lf 3490135) (lf 98417699749930))) (node (node (node (lf 86321931657363) (lf 122052099670024) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243487) (lf 8191327255104513048646) (lf 4228243487) (lf 4228243487)) (lf 8389566549) (lf 878307491728326696)) (node (node (lf 35736342749209) (lf 765693306687799316) (lf 35736342749209) (lf 35736342749209)) (lf 134154915848402) (lf 17249050875) (lf 963886881576763476)) (node (node (lf 26941055131685) (lf 1044919782925369370) (lf 26941055131685) (lf 26941055131685)) (lf 15504007331) (lf 3277083) (lf 1144006672785145896)) (node (node (lf 1466519) (lf 93464662933546) (lf 1466519) (lf 1466519)) (lf 16040960235) (lf 3162479) (lf 1153057309863182440)))) (node (node (node (node (lf 1335431) (lf 1062934181702746120) (lf 1335431) (lf 1335431)) (node (lf 12416622745) (lf 127550328700976) (lf 12416622745) (lf 12416622745)) (lf 69826572574823) (lf 3539325)) (node (node (lf 48930482233365) (lf 140746078552078) (lf 48930482233365) (lf 48930482233365)) (node (lf 1630403) (lf 1062971565098647644) (lf 1630403) (lf 1630403)) (lf 2089207) (lf 878304193596047406)) (node (node (lf 99517413531813) (lf 8781541973183208931348) (lf 99517413531813) (lf 99517413531813)) (lf 66526426882133) (lf 70927023841393) (lf 1144040762276560998)) (node (node (lf 130853629149350) (lf 6174572576) (lf 130853629149350) (lf 130853629149350)) (lf 1099008066820260004) (lf 3391797) (lf 136347495825480))) (node (node (node (lf 4764803079) (lf 972870983906312200) (lf 4764803079) (lf 4764803079)) (node (lf 12953542813) (lf 972886377069330500) (lf 12953542813) (lf 12953542813)) (lf 70926084186217) (lf 107212585173016)) (node (node (lf 102815008792731) (lf 122052099670030) (lf 102815008792731) (lf 102815008792731)) (lf 40136939708425) (lf 136904835801273) (lf 107214464221236)) (node (node (lf 15503515811) (lf 9445732846229017837588) (lf 15503515811) (lf 15503515811)) (lf 1117012018962530456) (lf 141304224751809) (lf 7822194189957278826520)) (node (node (lf 11216124835161333678120) (lf 765702101170208804) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 66527500755045) (lf 3522881) (lf 972875935735545876))) (node (node (node (lf 148437156880390) (lf 130849266237448) (lf 148437156880390) (lf 148437156880390)) (node (lf 16979959965) (lf 130849266434116) (lf 16979959965) (lf 16979959965)) (lf 2007219) (lf 878304192522305566)) (node (node (lf 1302559) (lf 972858889278324756) (lf 1302559) (lf 1302559)) (lf 14430150867) (lf 17114816699) (lf 107215269527616)) (node (node (lf 127555698237604) (lf 891797393312874522) (lf 127555698237604) (lf 127555698237604)) (lf 17114587351) (lf 3293455) (lf 6641584558137745408030)) (node (node (lf 516153) (lf 1044925280483508260) (lf 516153) (lf 516153)) (lf 66528037642281) (lf 3211615) (lf 108863664209988))) (node (node (node (lf 6641530511650192507012) (lf 140746079043592) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953575599) (lf 999907975236386886) (lf 12953575599) (lf 12953575599)) (lf 7852433461) (lf 1026927928699289640)) (node (node (lf 1297071879269629980) (lf 81368424251412) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 134154714497172) (lf 16980549869) (lf 1135023667417153620)) (node (node (lf 11611234469) (lf 8707863086577828479002) (lf 11611234469) (lf 11611234469)) (lf 59930430971941) (lf 3211553) (lf 7084333445201925619756)) (node (node (lf 1368215) (lf 1071950177185071146) (lf 1368215) (lf 1368215)) (lf 16846282987) (lf 3441009) (lf 693635708220506120)))) (node (node (node (node (lf 1597603) (lf 3221487624) (lf 1597603) (lf 1597603)) (node (lf 16711688377) (lf 108857825738800) (lf 16711688377) (lf 16711688377)) (lf 1648379043718676526) (lf 3473791)) (node (node (lf 84628054252196339615170568) (lf 93464662720526) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 55531042054213) (lf 1153049056546455644) (lf 55531042054213) (lf 55531042054213)) (lf 70926621024345) (lf 963877534318641198)) (node (node (lf 6641602578041397330052) (lf 8560262109091584475156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 66526426865737) (lf 70927023743041) (lf 1135043458626453624)) (node (node (lf 35737416622125) (lf 130849266237472) (lf 35737416622125) (lf 35737416622125)) (lf 108203214782563847118798886) (lf 3522869) (lf 98416222961672))) (node (node (node (lf 108862792450183) (lf 1071950177184858120) (lf 108862792450183) (lf 108862792450183)) (node (lf 12550774941) (lf 1062958370958917700) (lf 12550774941) (lf 12550774941)) (lf 13577380161132323242088) (lf 878288799225069596)) (node (node (lf 981886983818403986) (lf 140746079043598) (lf 981886983818403986) (lf 981886983818403986)) (lf 48933166948361) (lf 9187586568371679461560) (lf 878307492936286266)) (node (node (lf 57727649128485) (lf 9445804903823055896596) (lf 57727649128485) (lf 57727649128485)) (lf 14698569883) (lf 3195139) (lf 954846689523990552)) (node (node (lf 1532083) (lf 891802890871013412) (lf 1532083) (lf 1532083)) (lf 62129454243913) (lf 3293511) (lf 16576446496))) (node (node (node (lf 1220629) (lf 999907975236206600) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1071978764487606340) (lf 1564735) (lf 1564735)) (lf 1728691) (lf 1026927928028200990)) (node (node (lf 52228882915343) (lf 1153002877057499156) (lf 52228882915343) (lf 52228882915343)) (lf 1744981) (lf 70926889492573) (lf 116561319460936)) (node (node (lf 1342097980676988962) (lf 1044919782925172762) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1144036915530088606) (lf 3227925) (lf 783713204097630238)) (node (node (lf 93696104730989123072213014) (lf 8707863092075386617892) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 136904835916005) (lf 3514795) (lf 122057803939908))) (node (node (node (lf 1237015) (lf 1153043558988234760) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 8707863110767084290118) (lf 12819325087) (lf 12819325087)) (lf 16712114357) (lf 1135014319756378152)) (node (node (lf 11476967587) (lf 1044916484390125588) (lf 11476967587) (lf 11476967587)) (lf 103367511432038939215151126) (lf 115457138711704186634747966) (lf 117660831318102)) (node (node (lf 15906218155) (lf 90164517175328) (lf 15906218155) (lf 15906218155)) (lf 107598678076773038304280612) (lf 3375401) (lf 95665028399150)) (node (node (lf 4362543157) (lf 1062942977796309034) (lf 4362543157) (lf 4362543157)) (lf 68727060930661) (lf 3252619) (lf 891794094777597960))))) (node (node (node (node (node (lf 155653) (lf 1071938082556772360) (lf 155653) (lf 155653)) (node (lf 4362543129) (lf 9445732858323645743146) (lf 4362543129) (lf 4362543129)) (lf 139104127590573) (lf 3473785)) (node (node (lf 10268893319) (lf 81368424022030) (lf 10268893319) (lf 10268893319)) (node (lf 1581121) (lf 1044953867785830488) (lf 1581121) (lf 1581121)) (lf 16443547829) (lf 107213927022636)) (node (node (lf 1351717) (lf 999880487445495828) (lf 1351717) (lf 1351717)) (lf 9076798002144061571270) (lf 141304358887647) (lf 125357412712548)) (node (node (lf 1433647) (lf 1153014971685486624) (lf 1433647) (lf 1433647)) (lf 134706081112293) (lf 3244331) (lf 1144019866924679232))) (node (node (node (lf 2483200005) (lf 129749620097032) (lf 2483200005) (lf 2483200005)) (node (lf 11585104751532957909034) (lf 122052099670064) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 139654017663150) (lf 878300893584719896)) (node (node (lf 118759605084310) (lf 6174572558) (lf 118759605084310) (lf 118759605084310)) (node (lf 1468220762355195910) (lf 8781713150650979549278) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 113643749955258445145505848) (lf 1135014320159031342)) (node (node (lf 8412526040113757855876) (lf 1044916484390486036) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 136903762043093) (lf 141304359002361) (lf 6420169582758764707864)) (node (node (lf 35737416605737) (lf 1071975465952673824) (lf 35737416605737) (lf 35737416605737)) (lf 9076870068535266394310) (lf 3391803) (lf 12013043726))) (node (node (node (lf 9740205152083657170950) (lf 129749620228104) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16980123829) (lf 1044953867785797700) (lf 16980123829) (lf 16980123829)) (lf 958563) (lf 107212853280796)) (node (node (lf 51129237069845) (lf 693635712649740308) (lf 51129237069845) (lf 51129237069845)) (lf 1925315) (lf 8523833403) (lf 1135014320964337722)) (node (node (lf 89464347826477860678582280) (lf 8191093043734633545754) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1567320846287667228) (lf 3383707) (lf 6198817663272125448220)) (node (node (lf 11363716797751741530148) (lf 1062939679261229092) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 66528037642341) (lf 3490133) (lf 98417297096740))) (node (node (node (lf 46732801155093) (lf 1044953867785797640) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341807) (lf 1153051255569743940) (lf 4228341807) (lf 4228341807)) (lf 8121131093) (lf 878297596123529256)) (node (node (lf 122058542669974) (lf 8781388850795878055956) (lf 122058542669974) (lf 122058542669974)) (lf 102762974726248130400632900) (lf 14020088513050675347548) (lf 136352529055816)) (node (node (lf 1053944578930204834) (lf 8707836064980064206874) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 17181688024) (lf 3162395) (lf 1026913080728682536)) (node (node (lf 2023609) (lf 93463052156970) (lf 2023609) (lf 2023609)) (lf 128108541542568) (lf 3408231) (lf 1153057307581481030)))) (node (node (node (node (lf 1204357) (lf 84668569567240) (lf 1204357) (lf 1204357)) (node (lf 8120639513) (lf 118753161936944) (lf 8120639513) (lf 8120639513)) (lf 1135037413930598572) (lf 3219847)) (node (node (lf 14429708439) (lf 84668569567246) (lf 14429708439) (lf 14429708439)) (node (lf 11806492703664705503264) (lf 8707863120662688940120) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 974951) (lf 1135014320024813612)) (node (node (lf 55528894341157) (lf 1153002877057794068) (lf 55528894341157) (lf 55528894341157)) (lf 9076798001593970114710) (lf 9408965512754617893054) (lf 126456924340326)) (node (node (lf 61026049810447) (lf 122052099309600) (lf 61026049810447) (lf 61026049810447)) (lf 1099008067021611234) (lf 3244337) (lf 1117018059967332424))) (node (node (node (lf 1351813) (lf 1062939679260966920) (lf 1351813) (lf 1351813)) (node (lf 9224227823600260169882) (lf 140746079043632) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 70926084202601) (lf 954870333587488792)) (node (node (lf 1270031589472165906) (lf 130849266237454) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 126457193447558) (lf 9445804952201567518828) (lf 126457193447558) (lf 126457193447558)) (lf 136905641107641) (lf 107214463893556)) (node (node (lf 6912598055) (lf 8560289130689348747284) (lf 6912598055) (lf 6912598055)) (lf 14564368537) (lf 141304358969537) (lf 6198817661073102192664)) (node (node (lf 11215908654132681343016) (lf 130849266434080) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 9076870067985174806694) (lf 3408193) (lf 140754065293326))) (node (node (node (lf 11544002692) (lf 122052099473416) (lf 11544002692) (lf 11544002692)) (node (lf 12148121757) (lf 122052099670084) (lf 12148121757) (lf 12148121757)) (lf 2056437) (lf 1135014318951071772)) (node (node (lf 10537361557) (lf 81367081943060) (lf 10537361557) (lf 10537361557)) (lf 892997) (lf 16980598971) (lf 963877535526600768)) (node (node (lf 1044936279962468516) (lf 84666959134746) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 192422991355934) (lf 3211535) (lf 1144000075715379228)) (node (node (lf 12148056213) (lf 8191327236412815376420) (lf 12148056213) (lf 12148056213)) (lf 66527500738601) (lf 3195229) (lf 12013043760))) (node (node (node (lf 86321931657349) (lf 127550328897544) (lf 86321931657349) (lf 86321931657349)) (node (lf 8523341871) (lf 8560262136579375169606) (lf 8523341871) (lf 8523341871)) (lf 8389566517) (lf 107213658587176)) (node (node (lf 35736342732825) (lf 8560054943508725055508) (lf 35736342732825) (lf 35736342732825)) (lf 118761551708308) (lf 16980599021) (lf 1035944475614822484)) (node (node (lf 59926672416811) (lf 1071941381092245530) (lf 59926672416811) (lf 59926672416811)) (lf 8634112179769926238370) (lf 3293467) (lf 1026913081534218280)) (node (node (lf 1564839) (lf 999892582073401386) (lf 1564839) (lf 1564839)) (lf 15906726115) (lf 3285391) (lf 1153057310265835630)))) (node (node (node (node (lf 1597575) (lf 1071941381091704840) (lf 1597575) (lf 1597575)) (node (lf 16711622837) (lf 129749620391984) (lf 16711622837) (lf 16711622837)) (lf 62129856897071) (lf 3359103)) (node (node (lf 48929945329673) (lf 90164517175310) (lf 48929945329673) (lf 48929945329673)) (node (lf 1728707) (lf 1071978764487606364) (lf 1728707) (lf 1728707)) (lf 2023655) (lf 878307492130979886)) (node (node (lf 125905692598437) (lf 9445624759837960749076) (lf 125905692598437) (lf 125905692598437)) (lf 48934106603545) (lf 70927023841345) (lf 136352529055856)) (node (node (lf 130854635823274) (lf 122052099473440) (lf 130854635823274) (lf 130854635823274)) (lf 1099008067021611172) (lf 3424565) (lf 139646433361992))) (node (node (node (lf 4764852231) (lf 93464662720520) (lf 4764852231) (lf 4764852231)) (node (lf 12550840493) (lf 108857825738820) (lf 12550840493) (lf 12550840493)) (lf 62129722695729) (lf 1116999920173121560)) (node (node (lf 120409073885339) (lf 127550328897550) (lf 120409073885339) (lf 120409073885339)) (lf 48933166964745) (lf 9445854497302812360920) (lf 1116999922052169780)) (node (node (lf 15503581351) (lf 9445777882225291624468) (lf 15503581351) (lf 15503581351)) (lf 14967070931) (lf 17249050817) (lf 7822203197156533583896)) (node (node (lf 434227) (lf 7969759141945038684196) (lf 434227) (lf 434227)) (lf 57731273498697) (lf 3162439) (lf 98416223551508))) (node (node (node (lf 148437157003279) (lf 140746078846984) (lf 148437157003279) (lf 148437157003279)) (node (lf 1135012671697354924) (lf 140746079043652) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 2056419) (lf 878307491057238046)) (node (node (lf 18144022454287) (lf 81370034733076) (lf 18144022454287) (lf 18144022454287)) (lf 14698586323) (lf 9372081034554964132026) (lf 1116999922857476160)) (node (node (lf 1400875) (lf 972862187813503002) (lf 1400875) (lf 1400875)) (lf 14967038111) (lf 3326223) (lf 8412471989217083588638)) (node (node (lf 466983) (lf 1062939679261425700) (lf 466983) (lf 466983)) (lf 62129453998121) (lf 3277151) (lf 135802974158916))) (node (node (node (lf 7822122132367603810436) (lf 1044957166320730120) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953575583) (lf 1062958370959097926) (lf 12953575583) (lf 12953575583)) (lf 16980582645) (lf 1035935127954047016)) (node (node (lf 1297071879269629976) (lf 891794094777827348) (lf 1297071879269629976) (lf 1297071879269629976)) (lf 134154915848340) (lf 1153060609606975724) (lf 1144030866671910996)) (node (node (lf 130303739125925) (lf 8781650062872800903194) (lf 130303739125925) (lf 130303739125925)) (lf 57731139018789) (lf 3244321) (lf 783720900679024684)) (node (node (lf 2023591) (lf 1153014971685699626) (lf 2023591) (lf 2023591)) (lf 16040943787) (lf 3457393) (lf 81366008102920)))) (node (node (node (node (lf 873787397950718084) (lf 4563664904) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416524441) (lf 1044943972181000240) (lf 12416524441) (lf 12416524441)) (lf 1648386740367253550) (lf 3506559)) (node (node (lf 119307280507029) (lf 4563795982) (lf 119307280507029) (lf 119307280507029)) (node (lf 6778691653) (lf 1071986461069115484) (lf 6778691653) (lf 6778691653)) (lf 113643749955258445950943320) (lf 1026927929101942830)) (node (node (lf 8412526040113757855906) (lf 8707836061681529323540) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 48933972287513) (lf 70926889590897) (lf 1144050657881211000)) (node (node (lf 62125695688749) (lf 140746078847008) (lf 62125695688749) (lf 62125695688749)) (lf 108203214782563847118569510) (lf 3359031) (lf 12013043720))) (node (node (node (lf 40134926082057) (lf 1153014971685486600) (lf 40134926082057) (lf 40134926082057)) (node (lf 16980074669) (lf 1071965570347876420) (lf 16980074669) (lf 16980074669)) (lf 111225898279995991999184944) (lf 878294296783290396)) (node (node (lf 981886983952621714) (lf 693635709696950292) (lf 981886983952621714) (lf 981886983952621714)) (lf 57729259970569) (lf 9445854497302006923448) (lf 107214866546746)) (node (node (lf 57727112224777) (lf 84666959003674) (lf 57727112224777) (lf 57727112224777)) (lf 16846119067) (lf 3227907) (lf 83570400493592)) (node (node (lf 1466531) (lf 972867685371641892) (lf 1466531) (lf 1466531)) (lf 62129454243881) (lf 3457353) (lf 108863664209952))) (node (node (node (lf 15944596496403) (lf 1044943972181000200) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362592315) (lf 1153043558988234820) (lf 4362592315) (lf 4362592315)) (lf 9224480056518695862450) (lf 107212987826206)) (node (node (lf 104464276209814) (lf 738671705970737172) (lf 104464276209814) (lf 104464276209814)) (lf 51133264076869) (lf 114852675792889672658419804) (lf 117660831105096)) (node (node (lf 1342104577880981547) (lf 1062934181703090202) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 1827033) (lf 3326229) (lf 1144001175227007006)) (node (node (lf 1515699) (lf 8781650068370359042084) (lf 1515699) (lf 1515699)) (lf 128108608659625) (lf 3375461) (lf 127555362160708))) (node (node (node (lf 5838675991) (lf 1153049056546455560) (lf 5838675991) (lf 5838675991)) (node (lf 17114325179) (lf 9445732873716808532038) (lf 17114325179) (lf 17114325179)) (lf 16980549861) (lf 1144021519011135528)) (node (node (lf 15235063971) (lf 1071938082557001748) (lf 15235063971) (lf 15235063971)) (lf 103367511405016791359471638) (lf 115457138711704186634616894) (lf 1117010368419266646)) (node (node (lf 1417381) (lf 90166127788064) (lf 1417381) (lf 1417381)) (lf 107598382910851810972958756) (lf 3408169) (lf 1144009971320029230)) (node (node (lf 3825639465) (lf 1071950177185267754) (lf 3825639465) (lf 3825639465)) (lf 62129722662957) (lf 3375481) (lf 972858889278226440))))) (node (node (node (node (node (lf 155655) (lf 1153002877057400840) (lf 155655) (lf 155655)) (node (lf 8120705081) (lf 8781713122063677227050) (lf 8120705081) (lf 8120705081)) (lf 138554371817700) (lf 3506553)) (node (node (lf 14429659287) (lf 81370034634766) (lf 14429659287) (lf 14429659287)) (node (lf 70922862469153) (lf 1062968266563747928) (lf 70922862469153) (lf 70922862469153)) (lf 16443416757) (lf 1026927928967725100)) (node (node (lf 29140078370853) (lf 1044916484390289428) (lf 29140078370853) (lf 29140078370853)) (lf 9076798002144061571222) (lf 9445881521099734106334) (lf 1117018065000661092)) (node (node (lf 26941189349391) (lf 4563796000) (lf 26941189349391) (lf 26941189349391)) (lf 130307766132901) (lf 3309867) (lf 1144030862041055304))) (node (node (node (lf 4630683653) (lf 972867685371379720) (lf 4630683653) (lf 4630683653)) (node (lf 11585104751532957909018) (lf 127550328897584) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 139654017630382) (lf 878304192119652376)) (node (node (lf 118759605084308) (lf 122052099473422) (lf 118759605084308) (lf 118759605084308)) (node (lf 1468229558448218118) (lf 9445795937305731367006) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 141303956283625) (lf 1144021519413788718)) (node (node (lf 1368103) (lf 1062930883168403476) (lf 1368103) (lf 1368103)) (lf 16711885015) (lf 17249067261) (lf 7084252369413516525592)) (node (node (lf 62125695672361) (lf 122052099670048) (lf 62125695672361) (lf 62125695672361)) (lf 9076870068535266394278) (lf 3440955) (lf 16576446478))) (node (node (node (lf 9740205152083657170948) (lf 108856349327368) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12953428125) (lf 1062968266563715140) (lf 12953428125) (lf 12953428125)) (lf 974947) (lf 954870333855924252)) (node (node (lf 51129505521685) (lf 8559982885914686996500) (lf 51129505521685) (lf 51129505521685)) (lf 1925339) (lf 17114833147) (lf 1144021520219095098)) (node (node (lf 128104447402149) (lf 8781388854094412939290) (lf 128104447402149) (lf 128104447402149)) (lf 1826911) (lf 3178761) (lf 6420178592157042720796)) (node (node (lf 11363716797751741530132) (lf 1153011673150816292) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 62129454227529) (lf 3359063) (lf 135800692441124))) (node (node (node (lf 46732801187861) (lf 1062968266563715080) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341791) (lf 1153052355081388100) (lf 4228341791) (lf 4228341791)) (lf 8121131061) (lf 878300894658461736)) (node (node (lf 18144022470681) (lf 9445471637450629873684) (lf 18144022470681) (lf 18144022470681)) (lf 102762974726248130400632852) (lf 14020102025498824900700) (lf 138551552344136)) (node (node (lf 1053944579064422562) (lf 8781623041275036631066) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6913040483) (lf 3195163) (lf 92366493515816)) (node (node (lf 1564851) (lf 972870983906361386) (lf 1564851) (lf 1564851)) (lf 136355080093864) (lf 3457383) (lf 118759269040216)))) (node (node (node (node (lf 1335429) (lf 999883785980035080) (lf 1335429) (lf 1335429)) (node (lf 12953526453) (lf 6174572592) (lf 12953526453) (lf 12953526453)) (lf 138554371768492) (lf 3391869)) (node (node (lf 1253401) (lf 4563664910) (lf 1253401) (lf 1253401)) (node (lf 11806492703664302850080) (lf 8707908156658962727000) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 974935) (lf 1144021519279570988)) (node (node (lf 88253503491431971867082756) (lf 7969885233938512265236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1777753) (lf 2105473) (lf 1117019164512288870)) (node (node (lf 104465350082726) (lf 108856349327392) (lf 104465350082726) (lf 104465350082726)) (lf 1062977070778040484) (lf 3309873) (lf 1144039658134208584))) (node (node (node (lf 1105927) (lf 1153011673150554120) (lf 1105927) (lf 1105927)) (node (lf 12953542837) (lf 1062971565098647600) (lf 12953542837) (lf 12953542837)) (lf 62129856913457) (lf 963877532842246168)) (node (node (lf 1270046982634954770) (lf 140746078846990) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 48933166964805) (lf 141303956185305) (lf 954870335466537012)) (node (node (lf 11745435815) (lf 8707863083279293595668) (lf 11745435815) (lf 11745435815)) (lf 136903762026649) (lf 17249067201) (lf 7822131139562495524888)) (node (node (lf 11216124826914795126824) (lf 140746079043616) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1908841) (lf 3440961) (lf 98416223059988))) (node (node (node (lf 1215997190170861574) (lf 127550328700936) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16980025517) (lf 127550328897604) (lf 16980025517) (lf 16980025517)) (lf 2007267) (lf 1144021518205829148)) (node (node (lf 1286299) (lf 81368424120340) (lf 1286299) (lf 1286299)) (lf 893021) (lf 17114816747) (lf 1026927930309902400)) (node (node (lf 127554691580068) (lf 972862187813339162) (lf 127554691580068) (lf 127554691580068)) (lf 1576329145188270110) (lf 3244303) (lf 6346436652957855711262)) (node (node (lf 16443154597) (lf 8707836070477622345764) (lf 16443154597) (lf 16443154597)) (lf 57731139051561) (lf 3342685) (lf 16576446512))) (node (node (node (lf 99516071190661) (lf 129749620588552) (lf 99516071190661) (lf 99516071190661)) (node (lf 8523341855) (lf 8707836089169320017990) (lf 8523341855) (lf 8523341855)) (lf 7852564565) (lf 954870334661230632)) (node (node (lf 10625612834976808796184) (lf 8781415872393642328084) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1098997070630109332) (lf 17249050869) (lf 116561319690324)) (node (node (lf 59926403964965) (lf 1153006175592874010) (lf 59926403964965) (lf 59926403964965)) (lf 1876069) (lf 3440925) (lf 9150611973642008690728)) (node (node (lf 1564823) (lf 1044928579018194986) (lf 1564823) (lf 1564823)) (lf 16846266603) (lf 3309935) (lf 4563517448)))) (node (node (node (node (lf 1335443) (lf 1153006175592333320) (lf 1335443) (lf 1335443)) (node (lf 12953526441) (lf 130849266237488) (lf 12953526441) (lf 12953526441)) (lf 69826572574767) (lf 3383707)) (node (node (lf 48930482233353) (lf 90166127788046) (lf 48930482233353) (lf 48930482233353)) (node (lf 1859779) (lf 1153043558988234844) (lf 1859779) (lf 1859779)) (lf 2023639) (lf 107214061240366)) (node (node (lf 125906229469349) (lf 972858889547218964) (lf 125906229469349) (lf 125906229469349)) (lf 66526426882121) (lf 70927023808625) (lf 138551552344176)) (node (node (lf 130854635823270) (lf 127550328700960) (lf 130854635823270) (lf 130854635823270)) (lf 1892455) (lf 3473717) (lf 1144052852273938504))) (node (node (node (lf 13355901063) (lf 999892582073188360) (lf 13355901063) (lf 13355901063)) (node (lf 12550840477) (lf 999907975236206660) (lf 12550840477) (lf 12550840477)) (lf 70926084186161) (lf 1135014318682636312)) (node (node (lf 837756402579759250) (lf 129749620588558) (lf 837756402579759250) (lf 837756402579759250)) (lf 57729259986953) (lf 9445854497302812360888) (lf 1135014320561684532)) (node (node (lf 1384489) (lf 8781713109969049321492) (lf 1384489) (lf 1384489)) (lf 16846151899) (lf 17249018049) (lf 783709905562746904)) (node (node (lf 483379) (lf 90164517273636) (lf 483379) (lf 483379)) (lf 57731273498665) (lf 3227975) (lf 1044933529773604884))) (node (node (node (lf 1812111379) (lf 972886377069330440) (lf 1812111379) (lf 1812111379)) (node (lf 1135012671697354908) (lf 1044957166320730180) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 2056403) (lf 107212987498526)) (node (node (lf 52229017165851) (lf 1044916484389994516) (lf 52229017165851) (lf 52229017165851)) (lf 14698602707) (lf 2072701) (lf 1135014321366990912)) (node (node (lf 32438747504683) (lf 84668569911322) (lf 32438747504683) (lf 32438747504683)) (lf 17114587295) (lf 3178773) (lf 756691606333358110)) (node (node (lf 516135) (lf 1071946878650384420) (lf 516135) (lf 516135)) (lf 66527500509225) (lf 3318163) (lf 118759269007428))) (node (node (node (lf 7822230218758660702340) (lf 1062971565098647560) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 17114341567) (lf 1153030364848685126) (lf 17114341567) (lf 17114341567)) (lf 16712114405) (lf 107213658914856)) (node (node (lf 1297071879269613592) (lf 972858889278455828) (lf 1297071879269613592) (lf 1297071879269613592)) (lf 1761367) (lf 2089087) (lf 1026938375871692886)) (node (node (lf 1417387) (lf 9445732849527552720922) (lf 1417387) (lf 1417387)) (lf 59930162274341) (lf 3277089) (lf 1144008871808401452)) (node (node (lf 9076653869361316282518) (lf 9445624771932588654634) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 9224444023324234498218) (lf 3482023) (lf 81367081844744)))) (node (node (node (node (lf 1409359877) (lf 108856349032456) (lf 1409359877) (lf 1409359877)) (node (lf 16711622825) (lf 118753430536240) (lf 16711622825) (lf 16711622825)) (lf 140203773452463) (lf 878287699444989976)) (node (node (lf 101165338640532) (lf 6174408718) (lf 101165338640532) (lf 101165338640532)) (node (lf 1630279) (lf 1153051255569743964) (lf 1630279) (lf 1630279)) (lf 113643749955258445950943288) (lf 1035935128356700206)) (node (node (lf 8412490009117514285188) (lf 8781623037976501747732) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 66526426865689) (lf 70926889590849) (lf 1144052856904466556)) (node (node (lf 35737416622121) (lf 108857825738784) (lf 35737416622121) (lf 35737416622121)) (lf 131407277777095) (lf 3473719) (lf 16576446472))) (node (node (node (lf 9740061028098481635332) (lf 4563795976) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16980074653) (lf 1153030364848504900) (lf 16980074653) (lf 16980074653)) (lf 13577380161132323209264) (lf 878297595318222876)) (node (node (lf 1286173) (lf 693635711039127572) (lf 1286173) (lf 1286173)) (lf 57730333745161) (lf 2056315) (lf 954870335869190202)) (node (node (lf 57727649128457) (lf 84668569616410) (lf 57727649128457) (lf 57727649128457)) (lf 1126021967331868826) (lf 3318163) (lf 1143997876692123672)) (node (node (lf 1466515) (lf 90166128050212) (lf 1466515) (lf 1466515)) (lf 66527500755017) (lf 3391829) (lf 118759269007392))) (node (node (node (lf 29138736029715) (lf 1071965570347876360) (lf 29138736029715) (lf 29138736029715)) (node (lf 4362592303) (lf 1062977062656868420) (lf 4362592303) (lf 4362592303)) (lf 2007157) (lf 1116999920575774750)) (node (node (lf 122056462254230) (lf 738671707312914452) (lf 122056462254230) (lf 122056462254230)) (lf 51133264076821) (lf 14020102025499227619436) (lf 125357412614216)) (node (node (lf 102816082665643) (lf 1071941381092048922) (lf 102816082665643) (lf 102816082665643)) (lf 17248805081) (lf 3375385) (lf 783718698971414568)) (node (node (lf 1564857) (lf 9445732855025110859812) (lf 1564857) (lf 1564857)) (lf 136904835915945) (lf 3391845) (lf 135805256138820))) (node (node (node (lf 5838725143) (lf 1071986461069115400) (lf 5838725143) (lf 5838725143)) (node (lf 12819226783) (lf 8707908146763358076998) (lf 12819226783) (lf 12819226783)) (lf 16980549845) (lf 878297596391964716)) (node (node (lf 11476983971) (lf 891794094777991188) (lf 11476983971) (lf 11476983971)) (lf 103367511432038939215052822) (lf 141304358985967) (lf 1135024766928781398)) (node (node (lf 15906218149) (lf 93463052107808) (lf 15906218149) (lf 15906218149)) (lf 107598678076773038304034852) (lf 3457321) (lf 1144009971320356910)) (node (node (lf 3825639449) (lf 8560289142783976652842) (lf 3825639449) (lf 3825639449)) (lf 68727060930605) (lf 3408249) (lf 81370034634760))))) (node (node (node (node (node (lf 1161947396767268868) (lf 84665616777224) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 3825541145) (lf 9445795908718429044778) (lf 3825541145) (lf 3825541145)) (lf 130307833233580) (lf 3539321)) (node (node (lf 14429642899) (lf 1153002877057400846) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705568816) (lf 1071975465952706648) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 991351) (lf 107213927350316)) (node (node (lf 55528357437477) (lf 1062930883168206868) (lf 55528357437477) (lf 55528357437477)) (lf 9076770979996205891734) (lf 9445881521099734106302) (lf 1135032463510175844)) (node (node (lf 61026184060971) (lf 118753161773088) (lf 61026184060971) (lf 61026184060971)) (lf 134705812644005) (lf 3326251) (lf 1144031961552699464))) (node (node (node (lf 4630814725) (lf 90166127788040) (lf 4630814725) (lf 4630814725)) (node (lf 12550758555) (lf 129749620588592) (lf 12550758555) (lf 12550758555)) (lf 1144045712696983726) (lf 878307490654584856)) (node (node (lf 1269787) (lf 127550328700942) (lf 1269787) (lf 1269787)) (node (lf 126458200121538) (lf 9445804944504986124382) (lf 126458200121538) (lf 126458200121538)) (lf 141303956283609) (lf 878304193998700596)) (node (node (lf 3154452519) (lf 1071938082557362196) (lf 3154452519) (lf 3154452519)) (lf 136903762043033) (lf 141304359002305) (lf 7822122132363240767512)) (node (node (lf 62126769446957) (lf 127550328897568) (lf 62126769446957) (lf 62126769446957)) (lf 9076843046387410583718) (lf 3350935) (lf 12013240334))) (node (node (node (lf 1286277) (lf 118753161936904) (lf 1286277) (lf 1286277)) (node (lf 16980123821) (lf 1071975465952673860) (lf 16980123821) (lf 16980123821)) (lf 1007715) (lf 107212853608476)) (node (node (lf 1279072873654468628) (lf 8781343814799604269076) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 15705260226) (lf 16980599019) (lf 107215269199936)) (node (node (lf 128105521160357) (lf 765696603612069914) (lf 128105521160357) (lf 128105521160357)) (lf 69825364418591) (lf 3227913) (lf 711654510547943452)) (node (node (lf 93091568007182266614972436) (lf 9445624768634053771300) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 62129454227497) (lf 3473751) (lf 1153019921904435236))) (node (node (node (lf 83418980732527781374738436) (lf 1071975465952673800) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8523341883) (lf 972886377337913414) (lf 8523341883) (lf 8523341883)) (lf 8389566565) (lf 878304193193394216)) (node (node (lf 35736342749213) (lf 7969759133148945661972) (lf 35736342749213) (lf 35736342749213)) (lf 102762974708232082422267924) (lf 141304224768237) (lf 139651063988296)) (node (node (lf 1417261) (lf 999883785980575770) (lf 1417261) (lf 1417261)) (lf 15504023779) (lf 3244315) (lf 1116985074618269736)) (node (node (lf 1466535) (lf 93464662769706) (lf 1466535) (lf 1466535)) (lf 136355080077480) (lf 3309929) (lf 122057803939932)))) (node (node (node (node (lf 1597573) (lf 1044919782924828680) (lf 1597573) (lf 1597573)) (node (lf 12416622761) (lf 122052099473456) (lf 12416622761) (lf 12416622761)) (lf 1957999) (lf 3416479)) (node (node (lf 18143619751945) (lf 6174277646) (lf 18143619751945) (lf 18143619751945)) (node (lf 140750441922744) (lf 1044957166320730204) (lf 140750441922744) (lf 140750441922744)) (lf 2040055) (lf 878300895061114926)) (node (node (lf 88255274378863047984037892) (lf 891794096254402580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 48934106603593) (lf 70927023841401) (lf 1135033563021803622)) (node (node (lf 1071961176664260774) (lf 118753161936928) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1099005867797004452) (lf 3375413) (lf 1144040757645852744))) (node (node (node (lf 1006706695) (lf 93461709930504) (lf 1006706695) (lf 1006706695)) (node (lf 12953542829) (lf 1071984262045827120) (lf 12953542829) (lf 12953542829)) (lf 70926084202545) (lf 1026927927625547800)) (node (node (lf 1270046982769172498) (lf 108857825738766) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 57729259987013) (lf 141303956185273) (lf 1026927929504596020)) (node (node (lf 15503532199) (lf 8781650059574266019860) (lf 15503532199) (lf 15503532199)) (lf 16711884953) (lf 17249050873) (lf 6420241640352802766872)) (node (node (lf 11216124835161333678124) (lf 1062977062656868384) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 62129454243941) (lf 3473729) (lf 98416223354900))) (node (node (node (lf 148436083138566) (lf 129749620391944) (lf 148436083138566) (lf 148436083138566)) (node (lf 16980025501) (lf 129749620588612) (lf 16980025501) (lf 16980025501)) (lf 2007251) (lf 878296495940796446)) (node (node (lf 1286293) (lf 891794094777696276) (lf 1286293) (lf 1286293)) (lf 5839167571) (lf 17114816731) (lf 1035935129564659776)) (node (node (lf 127555698237606) (lf 84668569747482) (lf 127555698237606) (lf 127555698237606)) (lf 17114587355) (lf 3260687) (lf 6420223629252828135454)) (node (node (lf 9002839869819446395028) (lf 999889283538714660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 66528037642313) (lf 3162463) (lf 12013240368))) (node (node (node (lf 117110136316053) (lf 130849266434056) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953575611) (lf 8781623065464292442182) (lf 12953575611) (lf 12953575611)) (lf 7852564533) (lf 963877533915988008)) (node (node (lf 1297054836638056472) (lf 9445498659048394145812) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 1098997070630109332) (lf 17249050861) (lf 1117009268907638868)) (node (node (lf 59926672416805) (lf 8560289133987883630618) (lf 59926672416805) (lf 59926672416805)) (lf 59930430971973) (lf 3178785) (lf 1116985074618597416)) (node (node (lf 2023615) (lf 1062942977796112426) (lf 2023615) (lf 2023615)) (lf 15906726059) (lf 3342703) (lf 6174130184)))) (node (node (node (node (lf 1597587) (lf 93461307195400) (lf 1597587) (lf 1597587)) (node (lf 12953526425) (lf 140746078847024) (lf 12953526425) (lf 12953526425)) (lf 69826438291503) (lf 3408255)) (node (node (lf 84628054252200188107210772) (lf 93463052107790) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 5704851525) (lf 1062977062656868444) (lf 5704851525) (lf 5704851525)) (lf 2039929) (lf 954870335063883822)) (node (node (lf 125906229502117) (lf 8191327227616722354196) (lf 125906229502117) (lf 125906229502117)) (lf 48934106505241) (lf 70927023808577) (lf 139651063988336)) (node (node (lf 26941189365801) (lf 129749620391968) (lf 26941189365801) (lf 26941189365801)) (lf 61029942616135) (lf 3506485) (lf 1117018059967430756))) (node (node (node (lf 13356032135) (lf 1062942977795899400) (lf 13356032135) (lf 13356032135)) (node (lf 16980074677) (lf 1044943972181000260) (lf 16980074677) (lf 16980074677)) (lf 70926084153393) (lf 1144021517937393688)) (node (node (lf 981871590655615122) (lf 130849266434062) (lf 981871590655615122) (lf 981871590655615122)) (lf 57730333745221) (lf 9445854497302812229816) (lf 1144021519816441908)) (node (node (lf 26940786647049) (lf 9445795896623801139220) (lf 26940786647049) (lf 26940786647049)) (lf 14967070875) (lf 1157564759124410560) (lf 864774698855563288)) (node (node (lf 1482931) (lf 90166127886372) (lf 1482931) (lf 1482931)) (lf 66528037642343) (lf 3260743) (lf 12013043744))) (node (node (node (lf 10403094675) (lf 108857825738760) (lf 10403094675) (lf 10403094675)) (node (lf 1135012671294636188) (lf 1062971565098647620) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 1859795) (lf 954870333990141982)) (node (node (lf 52229017165839) (lf 1071938082556870676) (lf 52229017165839) (lf 52229017165839)) (lf 14430134419) (lf 68727732019293) (lf 1144021520621748288)) (node (node (lf 10994520702001000833058) (lf 999883785980379162) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140202699612375) (lf 3195157) (lf 6420241643651337650206)) (node (node (lf 319511) (lf 1153011673151012900) (lf 319511) (lf 319511)) (lf 108807456308923179341512744) (lf 3342687) (lf 135804182265924))) (node (node (node (lf 7822230220957683957892) (lf 1071978764487606280) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819325103) (lf 8560289158177139441734) (lf 12819325103) (lf 12819325103)) (lf 16712114389) (lf 1116999921246863400)) (node (node (lf 2885984291) (lf 81370034864148) (lf 2885984291) (lf 2885984291)) (lf 52232775721031) (lf 70927023726687) (lf 1035945575126450262)) (node (node (lf 15906218155) (lf 8781713113267584204826) (lf 15906218155) (lf 15906218155)) (lf 107598678076773038304280644) (lf 3227941) (lf 864786793483468846)) (node (node (lf 1515577) (lf 8707836073776157229098) (lf 1515577) (lf 1515577)) (lf 1941613) (lf 3539313) (lf 81368424022024)))) (node (node (node (node (lf 2483101701) (lf 118753161641992) (lf 2483101701) (lf 2483101701)) (node (lf 16711622809) (lf 999917870841004080) (lf 16711622809) (lf 16711622809)) (lf 139654017663206) (lf 878294296514854936)) (node (node (lf 118757524684948) (lf 108856349327374) (lf 118757524684948) (lf 118757524684948)) (node (lf 56630687899719) (lf 1153052355081388124) (lf 56630687899719) (lf 56630687899719)) (lf 113643749955258445950812216) (lf 107214061568046)) (node (node (lf 8412526037914533249156) (lf 9445705824631253565460) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 66526426767385) (lf 70926889525313) (lf 5829873772398985314328)) (node (node (lf 62125695688745) (lf 118753430536224) (lf 62125695688745) (lf 62125695688745)) (lf 127008828350631) (lf 3506487) (lf 12013240328))) (node (node (node (lf 9740205143286557491204) (lf 118753161773064) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12953493677) (lf 118753430536260) (lf 12953493677) (lf 12953493677)) (lf 13577380161132188991536) (lf 878300893853155356)) (node (node (lf 18143888236565) (lf 7305604288900155785236) (lf 18143888236565) (lf 18143888236565)) (lf 12101532535098123517960) (lf 8523849851) (lf 107214866874426)) (node (node (lf 89464347826477860678582308) (lf 738675005847797786) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8389369941) (lf 3514795) (lf 954846691403137048)) (node (node (lf 1482805) (lf 999889283538518052) (lf 1482805) (lf 1482805)) (lf 66527500754985) (lf 3424597) (lf 12013240352))) (node (node (node (lf 29139004497941) (lf 1153030364848504840) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362592287) (lf 1153049056546455620) (lf 4362592287) (lf 4362592287)) (lf 8389599349) (lf 1135014319085289502)) (node (node (lf 999903581552459926) (lf 7969732111551181389844) (lf 999903581552459926) (lf 999903581552459926)) (lf 48933972254741) (lf 14020102025499227619420) (lf 126456924258376)) (node (node (lf 1053937981860438178) (lf 1153006175592677402) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 2105567) (lf 3408153) (lf 7084360464600666636328)) (node (node (lf 1515687) (lf 8781713118765142343716) (lf 1515687) (lf 1515687)) (lf 136904835899561) (lf 3457381) (lf 130853897093188))) (node (node (node (lf 10268893331) (lf 1153051255569743880) (lf 10268893331) (lf 10268893331)) (node (lf 17114325167) (lf 9445777909713082318918) (lf 17114325167) (lf 17114325167)) (lf 16980549813) (lf 878300894926897196)) (node (node (lf 15235113123) (lf 972858889278619668) (lf 15235113123) (lf 15235113123)) (lf 119311441748167) (lf 141304358985951) (lf 1144031966183538774)) (node (node (lf 15906218149) (lf 93464662720544) (lf 15906218149) (lf 15906218149)) (lf 130307766132963) (lf 3162411) (lf 1144013269854912564)) (node (node (lf 8120639541) (lf 8707863095373921501226) (lf 8120639541) (lf 8120639541)) (lf 68726792429613) (lf 3424633) (lf 999880487445102600))))))
set_option maxRecDepth 524288 in
private def p17988 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2afc5ba4b8b81a618025c4cb7b00a517360178b7e8613022c184455b8ab617325c3c2990d992e1602b80b895f7048c01882f715f52e0e06a80aa9703034c055856301dd13b606984ed01552d0e15c8b4296ff035c5b88b7d81de2dee2ba854e96f3151455f8b7096ef00dc0fa4b7581a6013a5b9c05500cd2dc606b804e96df0fa45674b6d811e00fa5b5c12d031d14ee13b8194821b0614028405d81ee05a4086805d0a750f8e1ce83e296d305fc015804a8acf15642b34b6788f2084c25b4b6581b2014a5b1c071090a01ca5b0c3eb08b52d7e07f838e96bb0a940c1839508412ab607b8aac96b72abc2a4803c96b30a9458d8ac096af0ce422d4b558bc6173c1bc435785aa0d5c1824b1187062c425a9c185158114e62f285388b6f0d242e985b696a316cc2a24b4f80aa030c0554b4d957e013a276c4ed0a9e013a5a5c05501552cbe24082f082b303dc0ac4b27873a0a9a57dc5450b660a8a55bc18515a2056a557c02f15a52ab60c581588c1f168c2d540ad80aa02b2306c3970549182e20c85d50b71182602b80b68c0300bc027415b830a056a2fcc005009d17d61ce82aa8bd3119457d45c5862217122cdc48b0b3501be242806e8bb3122c556439b89160e6a1ccc48b07310be624682f8893f123455b4487890e127a251c48709451276243849c8943121c25042fb891a0bea27dc48909f513e624484f8839306cc0e441c1836607020e1c1b30385071e0d981c68b7f096c55745a78c0216fa2c3c5a70b0d156e2d3855a8aa7169c2a940078c16001a2e4c5d90b91170e2ec85c28bbf17d42ef45bb8bea16ea2eec60f0c19173e30785dc8b47183c2d1453b8bf214ea2dac5f90b69167e30485e88b3b18242e741d98b3e076229cc59d03b1001e29c80068a7714ec0034b13891e2c9a585c26b165d2bce2498b12810f0b5c04341938922064a577c21d16152b961ec8af295c3124c5774adf891e2b8255ac48f15bd0bce24782f282a3124c0a842a785220a9a282c4910a0908ae0dc822a8a17124428544b5891e12d2259c48f096512de24784b6874f124c1d345ed89262ad21d5c49307550e8e24983a2874b124c1d242a985220aa21b5c29506d504060dd810086071254181430b892a0c2a182c49506090c2624a83088bd705cc57242ef87be0bba2e9c5eb0ba517562ea85ec969313dc20d4b47803a024c01f412380622d1a08dc123001a046a2b5c5850ad515963058564968f0254159803e968b133c2844b43812a00fa5a0c6610d02067433e4307892a0c1a076c57501d92cfe0b8858b81f2058a2abc0290192015c03b40458c16155a021c0450002010a2a3c5470bf2162a59dc02f167515662fc8558967b03b42b1c5630c1215ba59dc13d00812ce6015817100952cde14a845a966b0fcc1634b33811e00f22bac5eb0ae915fe2bf86090b11172e30585ca8ad300ec07a44ed8bd615a2274c4e909da116a2c6c5d50b192cc61f782c68b3704a45564087810e0c1213dc49104f6166a284c4910a112cbe25f84890a22105427c4b2d809e00fc2a4c5490c121512595c5f90a8d12ee24784ba9593123c5644b2995da0712593c21f159108960da80a904492c960da82248c2b07840ee80da8c2718543094b23891e087425a4b2181b202aa58fc1ed051d2c760f880da963716d42fc854c9633013c00280aa8b2718042c94b1780c607122d0c6150b412c5613e818c962704bc1d34b1186fe116a587c0e103892c3612884069617123c1ef84b495d7123c5754b0984360272581c273051d2bee24381ff15f52b1613f84208b8b121c2318ab709422c0c2e2459983b22b142bc45418a8216620e2c1b3038916f630785bc960f030c49d4b0586b6037257ac49115e92c0e30a85fa8afb17d42be4b018b5a17fe30085fe95ff15f42fa860295fb082424381b308ca041457dc4a1038603862c885fc81bb03740f680e095f3114c27945b18a8216c257bc275051d2bd61ad85088bcb17d42f24af3891e11d457781df09692bc62478479042612d22aec5070ab9157e2c8855e95df0d9c1d34aed8b56164630785908b37134428445438a86166c0ec45e18c2a1782575c473096917ce2fa85f28ac3120c0e7453f8a7e1582574c1b90922134422d41cf836e073a573ca1309b22832131c26302aa1304111c1b50445141e30a85c4832713142834191832207ac0c94ae587de2b8e07c815e85df123c23a82ee8727124c098836907490e36225845505d902961c6844d0725027e05281e1013d179e240838a8a7b086c0a744b98a7a179a17ec48d05f90bce10c84ba85570a4415542eb85d6113c17943a9810a028a0a8c12f075105360a681df02a10bbe10e84b880df01bc1774ae1843e12ea56fc47509652b3615a8acc95bb034c56dc033009d161629e858495b30ccc22d4ad787d2101a2c0c60b0b012b560198ad383120142568c05115772aec2c04acf866e0b1a013c027026e0ac4566c03100812b2e0c38158959311cc25b4ac7842e0a3a2d9c6090b652b1630a859a9587023c0774ac180660142035c281098a01aa55fc6090a912af62b28abb8c16152a2bbc5f90aed2ae612d81b502aa088a55bc2cf05f101ae24883550a4a1422034c06900d6006a20ec491083a2ad609983aa95670ebc1b28378956306cc08581c2955f07e41434aad86ca0e6224dc4870935) (q (ReplayFast.packedGroup 6 0x154276422980ae08a462b43938906116a0a8c15117be0e4c08e460d806230921ebc0d518da2e0a1b9c2b106e60e5c09d83d70c1931fe166899098fb082409f4c7b859a28fa63cc2cd120131de16689bc98eb0b743934c738aca2d2a638c2cd14c131be11780b8924b0b244924c4b852a0b0c6254c6d8aca17441a545618ac2094a53eca8d055a29f2635c353060931a65d280b88bf3092c03a40ab81a617e4055459f8b3e2d22633c0d30155319606c8bc890f709d42114863836e06ec08c485f90c621ec157885e90c70aec4314a7f85720ab442e4a6b98ca0ae41588a6690c70ac453f485594d6218c15b82af10a9218e5358863055a216a535c2bb05720ac45354b2d805e2cb25bacb75169102ee5ab80ba98cb2184156885698c704f456640f3850a03ca630c0930186019a417c00b105d317e096814a98bb033c5f44c5b842e027259ec0d5167a2e0a62cc48105d12dce16f8b7297c703541a543a9805205d45f14087810e01dc039821107510dae07d836a970b03245c24b5586ca2d541cc4419872e106262bc0cb017131560b6815898270a14078400b82ea089c066800d0016012a3f2c2850eed10660c384188f63032461143238646304a190c32105c20b6c3d843218f660b7c3f242d185a20c82306c0310c19314e0de81b901712d5e19d8b5698a3003c00c8118892b125404581f4989f094c0588256989b13bc25c4c4b880e0e3c23d84089893020405044c983fa1322276c0c109d92e060608b809833119c60c4b4380422d0a070c1ff01c1304628d8c1081070af4041455f803a157a623c27d01c517a60d985e898370ebc60d4c0983fe3022601c26718052efe0ff8bbe815b030c056459b876a166a2c5c3ef0b152c4e2978b12810f12540434aef88ea2bba057cabd015d1836157860c988b0204071434d89ee0d32621c271032931062148418958b2b1420f4c3f800a15c40228066987b0e1408e4c3b812203ba61cc179009530de1f78406986b0c045934c33805e2dc259bc293166d2de60178b7916852e0e05f8b8296e702fc5b94c318b661512617c3550a1130b61f7815e985704dc017801f184e0102027c0d7009d30a6014804a984f151455f810c984b0ad430640e1981203843cb4c2380ae02d2610c4c109bd307e23384c107f2137260ec46f03892ac62378ab0983704ac20985d898330ffc26e446188c20f2c104849c969b082c5a64c1784120f442514c158076050a609c2d105d1304622f83d10939303e093813e981b07e423581c2981711ac0e24c0988ca070a2fbc5b10bed301e04080da96ef11945bb44fb897e13ea602c51f05192e260608b889807130c27d4c01841e120c08a81ce97ff13bc2044bfd965600f25fdc29105262f325fcc52315912c6e099819486932b540198b1b0c19013e027834897ef154c2eb4bf581ee2b2a5e7c285179d2fce557818917e32ea40d64bef89ee106a5f4c02b17d12fb65bd860097d70b0c2134be982f6012a561c0c5158517be1cb81870bdd2f9e10d814897cb07c40a44b4b817e2d2a5f1c0cf0095106e20d80508017002c05c4be1865e2b7a20dc5510baa106a305c01107260aaa2f7c60b0549161e2c385ee97bf0d9c1d1404f8bae154c0274b518a9e174c1a54acd80620ad45668b510c192e260698b8901e12f660be83ef17b10e261c4838108b52f7606b8a6c82c3089c0b04bdb86a22c9a2c5c1730b152d761c2817f15ad16ce0198abf0b662d7402842a3856600c417b85b7054502ae06080aa9737167455f8b7101ae00b45cd4bd981f2089c0b142a580620a925ebc28501e90c86190830497ab13bc206409783fa025a24fc07d093d2dde0ff8486806b00d45bb403f80620ac401f4bd3859e0b925e8c291058d2f3e04780f4979b021418341ed83da07740514bcb81c2071a5cbc0d90c012d3618e8463090d2c8623e84f296270cbc5894a6d805e2d34020476b948a29b4158886481070ae41598a3680ff020c03f801a8ec704e43b5404d805e01321e2c3c50ec51e5e2328b968f2317fc2f8478b8926124420f4789805e0102006c2c5009600340b1476f806a0aaa3b6c1af17522b023b3cb6507932af459043c587921d9c1e983c50ed91d9e1e4876f079a1e5a1e4c3cf07aa0f243b547638ec61d9c3c483cb0f211d9e1e383d10f151d8e3b2876707861d8a5e4c4f706952f1e01982a2978b0fbc0b149c1859227022afc08f017e01540338555157e2e2a264c1c70abe0262263c4c709920b1a5e1c26b09f12f06262852509e52efe23284a0977b11a41a084de977712fc27c4bb988d2080c58b4bb7932213644cb428984c20a225dac25f0511025e03180968b730fa420444b9898a14221ebc3d7097216e25c9c57d0b2918265c98608976304fc5d8837897670b142034bb18b9e15ea5d7cb01050d2eb619b8bab819218225a6cb4d0a892d862068407098e2d82003c0f7000d043e07b810e97532afc2c44ba781ae014a5d2c33701c516161f98ace82b705ac017815b030a16142a8804c956f05ac55b4ba387d2108a5d0c545004d2bee1598afa973f001401e4b9d83e2038a2e6c0950b992e6e1a482f505512e660c48052972f07fc24e4b958a9615940554b8380aa2e0a5c9c27901712b465688aac9723177426e4b8f806e0e941534b8d88322dd62ea855096db00740178b6d0a8a) (ReplayFast.packedGroup 6 0x7d411580fd00d1025e13484790efe11d43c684770f0a11cc3ca845d089e1cf4179850d05f21e0c5dc80970b2e03a42e1875b09c61e1c189829b19890be629a82f2812f2ee42cb85910a7e16ac04b8acb0f0e138c3ad42f385e61e0c39e82f9094e1d6a17cc4790efe11dc3c284730f2a2ee42c7850704d2113c271878706260b3c03d8caf05f1025e189807b012d138e0458c6a894f11e43bf84770f0a11cc3ca8bb90b2216ac565851f0f250bce23c877f0e7a11dc3c2806304d211d43c684730f2a117417988650b2a15042ef861102360914117874b0f020d0426084e306f70fe43c9411b875a09a423a878d08f21dfc23b878508e61e5422e877507fe042c1bc837b088e0d94271878f05b60f7408d426988ee1e142398269094e12a45f0426988f21dfc3ca84690e7a018c0fe81c50b2e170c192830d08d21e1c19f8bd280f301e404082690a85097612e828699cb0f4408280e0981f0204051426984d21d6a605c197181d050609483c1028121960fe8c0a8c470194030862289cf0b344324133883e04cc211413182620e9c14a801a88870fa420f4353949e0d4c4de437d89ce10121bdc37b08860df244cc2c91131324e1b78c9299c70b3450649f1830a06244f8453983fa14e2043c5f5164e00240434ce183c207740714cdf80ca071266ec1dd03c202c406f45f98bf201ca66dc20d042a047a66cc2c30302335a587c1ff161d335e669840899ab0b0c2044cd389d613c459b4cd1826e007c5694cbd83d607740a745d98256105c2ec42e38b7a177465e82e29877015461d4ccf866e02da5f9c16f026e2fca61cc0c9187108962608224815f03640578b9687930f245cb4b95972e036402a8b948f1301443c44ccd86660b1a618c383199a10221d0c03707420aaa49ec179185901462a48050835b06b45fa493b927a24ea569c02f0f12152456942d1873a0b425f9c42917e524f6164893c808300c46188040999b13ac22d4ccb8a4612e25dac0e71769332610c84b4998f086429a80da998b0b3c03182e6865b11dc10f832d096d186e10d8be51612040c0f880e1075a053a24fc34704da127c27d85c90c3532ee10f8cba998702c406e41cf88f2084c0e74cc18bbe165206dc477065212da044c089016209e406d455d80f60b3c03182fb0aba026265fc469038a165c2a085c30c220b9465ec44909bd30e60148c38854b0ac41524b8180aa2e025f6cbed01dd0f5e27b83d68f9f1f2c16487ce99770cbc25b4cb9830a2aec5a94cb7852a0b0c6594cb5866e2e12659c409072132c6138828e995f0d141b14b078852137245ec4830721155613a85088a5709d4295828e84232afc2aa409d813a2c1c466409d8182031445e406d847e090404e806d00950276108809c995b0b2c5064cab942e0a3a132c2e105be2582112c265044932a6321801a978710545e1461987f2186421d449f868e127a643c273016b02d406d4c6986da32a464340b598d202d2654c3cb078619d2643c6770e260f1c3824c7d98fa117c57f849a98c30b2c5134b5588262d5261fc12d190d2f9610d8be51611066612e81989877007416e8c6096b312b41f24ab981ae2dfc61f8c3a809f00bc0274ab580662d62259c4b3156a11cc202460f81ae2e620ccc1991572183c14345cb86ce0e3a07ac0f50ae2172c1a144cd899a1412653c12d03293296232879717232e442fe4c95803e00f222bc375136e3254413437586ea289409b886a86eb04e409d884086a70dd41b88a4c86130d4c18444538896114a226c457089a0ba2651c08119430d5406f44e189c2127264fc3dd15e53276208843c88a7114c1c84c9b881e17b2041c8551486020c4264c29882a10f627c843d0c3317cc30c43cd879a2ab608485b690bb0a7c42e4791819e1e4250bc1eb03ba05222f7c42d0bdd13962728a16945705b45564791830230a2272c2c9145513863c8843c88ab0f2c0848c808883114c22a830b03e20eaa146c4e108821392145c1b7041e07d20e8c28d03a20a2a587c465161e1e5a64cc28716021e5a64bc137192b04f42db4c9386ea16da565c20315952fd60b48bf48c13015c304445988e21162191c477064530461048c10988f02046234c91899a0b1a647c05501861d9a4e8c08f13a12d66211841f03060e545ac4c8d803e04dc0204c8b82fe101a2bfc42d0afd31ce20f8ac51689297e15885b285db115c22682ec886331cc2a540ed81da153a168c2a70ede0b4212bc25714ba298c21b8a1284af095c5088431142d095e21a843314bd057612b815d04a92be623d8af9072132260c8827702c5321e13e819498af282c50e82e111e92fc65f88050978f061462b810c969f03145bf49d181ae2cb24e0c0d9169e2af456d4229867608a20d7c189035d16de4e089d089df060427785b886d303345f4413182620da41d342f785ee16dc5e34c85865e2d9a641c21908ea14d425b4c818a3a0382565c0e91769046e08d840d139911660fe8063038d06ee22c845105d1011e0f381db1596011c1c2814e808f06ec0db817f16d2011c0904c6d873a0f92565c1bb036e00ac0bf81188aff2b2c0c381ad8afe06b262bcba903552f160dd81b9178931562018390837b03340de4abb95763152629c3ef037606e45d2c17902c506f60f281e9037206f405a8ba518a530960fc8b290b7d2f7e0c0804a89db))) (q (q (ReplayFast.packedGroup 6 0x19a2134c32506a20c0a0aac269075a011c161829505220efc1da843708561f2c50a8155096612d40ef821909560e9c59b841f0d9e131428f870e82ab011c1da84370f960eb41df815519a6109a0e0c70d07861c020aac3ad008e0ed421b842b142a0704134829505220a3c0ef8215074e055438641c185860a5414881c0876b0eb4134829505221c2c57983a703be07ac25a8c6907960a3c3684269876a0f0424c8047075a0efc1da83c104d20e5416185a5086e0edc3e5875b0da61c142108215025a0d240a5c113029516961da83c10e260ef437043bf85861692134c269077e1c4a1e0c3ad096a145c10c86d1077619a21dac3ad008e0b0c3bf848f15e212cc2f184b50a2e12ac30883b507820eec28f8671080619e21e0c67507821b821dac3af076a19d23bfc3cb09330ec41d7871287970a0c02384990795145e10e84b487970eb41498713084e1c1421b846908061f2c3e683ca89330a0c1d680470526125c29084990a2e109c3818717080612442628c4b0712079457a87d48ef712443bac4c5166d1da603188dc812f025c349475b852228541cb8a088e9711d41c7473d8032003c5788aef02310efe1df86748c731a7c350851b0d45184614a829318a20e3c5b044b585862bac25a84750809178e0ed84510969169e37183d10cd516963ee85a50f161f822d2c2910fa6124c1cb842b0e15168e14f8a368b2b11a438b87130a2e1b4228ec4c508d1109e21387150e261474368458f8c96191c28d86488a831314289c4690e2e145c389446988d21464290871a89c7138c28c851f0e39138e38b85130e29129e01d863088d31b5c28a86d2888b00ec31a4427884e1b5428d86d2884f148428f87188797312c262838886930b0c66b42f3842a32c214dc2c1001e005c5c280cb046601da134c3b7077619da0aac3d10ce5026e09783aa808f0b0c0078427008e05540c08bdf04921022023c4270302109c04d82c30032003c148804b09ca1e44066804704d20f2c204823d02c611140b48687034206a433e8661025a285c0c6426989ca1a0c0d386e0808f109c272809b0522011c14d885f052233643f182690fd20d243d54155884e0b0c007818117be055411e840882ab109c00784e517be03340c086810f22026c16180190522058c35c844502d20554349819105e6336402387c6888b260c4fa883b11de0ac4222444f96562d0a223c2e10abd1116164896d16da22e2213c09b084e0b2454e44278596026a1e5c9c7056220b21bccb870d910be6381867107a21c1204dc8ad052228f442982f9056629244cd809b1216023c1488a3d0062294c5a7835b14b5026e160800f002e0de4064860917562e14025835b01c6026c1bdc23300e10de64cd895f01a6033c52980c1160a18e217cc85313360a4451e803105f2242c272837912be2b742a68b2b191a31744e2437989ca0a4451e80310582003c0648bab170a012c06882210c0215345958c8d138a05fc59c8a63156e27ca17cc8531336016400e808f165a035c52d8a5306b6292404f82eb05ba18aa179c2c3092607bc0f98491031a109a169c00f002e012c32380e501d6196c368822f044a321a14dc2c3070a322a134c2c30f161faa131c13d15a5090636d8bfb0c5108ae231849a844b078458f421f82662b8420f41d1866a0e220e4ca15038f27c445541c3827a2f720e0c1eb074e2b1208dc10707fe119c1e584610c0617f42ef85dd06f2111c60c40b19602097204bc6a30a3a1a82044c2d305d101a659481d080c3018429a80890e7a08641238245045e08fc3ca874b0f021dfc02f88650b1e16841128b030eb50186034853519920eb4044873d04321dd40308aef07ba1e4c3c6878f19621dec60d80970bc61e542c882430efe07f4558409788ce0fec0958c1b16aa178c08585a30efe098c04b406181121cf43b48207043214d43ba8069096e0c3466483ad19621dec058879501421dfc120822d0e961e0413185a5198e0c942d387850f0e11a41a0806117a5028623581050142070a058c2070492090c3a5877f00be04140e080a19726302a04bc22d0f0102260348535197501e60e18cc1156501a63c980890ed2117423c877f08ea1e341348097043e01a43c1811b15be0eb4239879507f204240fd81b319621dec0cf8127027e2ec42bc857b088a01e42c880a100b2071a044c4770f0a11e43bf80890e96019404b80690f06087c22e80b10392040c65584790efe117423b878501121d2c03280b10392040c252814c811311e43bf809704d211d43c6845d04561dd408580b101120722058c58f0bc2046c058422b80d209143c1411b80d214d43c140b180d21e0c04b821f04d211d43c68adf07ba1e4c3c78c1b051e09c43bd4069812e09a423a878d08f21dfc0fc806901123072034c0b10eb609a404b806915be11cc3ca84790efe07e423a878d0b2a16442a085df0b56184408d87930a3e307c5da878104721d2a0fac51f03520a1a058c269012e087c607406980d2025c134808980b2027a034c4a50a1a11e43bf81f9012e11740e285910b5601a43ad825f050e1e4c0d081a90ef61da4096853c80d31174239879508f21dfc0fc81c50a82184428684750f1a01a41bd828c80d3025c040850d043e09a423a878d08ee1e1423987950896114424786e706821d2c6248793183e1e0413c80b10112) (ReplayFast.packedGroup 6 0x18d403a806308b20c6c2cb88ff0b860c9466286fc80f31b9423781f90206011c149829117c20cbc1ee8bcd0e2a1c3c37e8079053e10d4504413f84de025c3458365027e1c1c38a81a707f6284a09fc1030d16011c14a8019001e0a4c148873d15de2b9423a83ad0cf2046438784e30402068c0948b6709162ba409f86c30af206d412d8cbb064a150c31a807b0df90d961698097052a0e9c1b283bf88ea0e421d3c0cf039d0d9613787070d16025c35a810b0802270a137c2d3012e011c239824f04a20e6413785190e06146412786b10a32093c1288019001e11cc1cc812106ca100434343659386042c343426f85a6025c12782510032003c2398399024213cc262868d0d6e0d9438483fb04dd0e6614a838b07220f7c628436588e6025c27984c50e2d0d2623982f9898a13ca169c1650c82011c1a482f90c7e0b4c324847902ca190404b80471782193428c864685f30b4c3248097001e0a4c00b81bf06ca187403882f90c9611cc178864500c60dde63c890685f3059432082f9008d0d96169864902ca19040238b130693192c17cc51f0c8d0b4e0b286410a56011a13fc7130e2e143c38a427b84e221ea137c10b138508c61fc868482cb025c02382c1001e005c1188245047e08bc12380b902ca0a3c10c82170b1e01c4137827b086a265c4ad80bf120d09ee007801700e218c4358805f05a62332137c985129602fc478416585860064138827502ca108c0e4869f0d4a14443514231812e011c161829500320a44118828f03d609c413a815f084607241d5869f0d4a1a742088a15086a2982118c283012e011c16180190432085413783cb01ca08c431c815f0c22065c1668a1284df003c124804a8463003c00c81dd03be0b0c025823102c60632072c68b0d12146c34340a98152039449d423786aa09ea0f1c00f002e01c4195807683a719e43728707079a1ad20c9c70307fe1c520aacc6905f10416148809d02ea2fa44de8a0d13d2228c5198cb9149d025e0aa810503a6025c3ed87dd069205f464b884c82970b0c00c8ba4820b126404b8135032609bc0f1814b0486074c04b82370d0e1ac408287c30f8a334a11bc1a5033e32c433e4193848e052e11b817d012e064c0a5823702fa074c04b82c30522101436381d7137204dc422423783a6052c11b809684df00640078c3c846f1a040d286d083af1b5402382930522109c3688ae50a221b3c36b829f04d21b2a0e9c7cd0f9633620a5c14b058610140aa81d314220e0c0a58097008e075c41e81f30a3e129c37041f3888a1b920ebc04702960a0c65d842683a7052c04b8047050a074c28b838512f204dc40d41d3808e052c141842702960b0c14a8409080a05f43a5414b82aa0efc04b814b036e0a0c09a82c30032093411b8cd302c6124c0f781f309221f3422181a3031e2d020a5c097026a052c0c9c19319a61f343ce81370f89064e3e5879b026e1f0a0a5c019001e0e1408f40978296025c1d3819303a60ca413f848f04de075c33683dd0db21bac14f83250dd109fe24781b719a5075e25881d7096604b40be814884df0a443e88cd283af123c00780170cca2c4c30f807500c61ebc66941d3874e064c24784ab1591064e04b814b052a0a440e98193083a0f820c9c19304de144c02341d3832609bc0238513074e100c0a58383012e0b0c14a80190526124413f84c515d22c440b181e70319064e1d3826f0296011c16182930cd2064c2598681096a12442628407070a2c443e187cb178a05a43e4419384de19a41d3814b008e0a44368819308d21b5c10e83dd0d8e2b2422186cf08220c9451d829f0d95064e13783a70cd2093435484030d9a11bc04b815507ee0a54148841d04fe1b3c0c984b906ca103c1bb85db0b9e17842fe839903a6075c3ba86d3043a0d6c5644775868a0a4c5df830d06a21b2c2e286c9082f11f417443a7874e052c023826f0efd0e9e13783a7008d025e1378047012e19a420b804704de025c3348781091e198c23986750a32068433d87cb0ee91e0633486750a4219da20bc6790a3e19d204bc417012d12d623486d0812f09bc0a58047096a1a4c3c0875b012d1e0602387810d4a12441618cd303ca064c34f84210a420f7435047818a321a7a25ac26f008e0b0c25a87810b2a123c66984230f961f240c387de8f03124466987cb0f9206143d144b5829612d40e4477f884e1d6e16183df080907260e4875b13e2062c4f1475b912e061c44d4611941a27a40c288a28b4b1a2429086868a57148432345178586101225ac2c308420f6c202426f84de12660c08cd484df09bc10a8499051d12ce16183df080d12660f781e519a509be24c867b09660b0c00c8675051e09c41378ba30cc6059420a81c889331264007849119a6091c3e58bc50f92218c3e181690cc112ce24c81e383c612ae0ed8cd28933011c33c86750a36144433b867b07830864295414b808e052c1e084990506086410a83cb838e0f2c33c4499808e109c28b83a78cea19a428f8678838f19d410a86d082970f041d381551422011c16184b508121014213828f03d6052c0e3442b975206c220bc2c3003205dc0af41c78ce60b0c00c827104ea09bc331867b17d6059420b81c6874f0a541488af3074e077c1e08679008e19d425a83cb8a3619da1e0c155077f1f6c3ee8cd2876b0a5414886cf15e6)) (q (ReplayFast.packedGroup 6 0x181c2d88236847b1b0461286b283bf07c40ef80a28287050c57f8c10846f080412d81f4842f0eb4030850d052a0a442f683d9081e1b7430c84f8840f096c14341fd84c232720fdc2950e9507ce1358c2883af11d41cc403f804200fa0e7c3ed06f907362388cde838f0a4c666416d83fa2c5a093c2b50bdd039604880e480c31354030405d8aee0172072c02516e5036e05f8b3c81430a541488c9e80c30184083807901b601dc023829505260a440b68275038e1b8c3898225051e085410b83cb0c660f4c01d80a10d4210741f2870d10aa216c14f835b039902860308107008e01e40b68275051e083435982170c66036c10a83cb03ee1c4c0cf81270142050c072857b048a16440e78648838f011c28d86e1008e146c083807900c205b413a80db051e085c10681c70c621ac41ea831f15fa2efc07285fd048a16442c781cf80be21920b6c71b0a361c5a030c16f020e01e403b829102da07cc03081cb0de61adc6418aef15ca0c34192832f0cf61c4437f863703f608f20b6c3c1020f041c06d81cf0d521b1c06d80790dae05b4365816f0d9201dc14c830f0d9a2bbc23a81d70cd232ec0fd86270076157206cc0d91275073e083807901b61b5c03b804705222bc45b383ad061a1b440b7816d190a1b2436586270d8e0a64167807b0d9a2bbc57281d70cd21b3c17d82070252171c2f2857d073610bc60a41cd86161bea037c29300dd01e6023807909ea09fc28a85110e3101e627a8077008e01e40b7823703e6073435a824f1906073c383424f80ee0a441868325065e1bf43728635053207f43838aef15ca19e411e870e83e706dc0f941cd808e14440b7823700ee0a4435881cd061a0c9419786f90dc218c407581fd15de2b9433a870b047b00ec14f855c839b011c0b7851100f201dc64181cc846f1bc428886ec845b0c3c14f8a6e842705bc36c41f3891e0b0c1608479166e08b4269407981b601e402340db808e036c27a84e283b31bc414c870681b7011c141842701b61c7414a829305220764577847515ca19e4574870f0e2a08040d481290d86122c1dd816d197606d412d86fd0c6a01ec2a1857903e6050a0ecc0db00ee1c1c0b786f1039f0a6437240db81b605bc0e780470a3e073403b41cf808e147c14a829305222bbc23a8ae51976138c37686750c621c2c0b68ae90402122c09486f90d7e0b3c03d8313036a096c0ec85c905f60a7c37041cd81d61b820e5c6e70e120a64379416f852611dc19482e882d71a6c14c869682cb196414c865682170a046514105850230ba075c70305321bb206dc0470506109a04bc6230d5a017c3154077808e01dc08284e300ee059402386d700f31b5428886d080ef036c0b78079017a003c00b809700ee0cb4038409782ca025c07586a90daa05bc03c80bd052a0a4c12a8ae908ee1b241a0810a812f05bc04b834881d705bc03c8097008e03ac196816b0a3e072c52783410dd905ae03c80bd001e036c00b816f01d60cb403b86b50de2019409f816a81d703ac03c80bd01b6003c00b8071012e011c28f81cb120e1ac402f86308397011c26c809713220a1457340eb80f202f406d800f002e01c431a86b501d6017c46640db82de084c03c80bd001e005c64280db00e62fa40e7416f82ca011c082842680df0cac037413f8582005c05c8237016d04160828079017a003c09f4105820a01e405e800f002e01dc23e829303c60ba2082c079017a025c160800f002e012c11d80b9020905ae04e8900827f0934025410b80ca2402083c427008d01e61698165012e011c00c800f00f2041c36a824f04a2042c08c812108f62bbc279851d0da1042e1618165020e1b5404b823d003209440b18681049e1aa457c86cd021605aa083c165012e011c0e58107014a1b341a984d914ba1b441d783c70769041e0238097039609bc0b78165027e0d9436682570cd2042408381cc84af0f7436886cf0d8e144414f86d702da1b2a0e6c68104961aa20e5c04709aa05942138047012e05bc26a816505261b4428886d702da1b2c12b824b039a072c34082f107fa1b2419f8a4e84af0594368809704ae1b1c00c800f03ae0a7c08f83dd0d9d01e604b804700f22b9c1428bb684df270c26c89bc84d30a7c385416f852228e426c8a3282db0a4c1488268827f011c26a813e80f30b4c0b28097008e0064007807904de093c128816d024211ec2a084f282db0b0c04b8251003208f40b180470b4a05ac0b689ef02d2284a0b6c16f02d905ae4e189b102d626d2137c07904dd05b64f1816d136909be023813f82ca109a03cc2d304de04fc1258079001e005c14886b5064608741938b23096e0f7438786e51976036c19286350bf21bc437e8063053e23f2193c09706ca1c1c007801708ee1bc41938635074e17e4031890706e2241425488ff06361b92193c4770de20a5414883bf09520c9c57986e50dfa1c3c1d985a2877f0874149829109762f341ee86fd0dca1c3c187829f14610c8e35a809706ca1c1c2378293052219e40848323065a1bc465d83bf179a26ec37e830f0dc90efe25481d286470a4c31a83a7064611dc17886fd05d2016403d830d03e613221d3c635001e005c37885f90ed10d9614a83be80f301e457784750cf21c540d48cbb03e620f203cc1030032003c00b870704961ad408f846f043a036c37886e500f2) (ReplayFast.packedGroup 6 0x13fc28084fd040a037c20e844101361a8c37e86790342097418a8b01182d037e38c820509061c5414a870f01860cbc08b83f702960e3c1f28b6b0d460684209825d0bee10ea061c48305860a542048cb3071604541f2408584ea14b4106828e80df11ec3bd406d852a0a4420784110bda1b7a02fc6e1023604ac371805f0dce14540238013040a082c0ff86c70c521aac299806f00da1b9436c808501021b6c32a8311093d004e37186e10dce145402381fb0032003c009801701be1b1c29986e508be12fc24e85fb0bfa16842ee84df09ba0ff4341823f045e091435d82571952099c0618b2481bf1b8c37086e70a2a011c0fd82830a6e0f1c2fd85fd0c0e168430985910b62098428a8289050e069c341824d04761aac35d8465181207142618c0304462c9427c8bf50ad62e0a02fc6e1023604ac37181fb0032003c009801702621434292852d0dca1b1c22f8205093a17ec2fe86070b4216442d881b303c20774107821b0d5618a44328acb00be195465483550652037c35d80a70982096c59241fb852a0a441d683b715e61b7a0d9c6e1023604ac37181310a5a1b1c1618295052206cc0fd8af30a7a1b7c09683b708421a540d08413145d07ee08d81b302561b8c37081310a5a1b1c10285250dca117c286829505260eb424e86070b6207ec109838507060524574812d0d761a540d0820684271b8408d812b0dc604c429286e50a5a1b1c22f82050a1a0eb424e85fd0b2207ec10c86030be6084c341821d834e10fa10cc3f707fa1a0c109c113065e2f943558059038907ee371845f040a0eb424e86030be607ec37041b382561b8c370811b026214b436382050a4a1b9422f850d03661b6410983ad093a180c2f9821903f71b741fc81fa843304ac37186e1023604c429286e508be14b436382050a1a0eb424e85fd0bba0a54149848115d21aec1648c2084271b9422f86e105860a541488af30dbe0edc24e85fb0c0617842ef82130dba12042f3838f02261022109c291052a2bcc36f83f918362acc34a810318bd06ce31486c70dca143437186e105860b645a6831d0c0617f42f9859117721aac0d986dd080a0fe40fd83c3135e2a340748331011619520fdc6e1052a0a441d683e1083a026c34a840f034210ea0d9c00f002e120c08a8c010bf232da098c0470a421b1c10a8af6825704ac373852900c204c4372412b8236028436f848b043a1b840fd86e5162614bc5648aeb0c52011c5778325075a146436e86db0d8e01ec1798243051e1a543558259025617640d9853883f7046c05086e10dbe104426a80610a2212fc0fd85350dba1b1c1fc846704c22eec30b85dd0769046e370866b02361b8c10986e500c2143429a85290d8e1b9c0d484bf04c20864139826d8dbe0eec64e421982361b8c10986e500c214d436385290dce098425f866b0dc206a4100850d03ea16a43098b0b09f21a5420882170dbd084e08d86e30cd61b84161800f002e2c4c2978629008e05bc10981310dce14643638219048632c4355807508461a540318415033e23ea098c4730ef6076c0f28bf906b6332a08dc66b0dc20064007849707a209b41f386dd02361b9409880470a421b1c12186ab023e2ab2098c6e10a1a149423086e704e617ec1ae86de82371b7437083d105861354030851b18220fe420286070b6204c429686c708aa046c11b86ab0d0608cc35d41318dc21b9c13981310dbe1044554426d8cd61b841e583bf04da1b1c2f885330bfe304437243cb8dc2011c03085210a2a1b9436386e708f609d43bd81db051d09b6370866b07a20b041498017052214341df86c70a6614b437286e7182217ec309836106be0c0c36d83cb0d0609b432a80dd048a31ba136c26d068e13ea1e5c3fd034a10fa1dfc50d0cd6082437083d103520efc37285250dce09845d783c7893a128c231830d07261b621dfc2830a1a082424b86e1052a006400782930026005c26a8c1104de14dc2fe86070b2216c411b86bb09a22ba419684810d561b6467281cd0d0608e465443b58592136a1d9c29318b10906188831d04810ec637786e305321c121d3c629053218ba1cdc11318a9078e58681e2836f06dc23f845a8733098412d86c487270a4c20b437d88fa1dea139c295052204c41d140b584e6020405a435d8bc210442cd435385261214174432f822e0cba1a4c2e90dd10cfe1618293080a0e0c17842fb887e13841fb840f08a6142a084c2fb02121ac41fc86b485f719e41fc867482630b0c0078013002e0a440998131083d0706030850d052a0a4417d83f90e0a1abc07083ad15e6070217dc29505221ac438980e1075a2bcc17d432f852a22f2196c295052606dc1c9432986aa3372193c2c9148909be24784910a6d08c60818193022209bc1fc823086470b24427430b83821c4c17dc1c10e160ec4381426f8e161b44389870304de1ac20e0c1c1075e0edc38241fb87be07ea04dc2950522026a169c1e103e2053a140c1ff17962dda13fc46b08be1aca137c3b11901054e0a9826e84ef064413b858a84df130412d822284d704b450b81948117041c149829101160c1c1ae830a84631c1c366870519021aba03cc06100f21c720fdc2c3052a07ec23a811308120e2a0c9c1930d1608c4343419383260ff41fd870684af018428686e3161e1aaa128c2c910c1050e1048142849f)))) (q (q (q (ReplayFast.packedGroup 6 0x1ea085c6d70d8a1bfc31b867b0e220e640da848d00f700ec101807b025216640a041058a5e2d9c1c9804701be02a41b2817b03ad037e030848f19a60184297816f008e03a4161829103b607940f387cf0bc62b241ad828f0972052c05483df15ca100c20f818f1682037c33a81a70cd103a60dc84cb01850386164899e81bf068c0cb86928187123c2398b3681630e140e7406b808e0184035816f015101ae007806a8153017c1bc80eb0a32072a042c0cd17bd01be0c6842280c30214030800f008e01e4037859480d30f9c04d83e080c70e9c315406180d2018c042810704ea0a3c08380610032003c10a820d19b60f9c0e940998e321ad437e83150501025e02f829110a902161b0805f05220b24535407d85260ba2034c06309220b0c14984c5012e1494034837d08fa2c8417881e3037501a6292804700d2018c02f80eb0a420ec2034c491098a025c031805f010a01a435786a9053201f43564097852a0a4c0db408580c60ec4369807d812e0df2034c06300be003c034837d06f201be124806b848e012a034c1ff08ca149422881e503b6017c023828f00d5018e031806f03b60794034807d010a1b4203ec06300de131402f87cf03ca0a4429280470a120a141ad87bd055a1eea034c06900c60264290807c813302a402f806900c601bc24884c5065a11ec354846503fe01ac03ec525008d01ae04581e5098a0a4c286850900d60d441a286530d960c5403e84a10b8a17ec30286c90a0e14fc0dd82fd05e20cac15880590132189a054c06300de025e0f281db010b149c147406980c601bc3e781e503b61c4c2928069051e1b4a034c47b052a06a40d3867707361a22031c05f052a0a4c04281bf0152018c03486ef09022ba4129804904a901a6031805f010a02a4213829301162c3c0348059165e1bc2045c29505220eb41ea83bd079e030c33a406980be0214054842700c601a40ff82950f2e038458785fd0c0e040c02c85dd0b6202c404580970722041424086ec816302941fb82c90519025e3cb86070b6217ec2d08b0f00b2038408181bf052a0a44045839109021a5c20e83e5025a186c31580971596191432b835519862c540a986bc81170a5414983f707060cfc08a8ae909821af2034c2950da21b241e7848101c22c3c081805907220cfc1c7406380be0214054842708e2042c03186d30da20c641e78b77161e17f417080650bba308414686410d720ff411c868080c7017c04280a9021611c421381f900c61c4c18c8b770bfa16442ee8c0d038a05b40e6810300b20b84318864718420a3435f83f70472029434383ad15fa2f9433a4063810a07e402f80a90216109c0df808b00d20c641e78c9901622ddc2f48b0f04be096c2fe860705c2018c03285dd0b620a3460283fd01de15c42c081590236037c07482390c7a05744f340e98d2203a432840df8cfa03a4327406983f211c40348633022616b42d585930bba07140e682e10c92308414686c10472037a089c105050e1a8412f865d01d30d54623406983f211c40df831b00c632fc034823d068203a4324865d06aa330a045c05f010a02a40858427052a0a440d081a9034e045c34486a10cee107409681130e1a2f9c319808b15da2ee2045c2d9001e005c14885f90c660c6c0318acb0cba022c37d8331053e243208bc47106320f3c5bb8b0f0bfa0164170806300ca177461081170c36046e310861d0472189208bc6610c7608e4333410b884e1c5438c86d5079e0c641158b0f0c0e016403180650b6218d4325810b0352186c33c410b83fe1b540df8c990b7e097c361865f0472313c08541058342097206fc71307fa1a22061caf30e1502a629680610e3214b40308275037e0b0c054840901be155408280c30cbd037e14a844b08a60e2c6288147051d030e0ff8715079e0b0c14a834506a21bf418a807d0bd2171408186f1090232ca054c52d00c209d4122822f158e0894325813f0d8618d40548ca10cbd021604280610a5a0214030850d00be0a4406186b104fe1aa435983cf040a127430385b101be045c33281a903ea07540a182b11435045e030850d0d620f3c102849d0bfa17742de82950526045c26086a715d212043568319024a0ff408d81130cfd0496030850d05860a4414683410c7e08e4204836114f9037e030850d0d62017c35983cf04fe081424e85fd0bba16f430185f3052a0a4c06f811709821a9c5748481070e1ab418c811b051a0d0431f8239043a19fa08dc6ad09821a9c22483fd09ae19fc172823900b218fc5f28096822f01842868295022a0fdc1fe867f02260e4424086ad177a012431f40df8d661ac4030850d052a0a4433283e503521074058868e8187017c00780df0186092c5ef832e822b117c1028b910939037e0308491065a13f42868295052210741d1809b075a037c36887130d3e19d40ce80b081bf0184248832d09fa026c1488295083a134406f86930d421a44331824f1821037e0308491065a13f404d80df0342067c33440df85220a540308491065a13f41d183ad0756049404d84ff0882140426884bd0a1a037c36986cb0cd2117c18a8c11041231f430181030be60bea06fc0610a1a02c43608677040208dc0cc85af0d1217cc19783f7087d02c622f820501621272042c49100be0a5414887150e321ad41e7832d09a2021408384270daa) (ReplayFast.packedGroup 6 0xec047867711fe04bc04d83db00ea103c382820f08da0b9c2e085f308720fec0a481110d1101b6031804700ee0d7c520898f00261434231822b0c0617f42dd85bd057e023c17382cf009e2282032c04700ee143437687130df218c4045846304560b3c30185fd0b7616f4173898f011e0afa031c01300320a4c148806300ca2f3403686ef063e18aa036c319063618ca032c06506320c3c37d40658dde0c5437440638026006402380770a6a14a4297806100ca01b437886c90de61ba413084bf00c60284139866d075a06a402380770a1a0a5414881f3087a326c34b40638de6011c1618291083e018c375406d808e0b0c148830f0dfa1bfc36584bf00da107c37b841114760acc428406d8dfe098402380770a1a0a5414880a104e619bc1d681a903e610f464d869880cb1bb418786f880c3011c03b82930522045a009c0190db2019437184630dc2020c0098061008e01dc28682c3052a0a4c148806b04821f54518849b166e17ec2fe8607097a184c2ee85b100f601f435d8ae90dce2f0c34a806d148e2ad4450407d8dca12f402380770a1a0b0c160822109a614b427e86c7148e0814583820680f70184023806b00ca1b8c00c86d904821f5403d406580d61b8402380770a1a14d4294852f0d8e1b9c3728261097e0194177866b035209b403cc3d904e5019602380770a5e1b9429486e7097e14d436382610dc20b0c20286dd07f2019452e8079014219ac0d482170d2a108c20a8a6080f31b9c370804705861b7c20f841114c1019637083ad00c9004e370804700ee0b0c228844b0026129406184750dca101436e83f914ba14a4032c3af04e61b7a009c0190db21b8c009830d0481004e371801303fe01ac355847f0906025a009c6e101061b8c225845d00c2006436c804700ee143424385fd00d6290c00988ff00fa1b9404b832d07061aac52280650c860b8c26b8078812f1b9437080470586101436e83f91489004e02380770a1a1b8c22e848700d61b840418a430bfa16f400c86d9001e0a4c00b829100b20b9c16786db06062f3403a848306a2004c1f340838dc607ec2d3407d88a2011c03dc077052a0a4c2744079808e01dc2868ca507fa01243414019803201ae023836100ed01a613486f880c70a7c2088a3a80c31b8402382c3092612443c586df0dce10443f04019808e01dc28682c305260a441c983b305d20bac1a9840508ee016400c8a39109e291415986e30dba1b8435583c3161d006600c805908ba0a54149829103260184081807b00d601a40f08215028e0c1c579806280d7040c0c98293052207c40a2812f060e0914031c06b0462018a034c019029e01e4034407b8032064c030810300b211740078293002e0a445b18bcd0382018e02380770a1a018a03cc193048a006402380770a1a0a4c14885370a060c0c03d806381321b92030c00f002e05341f0812f17ce01245b14019858610140238019001e0a4408f83c507ce16dc0418a5d02121b72023c10b008e0c34149806100bf11dc174404780c602a40238079020e0b0c148805f00c203ac050852901be107c0e5841114fd018e04b804700f2041c03084ad094a0a4c174804700f2041c030852900fa041404b83ad01521434031805f0396059407581d906f20d7c0d484bf03e6311c0b540638152042c031804700f2041c0308105012e12b414881130cae0c24374831700bd044e189811482170b2c04b804700f2041c03084ad058602a420282910ed6017a03ec0a90ce201f4085866c820b0414089811b008e01e408380610a5203441658097095a129416180a9080a0b04149829105ea0d64174805f03960ab41a38a788237011c03c810700c214a408280d10596025c25684a5058602a420282c10526044c17a835915160d1c17486f28227025c0238079020e018425684a505260a441af83030691041604b804700f2041c03084ad01520a4c148810506be0c0c0894115808e01e40838061012e12b41498291022a045e1af8302822b02a4089c6f502170a6402f4105820a0b6c17a82d901a20b2c04b804700f2041c03084ad058602a420282c10a520d645458347039504161658097008e01e40838061095a0b0c054840500be0c3c542407d812e011c03c810700c212b4252807c81bf02a437582990e0102a604b80a90766011c03c8107095a0182054c097008e01e408382c305260a441b0806107b20bbc02f852906be107c18180e901521bc437e870f0e2a037c38e40e98586107c14886750cf619b4337867301bf104411640a9812e01841ec804700f2041c294835f00be12941b0826f075a143406f81b9166e12f407482970d921bac37980a903f903a6149829106061bb438b86f90e160c3c14f849f14ce196c1a08cc30c8d037e161809700c2011c03c81070a521294257836104de0b04007801709a60cb459b81e90f9e02a419080a300e902a637681a90d91025e04b804700f20d84083407b8292040c0e0407980f20f040304079808e01e429a8060808f011c030406b852a0a441858af302a9011e06f8473008e14c417c82470492090c0eb806a808f11cc06f8047098a148c279404781d2037c16182910a5e011c0828b1302de0c9402f80a915ca2bbc1b2841f0206042c03d86690c4e1b4436586cf0076104442e407b891214641cc86bf0c621be43858675036a)) (q (ReplayFast.packedGroup 6 0x7ce0e98019108107ae3c8817083b730b46448b1a82e305c400c886d03a70b2402841cd81a2034c06b880b175a21a20b8c2cb00a300640b880510fee073418682eb0122027c42482dd06be1cfc2178852839b00640d1c8491096000616e80c501222d3c000817781222ae20b8c7910032213c16680191091014641e801982ee05c400c82b9004202540d182c902de0144596818b01a6288c4a789e7066e01b20b8c17102ef006418681d282e300640d180458592318200cc40f061a00640ac89850f721edc0c48aaf0a9601140bb81cd013e2334175809305ba30ec39981cf12760644036897902e207720e6c79102ef00641868159010b0b344cb401982ee07cc0158b69017a00640e6808512a900660bb81f316d202f42e6802b00322abc2a78575012a076c5eb808503d507ce0bb8019012a073c18689bd03b624fc0668791013e237417580c518e905de0bb81f317d20da405e81cd12a907ce0bb8019155e153c2ba809503b62fa41b480bd0b9a2f5c0f5c95706be257a0bbc019012a073c63b89c2803302540f4801916d202f40bb83691295006604a802f061a26d450681db129607ac04f82eb11e200640f8c0c503df033439341eb881e046c61c816703922b444f141e999c6284a083c385020d078e5ab8bd083c3255413288c283bb0ce419d83891765003e007801a83b703040bb40fd885e03f20ecc2c9141d075e164884a83ab0b7461d855b0685074e1648158802b2f6400a4031819200c209fc2c518e500e609f8406801f003c01c41d1830604a20e7c01f005e04dc5ad41cd812a05da0e5c0d701a620320e0c547036106fe01082bb04c506ee0108b2c837303b45cc41b785762db2028c02f00a22d0a0d1c02f034506d6142842a836707c41d2876e8347068c55740a3801e028a0d1c44f0a99039606980e50422014a0acc88f133e26244c881a310420ae40ac8c5d11a506b616589a8834726444c4899f12f6208415c8cd0832f065c424419d833a207415c898c833b0ab4159881a8333066415e82bb131d066640f82b7103505660178159155d065e165886c82870b2c41140a1870a028208cc235028604620c9c2c91331063e462800b11d504e609c818e82cb05340b2418f81ee05a42bf416382c6025404988d682c7247404789a282971e4446640c389ee052a01bc39d164e1dbc182401182f20fbc008803702c614ec61640698186020c034806c82ef034c5be8b8a820702a430040ff859a21f207ec18b169102ee1c683f4811305dc1f78bfe802b314c0bb83ef0206089c0b1801501fa03fc0ca8c4303de077413e80bb09e21584205407396c60224039417d830a06244fd41738ac62b0a0b7c02116f105b64c3883f011e23d20b5c08f012a23fa0b2cc970ec9057e1ce83f302bd058605f876681730b5416b80b882bb10cc0ae415f98e601ea0aec3710ec505662a48b4682ab0dc41b789be82a7133428284cf00d5053e09b8bc682970624017841a8293167c2c44147830a20e20a2cb9717ee31920a1c277194d05062168418820b0e04082413f86fe30c2084c109002e087a037c27b00dd04ce09988a51326034c4ab41338152223406a888882630ccc0e8412f827a04a2096c2c914a904ae0998b15084500d61d0803480df04cc0374035892a00d41544129805e1e22092c08f005e2d3a090c3e9073a31ca08fc0370225046e01480c90095045e2b8856f0aca2afc58c410d81a62d2a06dc0911701036614280da80bb007c02e40a981ae036202ec137021a309c02e854c810302a4040405d80ba00f2085c2d3197a042a08ac18502d22fc200dc0570035044e2108ac5031904460ed81e7029e218a085c28b024104260f58ae11589041e0b98c3681870fb4061410587d60daa081c3ef02ee0582075c2c9142900fe2a2803e81d304dc53640e395ba034c21840078046001a06fcc27004d030e19a806a816f0b2c42440b185962942054c33507e201aa050c17d17a9026e0c38bf50b0e2d2204cc00b13d5025e16589e88117007c57d408387de05e420340818f162b64035407f80ee0cf2007c00f00fd01f60078b6e80f7003c59a4079801e161203bc00f098d01d60078ace80db003c598406b801e0b1a00dc00f003501a61998b1080cb09f458e819480c70b2440d406185922672023c187026e05a40d6403180ae00a45c280b70c12038c040837a8033315c00c8a0d05be23da00cc2db05ba23c200bc00f168a3244284401382be2b8c5af400f80d6004c00c804700ee018c030800f0a5214bc51f88471416011c00b82cd1489005e023829114620ad452180170faa1f5c03b84a5166e0b0c20280b100f226ec09b80e8802f0a440238a31058602843ad841f00d2291c2148a44801f0a4402380631462006403b8017011a263c1af8a3f1482211c04f8031001e2dfc450400f808e003c05e80c112a60a6c025401780260064031806100ca01b41488047146201dc286835f147e29044c780170c5a18cc31582cf0542118c11585fd0b7a0b9c5a788a080db0a5414883ad01160ee41e9870d15e619da00bc291008e018c5188077147e0064009806100ca143400b86ef0dd2082c14f84a30dd6180c2dd85f3057e00ec336809b081e0b3421c401780c6011c1488a31131e0064009806100ca01b437d82cf053e1c344238047148601dc286800f002e) (ReplayFast.packedGroup 6 0x30ea02bc00100de003e001800f00ae0b2404181790b7211ec629807b07e61e2c00088211312269c15c802100d22d741bf89a512f62d5c05480e880af003c001808302f216e423d83f300020eb415b801303060b2441080571311000e000830d00be25f403983e900d6206c4c28003132a2d740388979033a30aa001c81b030a1edc3dc8199027a30ac4bc817f16d2322c0ee80bd026224ec4c983c9000604a2039c00100be01be63f899680bf017c00782c900dd01c61ce811f0be901be000898912fe20844d382b916ba30ac4bd4065859206b202fc001056e0b2402cc98912fe20840c28057804204ba007c2c9035a00060008791001d01461648a58809b01ec08940018002014400c805900ae006402680db0abe21ba02cc01900b225aa02bc92705922422028c00f07d201ac3c58051038e060402b803903ca079c629834f031a2e8a02bc5b915ae0fa4035878b069e107c029802b022204c2029c47b0b950146186836309de003a024c07f00d500de2aa806e8003003c3c88037001e0064186809f00a20bac000833700da064402482c91212072402687328093064418682eb0032249c514804d02fa1cca000c0190002014c164804880a700640298a50800300644018877000221ba029c16f1525012652c80011211011655f859d00a60d2c0c184f5174500de186800f00fa13bc1b1401b81a603b45c5400f801e011400c804900ae31740678029009605d4032805f0036034c060807101ba185401b809501fd00de01b835f160501c60c880190e3e1d1404a81468037006440980950035017e00c886f012a017a032c00f008a012401480cf009605d40c88c5d00ae0064186808d03da077c6038be700be006c06980c10e8a1d0c0cf87468037204c4a2801b1291017e43789d5003627ea02cc2c912b9015e024830d00ae032c014804b00b201c411980731709016602480290196012c0058229001e0c3402c8cb500ea08cc1fa844d0aad016602480cb061a07b4014804b016a003c11480310a16311419c87b1046608ec2ab805f0a6e0d8a024c00f003201640248927118e034c060811700a203ba024c019001e0164048809701160c34175804d010e012439880790e66019439680d312ee0b2c4ae407980f2011204bc30d013d022e06280bf12d5021e18682eb009a1c9a02cc00f008a00641868059001603341b480750176014404f808711da238c00d8802810f006402681910e4e1ccc062817c80f3066c39f4059801e011400c830d001603341b48051013e016449382cd126901660c8801900b203140008723030a280202cc86f13f62754017805c806f00dc392404d85ba0b7c52840378e5200dc0d48c3f0e4100de39181a10e5100d61648a90801f00d40678029009605d462e8045001e0b3401b8095059227bc00d89c2806f003c016c2cd0645006e0178036801f00d40678029009605d462e8045001e21b452789f913a60ae4615400f806a00a4067800f009605d462e8045003602dc16589550c2226f44f480d31576013200dc0cf0052012c0ba8057196a333c11080d1016e056c04b400f801e21b4527816f1521003e01a80cf0052012c0ba8c5d008a0c34007801b010e065c01680d301f2016451a89eb197226fa02cc0d3012a00bc61982a30a9a26e45958078805b0b2c49f89570116254200dc00f01ba00d40678029009605d41868c5d008a0534052801b012a325c01680d30e561d4c0f681df192606343a7818513da05744d8402d992e0254016895902de25ba016c02f057a0b2c0218c27128d006e052814d08ae02e2007c035019e00a4025817518ba016418680a700ae02d4018833900e602340f681df17ce311461182330aae1134174810108ba120400d800f01460f8c01681f708ae03d4063856d0b2607143a880e70ebd03d65bf874902aa2a3a05cc1cd10d6209c1b88752816b032402b823f045e01c405a87b0806f04dc6138c94806b00dc01a837680f304dc64a403780f202445c082dd018a00dc01a830d05d6256c04f81ee80f300dc01a8a4e806f00dc0488035008a0c34175809f00f2031416e872700921cfc39881a707fa03d203cc0911092007405c8a330566048c5b6854512aa2afc03c8b5313d102e6424835f14a60a1421a873b057a0e84526839d17b61cdc20f842504e20fcc0c64037806a0114186809f01220bac0d1803701ba04cc39682dd1496078405f85cc806f024401b8a4b018a0b740f74037803a00bc048800118661534595803d06d204dc4de4035806a0b2c4924035808a0c3404882df013e0bac0b182b9056e05c401a886d018a2e0439380cd102100d604882df0e7e0ae421a8035006e0d7c4388b81102900de06e81cb0e5900d604882df0e7e10d415c803506be07c4438403581220b7c15c8025061a06ec06b800102ee1cb4535879f0f4202f46708b27006e02e413c8034837707c44344171812221ac0628b810e4e0334407416385be024439c41198592243a07cc095057206ea043c2d1010d011602281e881770bb405d4051861a058c04888028033014400c830d02b102162c585eb01f20462031c2c901090066028801900c50396164898480a305c40f9818903a607ac02880190ffa0394405417183e606240e981eb00a20064207830d05d605c40c887fd01220b7c04f873282e305c40f5840f0029))) (q (q (ReplayFast.packedGroup 6 0x1e44003400386b6000c03780070052033c025816718ba0ea4007884f142627bc4e1802f026e2f1c142836114c5003e0038c5d07520b34525861113d226f455d8ba680070d6c00387910005003606b8b511865000e032800d0006005c619854d16560b2c1648021152e003c5134017859600d2001c007005e000c1d48c5d002e0b2c51689ff13b2037c53c4003800e00bc619854d1656317400b82cb059229cc1588002801f0aec59d400d800e1e440a1800d059621b4408884301a6030408b8c1306c221fa006c00700520324025816700620b14165887501ae210c0058c5d106e20ac0c280f7174e152c2a785810ba6055c1a5822109ea04ac3d84007805a003c03e8007000200644a988ff001a28fc4c7816b170100661ad800f800e00040078a4111fe0034045898e801f0034003802d07d21e2c00787af1206233461980d70a9e01ac47885750ba624041a584f5030213bc20f8ad70b72242c1b3847b18262d5c04e400f801a00bc003802d07d21e2c035800f132626444c28033131a0d84090899b132a04f400c808d013a2e5200cc4370f6e015c4bc8115003100ce4c287b7005e270449d805712f2017400cc00b12f9003e0068007005a0fa4035801d005e1e2c047800f024a020c0628019146a0d840908a5b14aa2f5c09e8bfd0ae500663ec802f01c6255c02b89bf00ba0262007c36100fd00360038001108e0d6c0038001108e001c3fb800f000e0d84422884b10362124429883d17360314006400f8066001c1b0884b10362124429883d16e203145bd804c801b15bc02640078002001c006835b0089001e0168007001a0d6c03e83e9000201ac00780e100022db41648960801f0fa415d82b100b601c41648a82801b00340038021005a0fa4000800f122e01ac4688c3301ae15342a785b50ba60d2c27a841f072a0a94486807112320aec0e188f4801f003400782c91241003e0068007004200b41f4878b001e0d841d08019073a01ac01b81030152153c2ba803f057629b409e82c911ed00fe47c892311aa24cc02988c4806f008401b82bb007e04f45ee87ad11b2015c043403f857600843e788cb00ae2f7409d88da806f029c01788f90f6a23544998057050a063c64b85b702d22f1a007c00f020602a42a78575006e046401080a914da040c2a785d30a9a2cac1f48ab509ea00fc09e80270592248c5ae88e0807f232c5f188ba806f0ac41b0890f119e23cc45f80531225003e16483e900d61e2c3d9890f11ee015c15885b317422382006c00d000e00b41f4800100d603841f48001011e00dc007807100be0084000812513a20aec541400f800229a40928a66801b0184003802d007e24ec1b082c9001e0fa40358055133a269409083c9015e269c05e8221057601640c0800c801f01541f482b1059226941e480bd17d2003a01fc061000e00b41f4808f006e0d84164803f00d604840348967036e2a3a030c077000e00b403c83e900d61e2c1b0806102420b243df8989135a01cc4d34087886e059203cc3e900d61e2c15885b30a8a0b243df805712f6009c4c44077805a0fa403580070f16023c01b8361059200fc09080690fce288c54a8a8f00e7015c21b82bb02c901a601089d100d201cc15d8a98807f29c403b8a18806f0fa401f4007800e00dc000835b0ff5014e0608c12806f001c0008037008b0b2448a4037800e1ff401683e900d6001c3f987ff01ae01142b780370ff20d840908805027e1fd460980bd16d2060456b80530b7100de3f980d707d201ac3cc878b15b6153c2e9834b09ea2e8c55a8183055e0d8440088050fea0a145c487f103020ce401c4007800e00da02fc2c91501016e1648a66806f0004128400786b600b4003836105920fa4035885710d221c441088410242035c142886b008a10dc2b780f1017a02fc5b4880b0016053422b833b006e1d8202bc17f03b9001e016836100660a741f480570212322c003405780662d74003c007157e0b244348b711041001e2b782c9108221a44108871104e017c5b880d7009a20cc2a580f300b6001a016c079010e241c0008a45005a265c02b8125149d021e0488079010e00041ad88fe812300b40438079000202444c7809f02d628fc06280011416263c1af8a4909b20a1421a87370e5209243a0409186b6021a046c93b00e6257a043c07918f200b403c8001010e263c520808b824a28fa043c361059a01fa041c985024a283a03fca0d149626440398a5280f301e4165800106b601ee1648a8480f30b2c49282cb005a000403c89a115160494542407986c20b245488a27135201cc54e403f94be00fa034c021144a01a44c44077933a29d4039c08f01ae30cc5bd80f280d30aec4e8405f96e2152c2b282c91706002c405405786b6295a026c0d71825005e1d08361073a2c9c61a832502be31b450b818d002e1092016c02d032d01061648850803304fc026401387d2107c5628c4c8007289c64689d2800300640008003032626aa007c97b1312007c09b804080070004186800307e6003c3dc87b700ae01ec0bc80830b7201dc009899500d201c45888993033a263419c80a905ed004e000800f1036000c4c8805700be25e400f8985026e020c0bc85b908f60fcc18683ad033207440094071873a0a9c20f876f06ad017e03d83f3167e2ce462e82210166233449d80ad0ace) (ReplayFast.packedGroup 6 0x2da405e817f070a1e441b48bd5122a2584544808f01a60a140dc4027800a00045428005144e0014436800315362abc0c48361153a10bc5ba835b152100962178b74802f15442ea842f03122d22007c01706b6003a00bc005139e000c4ea89b70312003c4bd8827009a035c2a8854f0b1a15d44ea89cf06c2054c4eb84f7050a10bc0798793007606c2007c00500022722006c02505622742002c00506c200b40058029005a05e401883ef0812041c0078017000a000c0198aaf0a9a2cac1ad800d009200d452d89dd004e29ea01ac00f002e00fc002818900662abc2a8858d06b60034142842f171206c409b8942805b003c00b803f000a000c0c4802900662abc2a68b2b0aa21634017835b001a06443c88181005a10bc3bc8285006a08940d8803b18b61cd2016c029007e005c006800f000a0d6c3c88033155e152c2c0802f140624c45fa84ed005900d63bb8771085e069452d893100422cca019c00d000a0d6c0eb40318052005c007800d006a2b542a8854d0baa16d40188033008218340a0808910690106018800d025900ce018800f002e00fc01a8ad50a9e15d40c4800d00662a84142842f17121db44b78167023624ac43980c5179d00ce0078017006600d6002835b006a00a400b800f031200fc0068005000629dc1b088730c162a845578047050a152c4fe8b890b022fd44b783690b6d00d600283610062005c007842d031200fc0068035155e06fc09e85510b1a06c41428a5a806b00c40148017001e062401f800d0006216443c860b050a011c5c48835101a04e41b48828805300141b082cd005100b64ba836913b900a60188017001e062401f800d00062a940168285171225c443a8aaf0aa2153c2c68575035e06c40b3813713b200ac02580bd01922f5c047892c801f00141ad800e8033023c033400f83b20036007800d00821392006c00f007e035c00b84f7179200342e885d70aca154c5d380ab031620bc403400f807e035c1a28017000606245cc854f0aea174c5e48041001e064400c83a9001600a402782cd0069013e01f8125191e205201ac19102ea0ea449b880500ba09ac47281370e9a069c3aa4029807e03c45c480c51191003e00b803f01ae2e642a785d3179201042ba854b0b02062401a80f1171202f40628be9059a00a43c888e511922fd40074035802e00fc06b8189068a00d41b4817b01ba1d5c0d38758806b005c01f80d717320b342a785d31792152c2c0818900521e4401a882d100a2fd4647883b0016205201ac03f0f220494164890a8053005c01f887f13c204945fa89370752281a00cc27d173a065200bc017000603aa00bc2c9002e000c3c88c70802f005c164800500060d845324017803200bc01f8003050a00a40928c33006e154405e80c10b1a231c0058be911da238c0c28169002d00a6002800300520d6c4974029807e00a400c802f018a023c00e8bd70ade15cc55f8b2b16a62b0401e8137059a060c002800306b600d2014c019005e00fc0018031008200a4028804f125e0314047801d17ae2e042b98973165600f409b836913b5013e00c8031008200a402882cd005e00fc0018125009e00dc49a891100130bd405e82a900122f7a028c003007e2a9c0928938805300c4001805100520b340208019005e00fc0018059050a00dc05e804b02ce006401780030f220ea462e8a05029e277a02cc791155501061b0800480630d6c002401980060102002c059007e006400082cd000a288441f802f09da1e4447a4005803200fc06980c1022e00140008b991826152c2b28581169600c43c888df123e2fd404488e68063006401f80d31732152c2b28b4b0b020b340028001139a246c5fa83a913ed006601887910032000441f816d007e000400c88f5018a2534018840f024a027c50f833700da06444f2818b019a1c8a018c2cd00020c9a00cc001006200641668962803300c400c80050002017c00589b317e627da02fc0310002139a018c019000200c44048831081e30e400a4031803200c401f840f0002073c047805f0f22230202fc0010f2200544734031800a00fc0008941136630e41f788df00ea209409289ca8033001400082c900322abc2a5858117ea26ea00cc2c90002211a002cc5d06d2000400c8031007e00040698063000a00bc633805f107d018e01f800109da0b2447f403180060da401f800100622474433844712c901661648030807f0b2401f8001131d011e0bc83ef127a00446448058807f039401f806306b601941b080690592206c4bc8047133501a60c488171302260c017842f17dd011e217804680cb002c01f8189127601940548b650a9e174c5e482c906c2266a024c3ef00220aa417f804880cb0d6c164899280c700fc1b4893b00c60d6c1b08065031224ec1648993191e052a032c819131605142724061885e13dc3be403f859200fa02fcabd173101760bf8b6900560212018c0030061016e1b08a5280b32c6c15540539446139406b834c809b273c30789b6808b2e3c154403f80062662019c189085a00ca01bc04d16f62dc201acaa3140217ac4ed403395820e5c5c640318002291a016caa3085e2a92007c00b11dd001e619854f0aea035c0268bed011e23da001c00f0006001c0008c7b1489001e003879100060004165807a80330b244a94017826e06aa001c003001f)) (q (ReplayFast.packedGroup 6 0x12000c00b001a000c00a800103022b5c2dc84eb09e20fa4277878b000e023c0048011038e004c0408b1106ce003c21081830592009c023837500b601240218285086e0702009c2c90035004600680090006001c047800109de0b24008400d800206042dc84f115ae0fa4035878b00ea06f45ab8367002500260128001001a001c0628003030216e426a805303aa0d6c004400d8006003400340158002060456b83e909de01ac3c5800700562d7408880570262002c001808f00220b24006c05300ce0032008c02f00b6011c06c805e801700cc01e4001800200dc164803e800f1e4402082c90f220152001c0350592000a000c00700320044036801500461e44207800b032206040038001026e00845fa81690b062cac2ac8577021e0db43b98bd5085e0164023804b05c2031400b40198f2200445b48181081e002c0c88007004600641c280a1081a092400e801f0592011a00fc42f0fc900660038019003b0b2401e401980220604015840f0016064400a800700460064164805480330084207808f001e0b2400f8049005a10b409e8acd0e6a013c0d98b090eb9004600580070046061c000400f85760b24024400b8016004401e8089081e01743c883ef18a6005400380230302007c02f8055004e011c1eb802f038e00e40248069001e013a00ac00300230b24003c0350f22001a007c01107de182c0ed82aa800f001c011801d001e0d6c028804d001a00641b0803a801f00742078041001e0d6c0068089002a00ec1eb8052803b0604207801d07de0104004800f0812135400a8053004a02fc0ea401d881e06440038023030201040e48051009a00240b48093013e1cba003c023000e00742178029014200ea00ec181004600ac5b4840f010a00c4207819103920d6c1b0800d02a6018401d4007830200ac5b4840f010a008c1d6842d027a0074037800f03920194003802d06c2011401d8301050a00340a481b080df008c0c0802b16d2103c042842d0063027c037401d824e318c00e803080df0644007816b03921cd2019c2c9001d008e011803280db0b2401340238592016a00bc023026e023c5cf801680d310b41b94067970603540b9400180022262032c0010f49018e00088b480bf0004445405b8002227202cc001110d0156000888480a7000444440518002225a027c001115d01360008892809700044484049800222ca023c001117101060008882807f000445b403d8002223a01dc001115900de00088aa806b00043f640338002226a018c001110100be00088b080530004453402780022252012c0011145007e00087a8803700043d34019885e026a00bc01d0031003e000888c801b0004452400980022282003c001113d001600088a880071fbc000c005001a0004001835b10d1000e0028007000602c40078007000a2fcc00489bd0012003c000800506c22644529828517d20da462e80bd12aa2404047801a800300140008a1d0002001400b800700062a1c4308aaf17e6152c4e4856518ba0da448a810d12c100360038003000a02c400382cb001e007c0038bf3001a001462e89bc803f001c00280b6801f003c003400d803e00340038005004a26244d688210852030a00fc00d06c2005e001800500020564543400d800e0034007c00519590036013800d000e001400080170c1e06242a8854d001e17545958c41072a007c017801d011e2fcc01e8135027a00a40188b5912c20da44e440318b6e0da44b4402992da0da44eb4027800e001400180b0803f003400380051082183c0c4854b001e160440583690016209c5158832801f01540b0400d8012001448040098596001e0048007000a2082004c0090006001c002886f10820034434801706c221c2006c35b0013001c002800110c1001e001801f001e00140008029000e00d448a808f039e2872003c0350062007c0198c330a9e174c1a28029004e001447b836109ca0034003800900a500360028a0d001a286201ac791004d00c600f80331866152c2c08029004e003c00281cf002e2fd40478791006100ce014801f004e003c0028033006a073c047835b0f22248201ac02900660d6c0028a22806700140008a81003e003c002800106be2874544813703122abc21781b4806323a404489288053003c0028a29026e0004543801f005e009c1ad8a93186615345958c95011e1e44493401f803e009600280031355007e00f80051311007e002800f155e152c2c08bf512fe003c668800502b2103c013817907de314c3e0801f06b6101c4c8840906fe0e0c158899d03c6012200fc00f004e103c002801f134e318c4ce860b008d005e00b860e801f003c0138025005100b608280fb070205441cf810b023900960028025131221045b480bd06b6288c1b084e50f22001a012c02d000a0624018882106b621a41b0860f004a21c2018c02d0312001455785510b1a00c4216813d037e06c44c8828500b500c60168aaf0aa217540028031134e0d6c08389a506c225fc07e89ac806300b4557854f0aea15442c6818900062da405e800506b60d840188a8f152a041c217828503221de42b481b0806300bc002803716fe023c3c88928805b000c5b480bd000a21bc51489ab005e0d6c5498361006e2a7a014c003000a000454380050002218450e8029150606fc51f4029800a00044308a1d133e) (ReplayFast.packedGroup 0 0x60094165800100c5000e00082cd0592)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17988 : (runProg 6 (evenMask 217) (s17988,get4 s17988 0) p17988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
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
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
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
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h70 h72 h94 h98 h104 h110 h112 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u71 := (R u104 (R u72 (R u70 Z383 70) 72) 104)
  have u68 := (R u104 (R u72 (R u70 Z392 70) 72) 104)
  have u80 := (R u104 (R u72 (R u70 Z394 70) 72) 104)
  have u88 := (R u104 (R u72 (R u70 Z395 70) 72) 104)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u104 Z2011 104)
  have u103 := (R u112 (R u104 (R u72 Z2046 72) 104) 112)
  have u100 := (R u112 (R u104 (R u72 Z2055 72) 104) 112)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s17988 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6760 u68 68),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z1399 27),Z7625,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u38 Z2772 38),Z3861⟩,⟨⟨(R u91 Z544 91),(R Z7040 u71 71),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1598 91),(R Z7818 u110 110),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2980 121),Z4328⟩,⟨⟨Z878,(R (R Z7251 u98 98) u110 110),Z878,Z878⟩,Z2201,Z3241,Z4676⟩,⟨⟨(R u94 (R u70 Z1141 70) 94),(R Z7418 u80 80),(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,Z2574,Z3519,(R Z5671 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z6787 u68 68) u80 80) u110 110),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1447,(R Z7670 u88 88),Z1447,Z1447⟩,(R (R Z2855 u103 103) u120 120),Z4064⟩,⟨⟨(R Z614 u80 80),(R (R Z7130 u71 71) u98 98),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1774,Z7845,Z1774,Z1774⟩,Z3076,Z4412⟩,⟨⟨Z934,(R Z7278 u110 110),Z934,Z934⟩,(R u112 Z2250 112),Z3282,Z4905⟩,⟨⟨Z1210,(R Z7471 u80 80),Z1210,Z1210⟩,Z2639,Z3589,(R (R Z6008 u68 68) u110 110)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z6823 u68 68) u88 88) u110 110),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u94 Z1538 94),(R Z7749 u98 98),(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R u57 Z2915 57),Z4148⟩,⟨⟨Z675,Z7181,Z675,Z675⟩,(R u101 Z1898 101),(R u57 Z3112 57),Z4504⟩,⟨⟨Z1013,Z7313,Z1013,Z1013⟩,Z2348,Z3339,(R Z5052 u120 120)⟩,⟨⟨(R Z1328 u30 30),(R Z7527 u98 98),(R Z1328 u30 30),(R Z1328 u30 30)⟩,Z2657,Z3712,(R (R Z6328 u80 80) u110 110)⟩⟩,⟨⟨⟨Z472,(R (R Z6863 u68 68) u110 110),Z472,Z472⟩,⟨(R u27 Z1560 27),(R Z7766 u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u57 Z2948 57),Z4256⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R Z7209 u110 110),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,Z2135,(R Z3182 u30 30),(R (R Z4576 u100 100) u120 120)⟩,⟨⟨(R Z1092 u69 69),(R Z7377 u110 110),(R Z1092 u69 69),(R Z1092 u69 69)⟩,(R u112 (R u104 Z2478 104) 112),Z3437,(R Z5369 u120 120)⟩,⟨⟨(R u91 Z1381 91),Z7565,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R Z2694 u100 100) u120 120),Z3784,(R Z6564 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6772 u68 68),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z1403 27),(R (R Z7643 u88 88) u98 98),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R (R Z2803 u102 102) u120 120),Z3866⟩,⟨⟨(R u91 Z555 91),(R (R Z7058 u71 71) u98 98),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1629 u30 30),(R Z7822 u110 110),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u57 (R u27 Z3012 27) 57),Z4360⟩,⟨⟨Z898,(R Z7255 u98 98),Z898,Z898⟩,Z2221,Z3260,Z4692⟩,⟨⟨Z1158,(R (R (R Z7428 u80 80) u88 88) u110 110),Z1158,Z1158⟩,Z2585,Z3545,(R (R Z5775 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z6801 u68 68),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u94 Z1483 94),(R (R Z7676 u88 88) u110 110),(R u94 Z1483 94),(R u94 Z1483 94)⟩,Z2863,(R Z4084 u100 100)⟩,⟨⟨Z621,(R (R Z7134 u71 71) u98 98),Z621,Z621⟩,⟨(R (R Z1813 u100 100) u103 103),Z7849,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z3092,Z4428⟩,⟨⟨(R u27 Z945 27),(R Z7282 u110 110),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u112 Z2261 112),(R u112 Z3296 112),(R Z4917 u120 120)⟩,⟨⟨Z1219,(R (R Z7476 u80 80) u110 110),Z1219,Z1219⟩,Z2645,Z3614,(R (R Z6148 u71 71) u110 110)⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),(R (R (R Z6842 u68 68) u98 98) u110 110),(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨(R u94 Z1542 94),(R Z7753 u98 98),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u57 Z2924 57),Z4180⟩,⟨⟨(R u70 Z702 70),Z7187,(R u70 Z702 70),(R u70 Z702 70)⟩,(R u38 (R u37 Z1910 37) 38),(R u121 Z3137 121),Z4520⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z7330,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,(R (R (R Z2404 u39 39) u45 45) u48 48),Z3382,Z5082⟩,⟨⟨(R Z1332 u30 30),(R Z7546 u110 110),(R Z1332 u30 30),(R Z1332 u30 30)⟩,Z2661,Z3722,(R Z6410 u98 98)⟩⟩,⟨⟨⟨Z486,(R (R Z6869 u68 68) u110 110),Z486,Z486⟩,⟨(R u27 Z1570 27),Z7777,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u57 Z2952 57),Z4272⟩,⟨⟨Z783,(R Z7221 u110 110),Z783,Z783⟩,(R (R Z2164 u98 98) u110 110),(R u94 Z3188 94),Z4592⟩,⟨⟨Z1096,(R Z7384 u110 110),Z1096,Z1096⟩,(R u121 Z2529 121),Z3446,(R Z5381 u100 100)⟩,⟨⟨(R u91 Z1385 91),(R (R Z7591 u98 98) u110 110),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u101 Z2729 101),Z3818,Z6700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6776 u68 68),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1423 91),(R (R Z7648 u88 88) u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2811,Z3879⟩,⟨⟨Z578,(R (R Z7081 u71 71) u80 80),Z578,Z578⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7834 u110 110),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u121 (R u91 Z3038 91) 121),Z4376⟩,⟨⟨Z920,Z7263,Z920,Z920⟩,Z2226,Z3266,Z4708⟩,⟨⟨(R (R Z1197 u71 71) u88 88),(R (R (R Z7447 u80 80) u98 98) u110 110),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,(R Z2592 u98 98),Z3564,(R (R Z5783 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6811 u68 68),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 Z1529 94),(R Z7734 u98 98),(R u94 Z1529 94),(R u94 Z1529 94)⟩,Z2870,(R Z4108 u120 120)⟩,⟨⟨Z647,(R (R Z7158 u71 71) u110 110),Z647,Z647⟩,Z1822,Z3098,(R Z4456 u120 120)⟩,⟨⟨(R u91 Z977 91),Z7286,(R u91 Z977 91),(R u91 Z977 91)⟩,(R Z2273 u100 100),Z3303,Z4957⟩,⟨⟨(R Z1226 u8 8),(R Z7491 u98 98),(R Z1226 u8 8),(R Z1226 u8 8)⟩,Z2649,Z3619,Z6206⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z6846 u68 68) u98 98),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u94 Z1546 94),(R (R Z7757 u98 98) u110 110),(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R u121 Z2934 121),Z4208⟩,⟨⟨Z724,(R Z7195 u80 80),Z724,Z724⟩,(R u121 Z2093 121),(R u121 Z3144 121),(R Z4540 u120 120)⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R Z7353 u98 98),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,(R u112 Z2414 112),Z3388,Z5195⟩,⟨⟨(R u27 Z1363 27),(R Z7553 u110 110),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2665,Z3752,(R Z6534 u98 98)⟩⟩,⟨⟨⟨Z506,(R (R Z6873 u68 68) u110 110),Z506,Z506⟩,⟨(R u91 Z1584 91),(R Z7782 u110 110),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u57 Z2956 57),Z4292⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R (R Z7228 u88 88) u98 98),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,(R (R Z2168 u98 98) u110 110),(R u94 Z3202 94),Z4616⟩,⟨⟨(R u70 Z1127 70),Z7389,(R u70 Z1127 70),(R u70 Z1127 70)⟩,Z2554,Z3470,Z5420⟩,⟨⟨(R u91 Z1390 91),(R Z7595 u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u101 Z2740 101),Z3828,(R Z6748 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z6781 u68 68) u80 80) u88 88),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1427 91),(R (R Z7654 u88 88) u110 110),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R Z2829 u39 39) u53 53),Z3884⟩,⟨⟨Z589,(R (R Z7101 u71 71) u110 110),Z589,Z589⟩,⟨Z1726,(R Z7839 u110 110),Z1726,Z1726⟩,Z3069,Z4392⟩,⟨⟨Z930,Z7274,Z930,Z930⟩,Z2237,Z3273,Z4724⟩,⟨⟨Z1203,(R (R Z7451 u80 80) u98 98),Z1203,Z1203⟩,Z2616,Z3570,(R Z5962 u68 68)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R Z6816 u68 68),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u94 Z1534 94),(R Z7738 u98 98),(R u94 Z1534 94),(R u94 Z1534 94)⟩,(R Z2880 u40 40),Z4124⟩,⟨⟨(R Z669 u69 69),(R (R Z7162 u71 71) u110 110),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1833,Z3102,Z4472⟩,⟨⟨Z1002,Z7292,Z1002,Z1002⟩,(R u101 Z2320 101),Z3319,(R Z5012 u100 100)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z7522 u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2653,Z3649,(R (R Z6312 u80 80) u98 98)⟩⟩,⟨⟨⟨Z459,(R Z6851 u68 68),Z459,Z459⟩,⟨Z1553,(R Z7761 u98 98),Z1553,Z1553⟩,(R u121 Z2944 121),Z4232⟩,⟨⟨Z739,(R Z7201 u80 80),Z739,Z739⟩,Z2117,Z3172,(R Z4556 u100 100)⟩,⟨⟨(R (R Z1065 u5 5) u53 53),(R Z7358 u98 98),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,(R Z2434 u103 103),Z3415,(R Z5231 u120 120)⟩,⟨⟨(R u27 Z1377 27),Z7558,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2675,Z3763,(R Z6550 u98 98)⟩⟩,⟨⟨⟨Z512,(R Z6877 u68 68),Z512,Z512⟩,⟨(R u91 Z1591 91),Z7788,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2976 121),Z4308⟩,⟨⟨(R u65 Z862 65),(R Z7234 u88 88),(R u65 Z862 65),(R u65 Z862 65)⟩,Z2193,Z3233,(R Z4636 u120 120)⟩,⟨⟨(R u70 Z1131 70),(R (R Z7401 u80 80) u98 98),(R u70 Z1131 70),(R u70 Z1131 70)⟩,Z2563,Z3508,(R (R Z5547 u100 100) u120 120)⟩,⟨⟨(R u27 Z1395 27),(R Z7620 u110 110),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2764,Z3854,(R Z6755 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6762 u68 68),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z1400 27),Z7626,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2797,Z3862⟩,⟨⟨(R u91 Z546 91),(R (R Z7043 u71 71) u98 98),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1606,(R Z7819 u110 110),Z1606,Z1606⟩,(R u121 Z2981 121),(R Z4332 u100 100)⟩,⟨⟨Z883,(R Z7252 u98 98),Z883,Z883⟩,Z2217,Z3245,(R Z4680 u120 120)⟩,⟨⟨Z1148,(R Z7422 u80 80),Z1148,Z1148⟩,Z2578,Z3521,(R Z5716 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6790 u68 68) u80 80),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1469 u30 30),(R (R Z7673 u88 88) u110 110),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R (R Z2856 u103 103) u120 120),Z4072⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R (R Z7131 u71 71) u98 98) u110 110),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R (R Z1787 u33 33) u39 39),Z7846,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,Z3077,Z4416⟩,⟨⟨Z935,(R Z7279 u110 110),Z935,Z935⟩,Z2252,Z3291,Z4907⟩,⟨⟨Z1212,(R Z7472 u80 80),Z1212,Z1212⟩,Z2641,Z3591,(R (R Z6130 u71 71) u98 98)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z6826 u68 68) u88 88),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u94 Z1539 94),(R Z7750 u98 98),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R u57 Z2916 57),(R Z4152 u100 100)⟩,⟨⟨Z678,(R Z7182 u110 110),Z678,Z678⟩,(R u101 Z1899 101),(R u57 Z3118 57),Z4508⟩,⟨⟨Z1014,Z7315,Z1014,Z1014⟩,(R (R Z2352 u45 45) u48 48),Z3341,Z5057⟩,⟨⟨(R Z1329 u30 30),(R Z7528 u98 98),(R Z1329 u30 30),(R Z1329 u30 30)⟩,Z2658,Z3713,(R Z6362 u98 98)⟩⟩,⟨⟨⟨Z475,(R Z6865 u68 68),Z475,Z475⟩,⟨(R u27 Z1564 27),(R Z7767 u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u57 Z2949 57),Z4260⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z7213,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,Z2138,(R Z3183 u30 30),(R Z4580 u100 100)⟩,⟨⟨(R Z1093 u69 69),Z7380,(R Z1093 u69 69),(R Z1093 u69 69)⟩,(R u112 (R (R Z2484 u80 80) u110 110) 112),Z3441,(R Z5376 u100 100)⟩,⟨⟨(R u91 Z1382 91),(R (R Z7568 u88 88) u98 98),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R (R Z2696 u100 100) u120 120),Z3786,Z6600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6773 u68 68) u110 110),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1404 27),(R (R Z7645 u88 88) u98 98),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2804 u102 102),Z3868⟩,⟨⟨(R u91 Z557 91),(R (R Z7062 u71 71) u110 110),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1630 u30 30),Z7824,(R Z1630 u30 30),(R Z1630 u30 30)⟩,(R u57 (R u27 Z3014 27) 57),Z4364⟩,⟨⟨Z901,(R Z7256 u98 98),Z901,Z901⟩,Z2222,Z3263,(R Z4696 u120 120)⟩,⟨⟨Z1164,(R (R Z7429 u80 80) u88 88),Z1164,Z1164⟩,(R Z2588 u98 98),Z3547,(R Z5776 u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z6803 u68 68),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1499,(R (R Z7677 u88 88) u110 110),Z1499,Z1499⟩,Z2864,Z4088⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R Z7135 u71 71) u98 98),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R (R Z1814 u100 100) u103 103),Z7852,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z3094,(R Z4432 u100 100)⟩,⟨⟨(R u27 Z954 27),Z7283,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u112 Z2262 112),Z3297,Z4921⟩,⟨⟨(R Z1222 u8 8),(R (R Z7477 u80 80) u110 110),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2646,Z3615,(R Z6168 u71 71)⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R Z6843 u68 68) u98 98),(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨(R u94 Z1543 94),(R (R Z7754 u98 98) u110 110),(R u94 Z1543 94),(R u94 Z1543 94)⟩,(R u121 Z2931 121),Z4184⟩,⟨⟨(R u94 Z703 94),(R (R Z7190 u80 80) u88 88),(R u94 Z703 94),(R u94 Z703 94)⟩,(R u38 (R u37 Z1911 37) 38),(R u121 Z3138 121),Z4524⟩,⟨⟨(R Z1037 u88 88),(R (R Z7333 u88 88) u98 98),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R (R (R Z2406 u39 39) u45 45) u48 48),Z3384,(R Z5156 u100 100)⟩,⟨⟨(R u94 Z1350 94),Z7547,(R u94 Z1350 94),(R u94 Z1350 94)⟩,Z2662,Z3743,(R (R Z6454 u88 88) u98 98)⟩⟩,⟨⟨⟨Z496,(R (R Z6870 u68 68) u110 110),Z496,Z496⟩,⟨(R u27 Z1571 27),Z7778,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u57 Z2953 57),(R Z4276 u100 100)⟩,⟨⟨Z789,Z7223,Z789,Z789⟩,(R (R Z2165 u98 98) u110 110),(R u94 Z3193 94),Z4604⟩,⟨⟨Z1099,(R Z7386 u110 110),Z1099,Z1099⟩,Z2537,Z3447,(R Z5404 u120 120)⟩,⟨⟨(R u91 Z1387 91),(R Z7592 u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u101 Z2732 101),Z3823,Z6712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6777 u68 68),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z1424 91),(R (R Z7649 u88 88) u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2813,Z3880⟩,⟨⟨Z580,(R (R Z7085 u71 71) u98 98),Z580,Z580⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7835 u110 110),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 (R u91 Z3040 91) 121),Z4380⟩,⟨⟨Z922,Z7264,Z922,Z922⟩,Z2227,Z3268,(R Z4712 u120 120)⟩,⟨⟨(R (R Z1198 u71 71) u88 88),(R (R Z7448 u80 80) u98 98),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,(R Z2593 u98 98),Z3566,(R (R Z5785 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6812 u68 68) u110 110),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u94 Z1531 94),(R (R Z7735 u98 98) u110 110),(R u94 Z1531 94),(R u94 Z1531 94)⟩,Z2872,Z4112⟩,⟨⟨Z654,(R (R Z7159 u71 71) u110 110),Z654,Z654⟩,Z1827,Z3099,Z4460⟩,⟨⟨(R u91 Z980 91),Z7289,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z2313 101),(R u112 Z3306 112),Z4970⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z7494,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2650,Z3642,(R Z6210 u110 110)⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z6847 u68 68) u98 98),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u94 Z1548 94),(R (R Z7758 u98 98) u110 110),(R u94 Z1548 94),(R u94 Z1548 94)⟩,(R u121 Z2939 121),Z4212⟩,⟨⟨Z726,(R (R Z7196 u80 80) u110 110),Z726,Z726⟩,(R u121 Z2096 121),Z3155,Z4544⟩,⟨⟨Z1042,(R Z7355 u98 98),Z1042,Z1042⟩,(R u112 Z2415 112),Z3390,Z5202⟩,⟨⟨(R u27 Z1364 27),(R Z7554 u110 110),(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2666,Z3754,(R Z6536 u98 98)⟩⟩,⟨⟨⟨Z507,(R Z6874 u68 68),Z507,Z507⟩,⟨(R u91 Z1585 91),(R Z7784 u110 110),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2973 121),Z4296⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R Z7229 u88 88),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,(R (R Z2169 u98 98) u110 110),(R Z3205 u110 110),Z4620⟩,⟨⟨Z1128,Z7390,Z1128,Z1128⟩,Z2557,Z3471,(R Z5427 u120 120)⟩,⟨⟨(R u91 Z1391 91),(R Z7596 u98 98),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u101 Z2742 101),Z3829,(R (R Z6749 u68 68) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z6783 u68 68) u80 80) u98 98),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z1428 91),(R Z7656 u88 88),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R (R Z2830 u39 39) u53 53),Z3885⟩,⟨⟨Z595,(R (R (R Z7108 u71 71) u88 88) u98 98),Z595,Z595⟩,⟨(R u38 Z1729 38),(R Z7840 u110 110),(R u38 Z1729 38),(R u38 Z1729 38)⟩,Z3073,Z4400⟩,⟨⟨Z931,Z7275,Z931,Z931⟩,Z2238,Z3275,Z4728⟩,⟨⟨Z1205,(R (R Z7452 u80 80) u98 98),Z1205,Z1205⟩,Z2619,Z3572,(R (R Z5990 u68 68) u98 98)⟩⟩,⟨⟨⟨Z161,(R Z6817 u68 68),Z161,Z161⟩,⟨(R u94 Z1535 94),(R Z7739 u98 98),(R u94 Z1535 94),(R u94 Z1535 94)⟩,Z2881,Z4128⟩,⟨⟨(R Z670 u69 69),(R Z7176 u88 88),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1834,Z3103,(R Z4476 u100 100)⟩,⟨⟨Z1005,(R (R Z7297 u80 80) u98 98),Z1005,Z1005⟩,(R u101 Z2322 101),Z3321,(R (R Z5017 u100 100) u120 120)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z7524 u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2654,Z3656,(R Z6314 u80 80)⟩⟩,⟨⟨⟨Z460,(R Z6852 u68 68),Z460,Z460⟩,⟨(R u27 Z1554 27),(R Z7762 u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2945 121),(R Z4240 u120 120)⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R Z7203 u88 88),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,Z2128,Z3179,(R Z4560 u100 100)⟩,⟨⟨(R (R Z1066 u5 5) u53 53),(R Z7359 u98 98),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,(R u112 (R u104 Z2466 104) 112),Z3420,(R Z5276 u100 100)⟩,⟨⟨(R u91 Z1378 91),Z7559,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2677,Z3775,(R Z6554 u98 98)⟩⟩,⟨⟨⟨(R u27 Z522 27),(R Z6880 u68 68),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1592 91),Z7790,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2977 121),Z4312⟩,⟨⟨(R u65 Z866 65),(R Z7236 u88 88),(R u65 Z866 65),(R u65 Z866 65)⟩,Z2194,Z3234,Z4640⟩,⟨⟨(R u94 (R u70 Z1138 70) 94),(R (R Z7405 u80 80) u110 110),(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,Z2564,Z3509,(R Z5550 u100 100)⟩,⟨⟨(R u27 Z1396 27),(R Z7621 u110 110),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2766,Z3858,(R Z6757 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6763 u68 68),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z1401 27),Z7630,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R (R Z2800 u102 102) u120 120),Z3863⟩,⟨⟨(R u91 Z548 91),(R (R Z7047 u71 71) u110 110),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1626,(R Z7820 u110 110),Z1626,Z1626⟩,(R u121 Z2982 121),Z4348⟩,⟨⟨Z894,(R Z7253 u98 98),Z894,Z894⟩,Z2219,Z3258,Z4684⟩,⟨⟨Z1151,(R (R (R Z7424 u80 80) u88 88) u98 98),Z1151,Z1151⟩,Z2580,Z3524,(R Z5760 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6799 u68 68),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1470 u30 30),(R (R Z7674 u88 88) u110 110),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2857 u103 103) u120 120),Z4076⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R (R Z7132 u71 71) u98 98),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R (R Z1788 u33 33) u39 39),Z7847,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z3089,Z4420⟩,⟨⟨Z936,(R Z7280 u110 110),Z936,Z936⟩,(R u112 Z2255 112),(R u112 Z3293 112),Z4910⟩,⟨⟨Z1214,(R (R Z7474 u80 80) u110 110),Z1214,Z1214⟩,Z2642,Z3593,(R (R Z6132 u71 71) u98 98)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z6839 u68 68) u98 98),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u94 Z1540 94),(R Z7751 u98 98),(R u94 Z1540 94),(R u94 Z1540 94)⟩,(R u57 Z2920 57),Z4156⟩,⟨⟨Z684,Z7184,Z684,Z684⟩,(R u101 Z1901 101),(R u121 Z3132 121),Z4512⟩,⟨⟨Z1019,Z7318,Z1019,Z1019⟩,Z2382,Z3351,Z5059⟩,⟨⟨(R Z1330 u30 30),(R Z7530 u98 98),(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2659,Z3716,(R Z6364 u98 98)⟩⟩,⟨⟨⟨Z478,(R Z6866 u68 68),Z478,Z478⟩,⟨(R u27 Z1565 27),(R Z7768 u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u57 Z2950 57),Z4264⟩,⟨⟨Z778,Z7214,Z778,Z778⟩,Z2140,(R Z3184 u30 30),(R Z4584 u100 100)⟩,⟨⟨(R Z1094 u69 69),Z7381,(R Z1094 u69 69),(R Z1094 u69 69)⟩,(R u57 Z2490 57),Z3443,(R (R Z5378 u100 100) u120 120)⟩,⟨⟨(R u91 Z1383 91),(R Z7571 u88 88),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R (R Z2698 u100 100) u120 120),Z3789,(R Z6630 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6774 u68 68),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1421 91),(R (R (R Z7646 u88 88) u98 98) u110 110),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2805 u102 102) u120 120),Z3874⟩,⟨⟨Z565,(R (R (R Z7072 u71 71) u80 80) u98 98),Z565,Z565⟩,⟨(R Z1632 u30 30),Z7827,(R Z1632 u30 30),(R Z1632 u30 30)⟩,(R u57 (R u27 Z3015 27) 57),Z4368⟩,⟨⟨Z904,Z7258,Z904,Z904⟩,Z2223,Z3264,Z4700⟩,⟨⟨(R (R Z1195 u71 71) u88 88),(R (R Z7444 u80 80) u98 98),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,(R Z2590 u98 98),Z3550,(R Z5778 u100 100)⟩⟩,⟨⟨⟨Z88,(R Z6805 u68 68),Z88,Z88⟩,⟨(R u94 Z1527 94),(R Z7679 u88 88),(R u94 Z1527 94),(R u94 Z1527 94)⟩,Z2866,Z4092⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R (R Z7136 u71 71) u98 98),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,Z1820,Z3095,Z4436⟩,⟨⟨(R u91 Z967 91),Z7284,(R u91 Z967 91),(R u91 Z967 91)⟩,Z2265,(R u112 Z3300 112),Z4928⟩,⟨⟨(R Z1224 u8 8),(R (R Z7478 u80 80) u110 110),(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z2647,Z3616,(R Z6174 u80 80)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z6844 u68 68) u98 98),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u94 Z1544 94),(R (R Z7755 u98 98) u110 110),(R u94 Z1544 94),(R u94 Z1544 94)⟩,(R u121 Z2932 121),Z4188⟩,⟨⟨(R u94 (R u70 Z705 70) 94),(R (R Z7192 u80 80) u98 98),(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,(R u38 (R u37 Z1913 37) 38),(R u121 Z3142 121),Z4532⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z7336 u88 88),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,(R (R Z2407 u39 39) u48 48),Z3385,Z5193⟩,⟨⟨(R u94 Z1351 94),Z7549,(R u94 Z1351 94),(R u94 Z1351 94)⟩,Z2663,Z3749,(R (R Z6456 u88 88) u98 98)⟩⟩,⟨⟨⟨Z499,(R (R Z6871 u68 68) u110 110),Z499,Z499⟩,⟨(R u27 Z1572 27),Z7779,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u57 Z2954 57),Z4280⟩,⟨⟨(R Z798 u8 8),Z7225,(R Z798 u8 8),(R Z798 u8 8)⟩,(R Z2166 u110 110),(R u94 Z3197 94),(R Z4608 u120 120)⟩,⟨⟨Z1102,(R Z7387 u110 110),Z1102,Z1102⟩,Z2541,Z3454,Z5405⟩,⟨⟨(R u91 Z1388 91),(R Z7593 u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u101 Z2734 101),Z3824,(R (R (R Z6738 u68 68) u71 71) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6778 u68 68),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1425 91),(R (R Z7650 u88 88) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2815,Z3881⟩,⟨⟨Z583,(R (R Z7089 u71 71) u110 110),Z583,Z583⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7836 u110 110),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4384 u100 100)⟩,⟨⟨Z924,(R Z7272 u110 110),Z924,Z924⟩,Z2231,Z3269,(R Z4716 u120 120)⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R (R Z7449 u80 80) u98 98),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,Z2594,Z3568,(R Z5788 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6813 u68 68),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 Z1532 94),(R Z7736 u98 98),(R u94 Z1532 94),(R u94 Z1532 94)⟩,Z2874,Z4116⟩,⟨⟨(R Z665 u69 69),(R (R Z7160 u71 71) u110 110),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1828,Z3100,Z4464⟩,⟨⟨Z989,Z7290,Z989,Z989⟩,(R u101 Z2316 101),(R u112 Z3309 112),(R Z4975 u120 120)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7502 u88 88) u98 98),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2651,Z3645,Z6218⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z6849 u68 68),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1549 94),(R Z7759 u98 98),(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R u121 Z2940 121),(R Z4216 u100 100)⟩,⟨⟨Z728,(R Z7198 u80 80),Z728,Z728⟩,(R u121 Z2102 121),Z3158,Z4548⟩,⟨⟨Z1044,(R (R Z7356 u98 98) u110 110),Z1044,Z1044⟩,(R u112 Z2418 112),Z3412,(R Z5204 u120 120)⟩,⟨⟨(R u27 Z1371 27),(R Z7555 u110 110),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2667,Z3756,(R Z6542 u98 98)⟩⟩,⟨⟨⟨Z509,(R Z6875 u68 68),Z509,Z509⟩,⟨(R u91 Z1586 91),(R Z7786 u110 110),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2974 121),(R Z4300 u120 120)⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R Z7231 u88 88),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,Z2170,Z3211,Z4628⟩,⟨⟨(R u94 (R u70 Z1129 70) 94),Z7391,(R u94 (R u70 Z1129 70) 94),(R u94 (R u70 Z1129 70) 94)⟩,Z2560,Z3472,(R Z5472 u100 100)⟩,⟨⟨(R u91 Z1393 91),Z7604,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2748,Z3830,(R (R Z6752 u68 68) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6784 u68 68) u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z1429 91),(R (R Z7667 u88 88) u110 110),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2850,Z4052⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R (R Z7112 u71 71) u88 88) u110 110),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1765,(R Z7841 u110 110),Z1765,Z1765⟩,Z3074,Z4404⟩,⟨⟨Z932,Z7276,Z932,Z932⟩,Z2239,Z3277,Z4732⟩,⟨⟨Z1206,(R (R Z7455 u80 80) u110 110),Z1206,Z1206⟩,Z2626,Z3577,(R (R Z5992 u68 68) u98 98)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z6819 u68 68) u88 88) u98 98),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u94 Z1536 94),(R Z7740 u98 98),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R Z2884 u40 40),Z4136⟩,⟨⟨Z671,(R Z7178 u98 98),Z671,Z671⟩,Z1838,Z3105,Z4480⟩,⟨⟨Z1008,(R (R Z7301 u80 80) u110 110),Z1008,Z1008⟩,(R Z2325 u110 110),Z3326,(R Z5020 u100 100)⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7525 u98 98) u110 110),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2655,Z3708,(R Z6322 u80 80)⟩⟩,⟨⟨⟨Z462,(R Z6854 u68 68),Z462,Z462⟩,⟨(R u27 Z1558 27),(R Z7763 u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2946,Z4244⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R Z7205 u98 98),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,Z2130,(R Z3180 u30 30),(R Z4568 u100 100)⟩,⟨⟨Z1070,(R Z7360 u98 98),Z1070,Z1070⟩,(R u112 Z2467 112),Z3432,(R Z5330 u100 100)⟩,⟨⟨(R u91 Z1379 91),Z7560,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2682,Z3776,(R Z6556 u98 98)⟩⟩,⟨⟨⟨(R u27 Z531 27),(R Z6881 u68 68),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1596 91),Z7791,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2978 121),Z4316⟩,⟨⟨(R u65 Z868 65),(R Z7248 u98 98),(R u65 Z868 65),(R u65 Z868 65)⟩,Z2195,Z3239,Z4644⟩,⟨⟨(R u94 Z1139 94),(R (R Z7413 u80 80) u98 98),(R u94 Z1139 94),(R u94 Z1139 94)⟩,Z2567,Z3512,(R Z5583 u120 120)⟩,⟨⟨(R u27 Z1397 27),Z7623,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2768,Z3859,(R (R Z6758 u68 68) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R Z6767 u68 68) u88 88),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u27 Z1402 27),Z7631,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R (R Z2802 u102 102) u120 120),Z3864⟩,⟨⟨(R u91 Z554 91),(R Z7052 u71 71),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1628 u30 30),(R Z7821 u110 110),(R Z1628 u30 30),(R Z1628 u30 30)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4356 u120 120)⟩,⟨⟨Z896,(R Z7254 u98 98),Z896,Z896⟩,Z2220,Z3259,Z4688⟩,⟨⟨Z1152,(R (R Z7427 u80 80) u88 88),Z1152,Z1152⟩,Z2582,Z3525,(R Z5767 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6800 u68 68) u110 110),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 Z1481 94),(R (R Z7675 u88 88) u110 110),(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R Z2858 u103 103),Z4080⟩,⟨⟨Z618,(R (R Z7133 u71 71) u98 98),Z618,Z618⟩,⟨(R (R Z1812 u100 100) u103 103),Z7848,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,Z3090,Z4424⟩,⟨⟨(R u27 Z941 27),(R Z7281 u110 110),(R u27 Z941 27),(R u27 Z941 27)⟩,Z2259,Z3294,Z4912⟩,⟨⟨Z1216,(R (R Z7475 u80 80) u110 110),Z1216,Z1216⟩,Z2644,Z3613,(R (R Z6146 u71 71) u110 110)⟩⟩,⟨⟨⟨(R u72 (R u70 Z284 70) 72),(R (R Z6841 u68 68) u98 98),(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,⟨(R u94 Z1541 94),(R Z7752 u98 98),(R u94 Z1541 94),(R u94 Z1541 94)⟩,(R u57 Z2923 57),(R Z4176 u120 120)⟩,⟨⟨(R (R Z696 u6 6) u30 30),Z7186,(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R u121 Z3136 121),(R Z4516 u100 100)⟩,⟨⟨Z1030,(R Z7322 u98 98),Z1030,Z1030⟩,Z2401,Z3353,(R Z5069 u120 120)⟩,⟨⟨Z1331,Z7538,Z1331,Z1331⟩,Z2660,Z3721,Z6398⟩⟩,⟨⟨⟨Z481,(R Z6867 u68 68),Z481,Z481⟩,⟨(R u27 Z1566 27),(R Z7776 u110 110),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u57 Z2951 57),Z4268⟩,⟨⟨Z780,Z7220,Z780,Z780⟩,Z2141,Z3186,(R Z4588 u100 100)⟩,⟨⟨Z1095,(R Z7383 u110 110),Z1095,Z1095⟩,(R u121 Z2516 121),Z3445,(R Z5379 u100 100)⟩,⟨⟨(R u91 Z1384 91),(R (R Z7572 u88 88) u110 110),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R (R Z2699 u100 100) u120 120),Z3799,(R Z6654 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6775 u68 68),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1422 91),(R (R Z7647 u88 88) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2806,Z3875⟩,⟨⟨Z576,(R (R (R Z7076 u71 71) u80 80) u110 110),Z576,Z576⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z7833 u110 110),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u121 (R u91 Z3029 91) 121),Z4372⟩,⟨⟨Z906,(R Z7259 u110 110),Z906,Z906⟩,Z2225,Z3265,Z4704⟩,⟨⟨(R Z1196 u88 88),(R (R Z7446 u80 80) u98 98),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R Z2591 u98 98),Z3563,(R Z5782 u100 100)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6806 u68 68) u88 88),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u94 Z1528 94),(R Z7683 u88 88),(R u94 Z1528 94),(R u94 Z1528 94)⟩,Z2868,Z4100⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R (R Z7139 u71 71) u110 110),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,Z1821,Z3096,Z4448⟩,⟨⟨(R u91 Z971 91),Z7285,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u112 Z2268 112),(R u112 Z3302 112),Z4952⟩,⟨⟨(R Z1225 u8 8),(R Z7483 u80 80),(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2648,Z3617,(R Z6194 u98 98)⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z6845 u68 68) u98 98),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u94 Z1545 94),(R (R Z7756 u98 98) u110 110),(R u94 Z1545 94),(R u94 Z1545 94)⟩,(R u121 Z2933 121),Z4196⟩,⟨⟨(R u94 (R u70 Z714 70) 94),(R Z7193 u80 80),(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,(R u57 Z2067 57),(R u121 Z3143 121),Z4536⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R (R Z7337 u88 88) u110 110),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,(R u112 Z2411 112),Z3386,Z5194⟩,⟨⟨Z1357,(R Z7552 u110 110),Z1357,Z1357⟩,Z2664,Z3750,(R (R Z6470 u88 88) u110 110)⟩⟩,⟨⟨⟨Z501,(R (R Z6872 u68 68) u110 110),Z501,Z501⟩,⟨(R u91 Z1580 91),Z7780,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u57 Z2955 57),Z4284⟩,⟨⟨(R (R Z799 u8 8) u48 48),Z7226,(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,(R Z2167 u98 98),(R u94 Z3199 94),Z4612⟩,⟨⟨Z1108,Z7388,Z1108,Z1108⟩,Z2553,Z3469,(R Z5412 u120 120)⟩,⟨⟨(R u91 Z1389 91),(R Z7594 u98 98),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u101 Z2736 101),Z3825,(R (R (R Z6742 u68 68) u71 71) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6780 u68 68) u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1426 91),(R (R Z7651 u88 88) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2824,Z3882⟩,⟨⟨Z588,(R (R Z7097 u71 71) u98 98),Z588,Z588⟩,⟨(R u38 Z1723 38),(R Z7837 u110 110),(R u38 Z1723 38),(R u38 Z1723 38)⟩,Z3052,Z4388⟩,⟨⟨Z927,Z7273,Z927,Z927⟩,Z2232,Z3271,(R Z4720 u120 120)⟩,⟨⟨Z1202,(R (R Z7450 u80 80) u98 98),Z1202,Z1202⟩,Z2600,Z3569,(R Z5857 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6815 u68 68),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1533 94),(R Z7737 u98 98),(R u94 Z1533 94),(R u94 Z1533 94)⟩,Z2877,Z4120⟩,⟨⟨(R Z666 u69 69),(R (R Z7161 u71 71) u110 110),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1832,Z3101,Z4468⟩,⟨⟨Z1001,Z7291,Z1001,Z1001⟩,(R u101 Z2317 101),(R Z3312 u120 120),(R Z5008 u120 120)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7506 u88 88) u110 110),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2652,Z3647,(R (R Z6310 u80 80) u98 98)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z6850 u68 68) u110 110),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1552 94),(R Z7760 u98 98),(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R u121 Z2942 121),Z4220⟩,⟨⟨Z733,(R Z7200 u80 80),Z733,Z733⟩,(R u121 Z2106 121),Z3166,Z4552⟩,⟨⟨(R Z1063 u5 5),(R Z7357 u98 98),(R Z1063 u5 5),(R Z1063 u5 5)⟩,Z2420,Z3413,Z5208⟩,⟨⟨(R u27 Z1374 27),(R Z7556 u110 110),(R u27 Z1374 27),(R u27 Z1374 27)⟩,Z2670,Z3757,(R Z6544 u98 98)⟩⟩,⟨⟨⟨Z510,(R Z6876 u68 68),Z510,Z510⟩,⟨(R u91 Z1590 91),Z7787,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2975 121),Z4304⟩,⟨⟨(R u1 Z836 1),(R (R Z7232 u88 88) u110 110),(R u1 Z836 1),(R u1 Z836 1)⟩,Z2175,Z3219,Z4632⟩,⟨⟨(R u94 Z1130 94),Z7395,(R u94 Z1130 94),(R u94 Z1130 94)⟩,Z2562,Z3491,(R Z5538 u120 120)⟩,⟨⟨Z1394,Z7615,Z1394,Z1394⟩,Z2753,Z3832,(R (R Z6754 u68 68) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6786 u68 68) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1430 91),(R Z7668 u88 88),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R Z2853 u103 103) u120 120),Z4060⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R (R Z7128 u71 71) u98 98),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨Z1773,(R Z7842 u110 110),Z1773,Z1773⟩,Z3075,(R Z4408 u120 120)⟩,⟨⟨Z933,Z7277,Z933,Z933⟩,Z2243,Z3279,Z4904⟩,⟨⟨Z1208,(R (R Z7468 u80 80) u110 110),Z1208,Z1208⟩,Z2636,Z3578,(R (R Z6006 u68 68) u110 110)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z6822 u68 68) u88 88),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u94 Z1537 94),(R (R Z7748 u98 98) u110 110),(R u94 Z1537 94),(R u94 Z1537 94)⟩,(R Z2885 u40 40),Z4140⟩,⟨⟨Z672,Z7179,Z672,Z672⟩,(R Z1844 u40 40),(R u57 Z3106 57),(R Z4500 u120 120)⟩,⟨⟨Z1011,(R Z7310 u98 98),Z1011,Z1011⟩,(R u38 Z2346 38),Z3337,(R Z5025 u120 120)⟩,⟨⟨Z1307,(R Z7526 u98 98),Z1307,Z1307⟩,Z2656,Z3710,(R (R Z6326 u80 80) u110 110)⟩⟩,⟨⟨⟨Z471,(R Z6855 u68 68),Z471,Z471⟩,⟨(R u27 Z1559 27),(R Z7765 u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u57 Z2947 57),Z4248⟩,⟨⟨(R Z773 u80 80),Z7208,(R Z773 u80 80),(R Z773 u80 80)⟩,Z2132,(R Z3181 u30 30),(R Z4572 u100 100)⟩,⟨⟨(R Z1091 u69 69),(R Z7361 u98 98),(R Z1091 u69 69),(R Z1091 u69 69)⟩,(R u112 (R u104 Z2469 104) 112),Z3433,Z5341⟩,⟨⟨(R u91 Z1380 91),Z7564,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2688,Z3780,(R Z6562 u98 98)⟩⟩,⟨⟨⟨(R u91 Z541 91),(R Z6882 u68 68),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1597 91),Z7793,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2979 121),Z4320⟩,⟨⟨(R u65 Z875 65),(R Z7250 u98 98),(R u65 Z875 65),(R u65 Z875 65)⟩,Z2198,Z3240,Z4648⟩,⟨⟨(R u70 Z1140 70),(R (R Z7417 u80 80) u110 110),(R u70 Z1140 70),(R u70 Z1140 70)⟩,Z2568,Z3517,(R Z5616 u100 100)⟩,⟨⟨(R u27 Z1398 27),Z7624,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2771,Z3860,(R Z6759 u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17988 ok17988)
