import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s12400 : Store4 := (node (node (node (node (node (lf 155653) (lf 141300197695665) (lf 1153060609606910172) (lf 130856782774366)) (node (lf 7822230220957885309060) (lf 7584096337) (lf 3195245) (lf 8191246178216592326704)) (node (lf 2214846489) (lf 53332690051105) (lf 9298167929425630068808) (lf 2214846489)) (node (lf 131404458745999) (lf 1117020816129425608) (lf 122056126218266) (lf 131404458745999))) (node (node (lf 11074117765) (lf 1630279) (lf 2105473) (lf 8117261023746805940236)) (node (lf 86871888846994) (lf 14967038151) (lf 1134992876326060043) (lf 8781695128555888640080)) (node (lf 125906229469349) (lf 141302345375905) (lf 1144050653250650224) (lf 125906229469349)) (node (lf 1515671) (lf 110620845065368920025317422) (lf 127554355527716) (lf 1515671))) (node (node (lf 11611119757) (lf 15638012103) (lf 3326235) (lf 8117288046444081840142)) (node (lf 51129505521677) (lf 1117015867118911640) (lf 7379472340983537303592) (lf 51129505521677)) (node (lf 101716705222821) (lf 128108474179749) (lf 130851279847436) (lf 101716705222821)) (node (lf 137451705688218) (lf 62129722695761) (lf 114361021104176) (lf 137451705688218))) (node (node (lf 5436219425) (lf 1941725) (lf 3178833) (lf 8560280126788628873242)) (node (lf 86441664234464075638292494) (lf 12839492372788973043740) (lf 7084387488397454164012) (lf 86441664234464075638292494)) (node (lf 59926403915789) (lf 66528037642343) (lf 84672327663636) (lf 59926403915789)) (node (lf 17114341567) (lf 16980549861) (lf 129755660517446) (lf 17114341567)))) (node (node (node (lf 1204357) (lf 1153027620231119024) (lf 70927023726687) (lf 140753058660456)) (node (lf 1253401) (lf 117661972979858) (lf 3162479) (lf 8781695110963702595632)) (node (lf 88521357631641) (lf 70925010313249) (lf 1035937872975020104) (lf 88521357631641)) (node (lf 106114751783081) (lf 7449976939) (lf 96767761055776) (lf 106114751783081))) (node (node (lf 10134610055) (lf 126458200129735) (lf 1157563659344150720) (lf 8781370831999322030092)) (node (lf 1286173) (lf 16711868629) (lf 9298023787849274884120) (lf 1286173)) (node (lf 8412526037914533249156) (lf 1876069) (lf 84671790792716) (lf 8412526037914533249156)) (node (lf 8120639513) (lf 17047609574) (lf 1441840) (lf 8120639513))) (node (node (lf 10604372102) (lf 745551) (lf 3178821) (lf 9445723835731228196878)) (node (lf 6241361941) (lf 8255168603) (lf 8412616109902717845544) (lf 6241361941)) (node (lf 1044931881915957412) (lf 9003074085041038983332) (lf 87970459942926) (lf 1044931881915957412)) (node (lf 3959857197) (lf 62129722499121) (lf 129754184122416) (lf 3959857197))) (node (node (lf 14161191059) (lf 6376005711) (lf 3293521) (lf 96768029491236)) (node (lf 122606352326811) (lf 105785658228184424664186958) (lf 954857686519414828) (lf 122606352326811)) (node (lf 96768634421388) (lf 66527500754985) (lf 120956211920916) (lf 96768634421388)) (node (lf 12819226783) (lf 17249018041) (lf 122059750096976) (lf 12819226783)))) (node (node (node (lf 1335443) (lf 581699) (lf 141304358887615) (lf 5903597691702104670220)) (node (lf 101715631349909) (lf 14295916741) (lf 3359091) (lf 8781587036667273412678)) (node (lf 864779649745649816) (lf 15101321377) (lf 1144030862041284692) (lf 864779649745649816)) (node (lf 105564995961000) (lf 13429788193594314408036) (lf 129753110380576) (lf 105564995961000))) (node (node (lf 13356032135) (lf 1646665) (lf 3195149) (lf 8191345237617185357836)) (node (lf 1946378261) (lf 16711868617) (lf 954848890426392604) (lf 1946378261)) (node (lf 15503532199) (lf 64328745918533) (lf 96766418878476) (lf 15503532199)) (node (lf 16711622837) (lf 70926084202605) (lf 1802332) (lf 16711622837))) (node (node (lf 2214715405) (lf 12175328519692063621130) (lf 3293509) (lf 8781587009179482718228)) (node (lf 121506840682651) (lf 51133398294557) (lf 1026913081534218280) (lf 121506840682651)) (node (lf 1417261) (lf 131407277777063) (lf 108861181181966) (lf 1417261)) (node (lf 8389140533) (lf 70926083956785) (lf 114362363281476) (lf 8389140533))) (node (node (lf 83418980732527781374738436) (lf 7449731143) (lf 3277149) (lf 129754184122416)) (node (lf 122606352326799) (lf 139653010940118) (lf 7084387492795500675124) (lf 122606352326799)) (node (lf 1062946280693858444) (lf 62129454227497) (lf 130851816718356) (lf 1062946280693858444)) (node (lf 1581121) (lf 17114833147) (lf 140751448047696) (lf 1581121)))) (node (node (node (lf 4630618117) (lf 11953868501719538221060) (lf 1153061709118554302) (lf 9445372553860781031436)) (node (lf 85232590831888008332066826) (lf 14295802005) (lf 3219847) (lf 9445723872015111913552)) (node (lf 1008911880453062808) (lf 15101304993) (lf 1144037459111051360) (lf 1008911880453062808)) (node (lf 101716973625493) (lf 13429788193594314358828) (lf 96768029491236) (lf 101716973625493))) (node (node (lf 221195) (lf 57729796874309) (lf 3326221) (lf 9445732841830971326476)) (node (lf 6241361947) (lf 15101141145) (lf 6346436652957855711262) (lf 6241361947)) (node (lf 57727649128485) (lf 125909316706469) (lf 120955675049996) (lf 57727649128485)) (node (lf 12416524441) (lf 62129856913489) (lf 1949806) (lf 12416524441))) (node (node (lf 5436219407) (lf 1712269) (lf 3162443) (lf 127553684439066)) (node (lf 990879889489084556) (lf 68725987057693) (lf 1116985074618597416) (lf 990879889489084556)) (node (lf 7315267629) (lf 1071984270166999206) (lf 127552879132686) (lf 7315267629)) (node (lf 1564735) (lf 2056419) (lf 114362497499206) (lf 1564735))) (node (node (lf 7822122132367603810436) (lf 1712209) (lf 3277151) (lf 127558113624156)) (node (lf 122606218076303) (lf 139652943757470) (lf 1008908578629353530) (lf 122606218076303)) (node (lf 105015240155279) (lf 66528037642313) (lf 96767358402586) (lf 105015240155279)) (node (lf 106115691323553) (lf 70926889492573) (lf 130856648556636) (lf 106115691323553))))) (node (node (node (node (lf 548869) (lf 141300197695649) (lf 1139548161054703836) (lf 140752387571806)) (node (lf 2080579607) (lf 12396716473473078771784) (lf 3244397) (lf 8560226095687728234544)) (node (lf 4362346527) (lf 70925010329681) (lf 1026930673720262728) (lf 4362346527)) (node (lf 1071961176731410598) (lf 1117020816129425576) (lf 127553684439066) (lf 1071961176731410598))) (node (node (lf 11074183301) (lf 98531217821735768226848834) (lf 116061638510497148122693696) (lf 8191048000041778364428)) (node (lf 102265185861787) (lf 14967038103) (lf 9297870665461944008728) (lf 8560289170271767347292)) (node (lf 6641602578041397330052) (lf 9445746397716005126304) (lf 1144052852273938544) (lf 6641602578041397330052)) (node (lf 1564839) (lf 110621361578709332567638062) (lf 129753378816036) (lf 1564839))) (node (node (lf 94568470126724) (lf 15638012101) (lf 3359007) (lf 8191075022739054264334)) (node (lf 6241394717) (lf 6376104027) (lf 8264916056523206393896) (lf 6241394717)) (node (lf 128104984289445) (lf 134705543946405) (lf 140746884644876) (lf 128104984289445)) (node (lf 4362559541) (lf 62129722695729) (lf 120958090969136) (lf 4362559541))) (node (node (lf 1204243) (lf 1810573) (lf 3211601) (lf 8191345248612301635616)) (node (lf 86441664369572614550765582) (lf 12839492374438441811996) (lf 9297996777246626889772) (lf 86441664369572614550765582)) (node (lf 7315234829) (lf 62129454243913) (lf 1212436) (lf 7315234829)) (node (lf 12819325103) (lf 1693419988130267192) (lf 130855172161606) (lf 12819325103)))) (node (node (node (lf 1335429) (lf 1153027620231053472) (lf 14093889002892771967038) (lf 130857722298476)) (node (lf 1261038683667218452) (lf 1744981) (lf 3260783) (lf 8560226106682844512324)) (node (lf 106113677910173) (lf 12987084341976450695200) (lf 9150620998433449492552) (lf 106113677910173)) (node (lf 864788446912544936) (lf 8255299691) (lf 114359947362336) (lf 864788446912544936))) (node (node (lf 11208351879) (lf 117661167575174) (lf 3514795) (lf 96766418878476)) (node (lf 18143888236557) (lf 15101255881) (lf 1143997876692451352) (lf 18143888236557)) (node (lf 8412526040113556504708) (lf 59930162520133) (lf 87970325725196) (lf 8412526040113556504708)) (node (lf 12953526453) (lf 16040902830) (lf 1605700) (lf 12953526453))) (node (node (lf 11678113926) (lf 876623) (lf 3195205) (lf 8781650056275731136526)) (node (lf 6241361933) (lf 6376087579) (lf 8486403086197690269736) (lf 6241361933)) (node (lf 1044936279962468516) (lf 1892455) (lf 1163278) (lf 1044936279962468516)) (node (lf 8389091381) (lf 70926084153425) (lf 130853695766576) (lf 8389091381))) (node (node (lf 10403111059) (lf 7449747535) (lf 3375445) (lf 114360215797796)) (node (lf 88521357582479) (lf 105784551419033653416149022) (lf 1008900882047959084) (lf 88521357582479)) (node (lf 1062946280693858444) (lf 57731273269289) (lf 122055723565076) (lf 1062946280693858444)) (node (lf 17114325167) (lf 16712016057) (lf 127557308317776) (lf 17114325167)))) (node (node (node (lf 89070240841860) (lf 1613893) (lf 140204578824415) (lf 8117206980551277395980)) (node (lf 10805780629) (lf 14295916693) (lf 3252619) (lf 8781650087062056714310)) (node (lf 1008894837821505688) (lf 141302345490641) (lf 1144031961552912470) (lf 1008894837821505688)) (node (lf 105564995944616) (lf 13429734148749317144620) (lf 130852622024736) (lf 105564995944616))) (node (node (lf 891803995751956615) (lf 44535120453701) (lf 3244301) (lf 8781641047976964751372)) (node (lf 51129237069845) (lf 14430052505) (lf 1008892085954936860) (lf 51129237069845)) (node (lf 11745419427) (lf 59930162274341) (lf 107761535320076) (lf 11745419427)) (node (lf 12953526441) (lf 62129856946257) (lf 1818718) (lf 12953526441))) (node (node (lf 3288457229) (lf 1712325) (lf 3342661) (lf 9445777882225291624468)) (node (lf 86322065875085) (lf 68725718605853) (lf 9150611973642008690728) (lf 86322065875085)) (node (lf 3288703013) (lf 128108608413863) (lf 114358739402766) (lf 3288703013)) (node (lf 8389140525) (lf 1666398940121808978) (lf 122058944790596) (lf 8389140525))) (node (node (lf 83418980840616371454885892) (lf 5302181903) (lf 3293533) (lf 127556637229126)) (node (lf 122608365609119) (lf 123160269340830) (lf 9297996781644673400884) (lf 122608365609119)) (node (lf 1433647) (lf 66527500738633) (lf 87971265249306) (lf 1433647)) (node (lf 4362477601) (lf 16980598971) (lf 122060555403356) (lf 4362477601)))) (node (node (node (lf 4630683653) (lf 11953940559313576148996) (lf 1153061709118423230) (lf 5682263784414951669772)) (node (lf 85232590957988797898440714) (lf 1761367) (lf 3359103) (lf 8781650092559614853200)) (node (lf 15235063971) (lf 17248821457) (lf 1117018059967430756) (lf 15235063971)) (node (lf 134152768102564) (lf 16980484269) (lf 114360215797796) (lf 134152768102564))) (node (node (lf 1155085) (lf 13490512069) (lf 3277077) (lf 8117234003248553295886)) (node (lf 18143888187405) (lf 1008923978503880856) (lf 9298023791147809767454) (lf 18143888187405)) (node (lf 97318121824421) (lf 130307766132901) (lf 122055186694156) (lf 97318121824421)) (node (lf 16711622825) (lf 70926084202577) (lf 2097280) (lf 16711622825))) (node (node (lf 3288604685) (lf 1810629) (lf 3195211) (lf 8781587012478017601562)) (node (lf 990878240020267148) (lf 12839492374438441861204) (lf 6862999537914772619308) (lf 990878240020267148)) (node (lf 59926672416781) (lf 1044962122311188646) (lf 129751902421006) (lf 59926672416781)) (node (lf 4228341791) (lf 137455329886418) (lf 120959567364166) (lf 4228341791))) (node (node (lf 7822230220957885309074) (lf 7583965263) (lf 3318163) (lf 127558247841886)) (node (lf 122606218043535) (lf 1843297) (lf 8265042170506912530496) (lf 122606218043535)) (node (lf 131404458762415) (lf 66528037642281) (lf 108861986488346) (lf 131404458762415)) (node (lf 141300197744817) (lf 8658067565) (lf 140752253354076) (lf 141300197744817))))) (node (node (node (node (lf 548883) (lf 141300197630113) (lf 1153060609204256988) (lf 129757942218856)) (node (lf 5838675991) (lf 15034097864) (lf 3260781) (lf 8707800048277673082928)) (node (lf 4362346521) (lf 70925010313297) (lf 9150611991234194735176) (lf 4362346521)) (node (lf 1450033) (lf 1117020816129196200) (lf 90170691190816) (lf 1450033))) (node (node (lf 13221666949) (lf 98530627489893313900199942) (lf 1157564759124213952) (lf 8117288045344570212364)) (node (lf 102265051635858) (lf 14430036119) (lf 6346436649659320827928) (lf 9445777921807710224476)) (node (lf 8412526040113757855906) (lf 15504023779) (lf 78074720927756) (lf 8412526040113757855906)) (node (lf 1368215) (lf 110621361578709332299202606) (lf 130852890460196) (lf 1368215))) (node (node (lf 1171471) (lf 15638077641) (lf 3277117) (lf 8707583856803861233678)) (node (lf 1946329101) (lf 6241869851) (lf 774711502401011752) (lf 1946329101)) (node (lf 128105521160357) (lf 8707908163813707907236) (lf 81373390077966) (lf 128105521160357)) (node (lf 4362559533) (lf 70926084186193) (lf 122057602613296) (lf 4362559533))) (node (node (lf 1812111379) (lf 1941645) (lf 3244369) (lf 8781641058972081029152)) (node (lf 88521357615255) (lf 1135030266232471708) (lf 864785693971841068) (lf 88521357615255)) (node (lf 97318390243469) (lf 62129454243881) (lf 96766955749396) (lf 97318390243469)) (node (lf 12819325087) (lf 17249018089) (lf 140750776959046) (lf 12819325087)))) (node (node (node (lf 1204359) (lf 1153027619828400288) (lf 141304358985919) (lf 5460875833932270125068)) (node (lf 88520954929301) (lf 51132995510293) (lf 3285391) (lf 8191291226307494019142)) (node (lf 123705863954589) (lf 12987084341976450596896) (lf 1117002666804641864) (lf 123705863954589)) (node (lf 97318457409704) (lf 1941613) (lf 120957017227296) (lf 97318457409704))) (node (node (lf 13355835527) (lf 126457260597382) (lf 3383707) (lf 129751768203276)) (node (lf 2214830107) (lf 16711950551) (lf 774704905331245084) (lf 2214830107)) (node (lf 8412526040113757855876) (lf 59930430971973) (lf 90169349013516) (lf 8412526040113757855876)) (node (lf 12416622761) (lf 17047609518) (lf 1622086) (lf 12416622761))) (node (node (lf 11678236815) (lf 647179) (lf 3227973) (lf 8117261028144852451348)) (node (lf 88521223397525) (lf 1810525) (lf 900812291967615016) (lf 88521223397525)) (node (lf 1044936280432255142) (lf 131407277777123) (lf 96766553096206) (lf 1044936280432255142)) (node (lf 8389091373) (lf 70926084153393) (lf 140749300564016) (lf 8389091373))) (node (node (lf 1220629) (lf 5436465167) (lf 3178845) (lf 8117504231320823922724)) (node (lf 122606352326807) (lf 105785658228184424664121374) (lf 1135001672419770412) (lf 122606352326807)) (node (lf 129754184654988) (lf 66528037642341) (lf 127553281785876) (lf 129754184654988)) (node (lf 17114325151) (lf 1153058410180968632) (lf 129756331606096) (lf 17114325151)))) (node (node (node (lf 1409392645) (lf 55531042054213) (lf 140203773386943) (lf 8190993956846249820172)) (node (lf 12416458905) (lf 14832803989) (lf 3506553) (lf 8707908146763358076998)) (node (lf 1008911880453079196) (lf 123710025113761) (lf 9298185957018279116896) (lf 1008911880453079196)) (node (lf 1482805) (lf 13429788193594314407980) (lf 140748226822176) (lf 1482805))) (node (node (lf 106507) (lf 57729259987013) (lf 3260685) (lf 8707863078881247084556)) (node (lf 1946378253) (lf 15101239497) (lf 1134992876326748188) (lf 1946378253)) (node (lf 11745419399) (lf 128108474425541) (lf 108861046964236) (lf 11745419399)) (node (lf 12953526425) (lf 62129856946225) (lf 1900648) (lf 12953526425))) (node (node (lf 5435940877) (lf 1810641) (lf 3162439) (lf 8117288053041151606810)) (node (lf 88521223348365) (lf 68725987057749) (lf 1035920280788975656) (lf 88521223348365)) (node (lf 59926672416805) (lf 131407143526599) (lf 120955809267726) (lf 59926672416805)) (node (lf 8389042221) (lf 2056437) (lf 127556503011396) (lf 8389042221))) (node (node (lf 83418980840616371656237060) (lf 7449862223) (lf 3342685) (lf 129756331606096)) (node (lf 87421577519247) (lf 139653010940062) (lf 9298023803242437673012) (lf 87421577519247)) (node (lf 97318524477583) (lf 66527500738601) (lf 90170288537626) (lf 97318524477583)) (node (lf 8657575985) (lf 17114816699) (lf 127558113624156) (lf 8657575985)))) (node (node (node (lf 4630814725) (lf 11953940565910645915652) (lf 1153061708313116862) (lf 8117234002149041668108)) (node (lf 102814874558611) (lf 14967038163) (lf 3383707) (lf 9445732879214366670928)) (node (lf 124255955353763) (lf 15101206689) (lf 1135032458745348196) (lf 124255955353763)) (node (lf 1564857) (lf 138554371768492) (lf 120957285662756) (lf 1564857))) (node (node (lf 3020136461) (lf 128106595147973) (lf 3490073) (lf 7231817309306648477710)) (node (lf 51129505521685) (lf 1117015867253227672) (lf 1008893185466564638) (lf 51129505521685)) (node (lf 128104447402149) (lf 134705812644037) (lf 127552744914956) (lf 128104447402149)) (node (lf 12752216218) (lf 70926084202545) (lf 107763951239216) (lf 12752216218))) (node (node (lf 5436088333) (lf 1941701) (lf 3260747) (lf 9445669799132769419290)) (node (lf 1302559) (lf 12839366271999406669852) (lf 7084360466799689891884) (lf 1302559)) (node (lf 3020201997) (lf 1071983720075411622) (lf 130851414065166) (lf 3020201997)) (node (lf 8523341855) (lf 8121131093) (lf 122059079008326) (lf 8523341855))) (node (node (lf 7822230218758660702340) (lf 6510223433) (lf 3375457) (lf 130856782774366)) (node (lf 8191210140627843104918) (lf 53332690051153) (lf 1008911877164236864) (lf 8191210140627843104918)) (node (lf 131403519221903) (lf 62129453998121) (lf 114359544709146) (lf 131403519221903)) (node (lf 141300197744801) (lf 8658067549) (lf 127558247841886) (lf 141300197744801))))) (node (node (node (node (lf 1106053) (lf 869299194036617376) (lf 2089087) (lf 130857453863016)) (node (lf 10671546503) (lf 6107603027) (lf 3309933) (lf 8781587024572645507120)) (node (lf 6509830169) (lf 53332555735073) (lf 9298185943824139583560) (lf 6509830169)) (node (lf 106114751783085) (lf 1117020815994978472) (lf 1310752) (lf 106114751783085))) (node (node (lf 1105927) (lf 98531217785703672605851654) (lf 1157564758855778496) (lf 8191075021639542636556)) (node (lf 102265185853586) (lf 14430150857) (lf 774702706307989528) (lf 102265185853586)) (node (lf 8412490009117514285188) (lf 126459139874978) (lf 81373255860236) (lf 8412490009117514285188)) (node (lf 104465954029718) (lf 140203773452463) (lf 140748495257636) (lf 104465954029718))) (node (node (lf 95668115988614) (lf 1044949476249747652) (lf 3350935) (lf 140747018862606)) (node (lf 51129237020685) (lf 6376087635) (lf 9371720700947792756776) (lf 51129237020685)) (node (lf 128105521225897) (lf 9003074083391570215076) (lf 84671925010446) (lf 128105521225897)) (node (lf 8389140539) (lf 70926084186161) (lf 127555160834096) (lf 8389140539))) (node (node (lf 10403094675) (lf 5436465223) (lf 3260753) (lf 9445723845626832846880)) (node (lf 88521357615247) (lf 1826911) (lf 9298023798844391161900) (lf 88521357615247)) (node (lf 130304007577765) (lf 66527500755017) (lf 114359142055956) (lf 130304007577765)) (node (lf 17114325179) (lf 141303956185273) (lf 120960238452816) (lf 17114325179)))) (node (node (node (lf 1335431) (lf 565315) (lf 141304358887647) (lf 5682236762817187397644)) (node (lf 10805780631) (lf 12544308438262509879316) (lf 3309935) (lf 8707800060372300988486)) (node (lf 106113677910169) (lf 15101321425) (lf 1144024264971518024) (lf 106113677910169)) (node (lf 105564995961004) (lf 68726792478821) (lf 122056528871456) (lf 105564995961004))) (node (node (lf 13355901063) (lf 1035945575462789254) (lf 3178765) (lf 7674638245168773726220)) (node (lf 15944730714125) (lf 15101255833) (lf 9298023790048298139676) (lf 15944730714125)) (node (lf 11745435815) (lf 57731139018789) (lf 1146892) (lf 11745435815)) (node (lf 12416622745) (lf 62129856946281) (lf 1704016) (lf 12416622745))) (node (node (lf 95668115988614) (lf 876635) (lf 3260741) (lf 7674584206371291693076)) (node (lf 88521223397517) (lf 68725718605909) (lf 9150485872852442087464) (lf 88521223397517)) (node (lf 1044936280432255140) (lf 131407277777095) (lf 107761669537806) (lf 1044936280432255140)) (node (lf 4362510381) (lf 62129454063665) (lf 108864805060676) (lf 4362510381))) (node (node (lf 46731190542357) (lf 6375989319) (lf 3195229) (lf 8781695104366632828964)) (node (lf 105014166282383) (lf 140202833862815) (lf 1144008871808729132) (lf 105014166282383)) (node (lf 129753983254668) (lf 62129454227529) (lf 129752305074196) (lf 129753983254668)) (node (lf 9371810785588751483038) (lf 8389615707) (lf 130855843250256) (lf 9371810785588751483038)))) (node (node (node (lf 2483134469) (lf 11953940565910847266882) (lf 1153061709118554334) (lf 8707502790911056789516)) (node (lf 1269787) (lf 16443416773) (lf 3187075) (lf 8781641085360360095824)) (node (lf 1008911880453079192) (lf 141302345490593) (lf 1135030259722092640) (lf 1008911880453079192)) (node (lf 3557072917) (lf 13429788191944845590572) (lf 1343524) (lf 3557072917))) (node (node (lf 122891) (lf 57729796874311) (lf 3293453) (lf 8781650055176219508748)) (node (lf 51129237069837) (lf 16711950537) (lf 1144000075715706908) (lf 51129237069837)) (node (lf 15503581351) (lf 128108474425509) (lf 114358605185036) (lf 15503581351)) (node (lf 16711688377) (lf 70926084202601) (lf 1933420) (lf 16711688377))) (node (node (lf 5436088335) (lf 1941713) (lf 3211591) (lf 7674584209669826576410)) (node (lf 121506840682645) (lf 53332555767837) (lf 9150620980841263448104) (lf 121506840682645)) (node (lf 3288702989) (lf 131407143297191) (lf 122055320911886) (lf 3288702989)) (node (lf 11658900736126092673052) (lf 2007267) (lf 129755526299716) (lf 11658900736126092673052))) (node (node (lf 6641530511650192507012) (lf 6375989263) (lf 3162463) (lf 130855843250256)) (node (lf 105014032031887) (lf 1144037465621446814) (lf 9298023806540972556346) (lf 105014032031887)) (node (lf 131403519221927) (lf 57731139051561) (lf 1261594) (lf 131403519221927)) (node (lf 8657575969) (lf 2072701) (lf 129757136912476) (lf 8657575969)))) (node (node (node (lf 10000375941) (lf 1026937276696404100) (lf 1148555359906676926) (lf 5903651734897633214476)) (node (lf 837756402579759250) (lf 14430134471) (lf 3309953) (lf 8707908152260916215888)) (node (lf 1351717) (lf 17248821409) (lf 1117019159479058534) (lf 1351717)) (node (lf 1515687) (lf 1957999) (lf 122056797306916) (lf 1515687))) (node (node (lf 9887652997285959254020) (lf 14027399367) (lf 3162395) (lf 8117261024846317568014)) (node (lf 2214830093) (lf 1117015867253129368) (lf 6862963506918730334248) (lf 2214830093)) (node (lf 128104984289447) (lf 134705812644005) (lf 129751768203276) (lf 128104984289447)) (node (lf 16778772667) (lf 70926084186217) (lf 108863462883376) (lf 16778772667))) (node (node (lf 5436219405) (lf 1613965) (lf 3293515) (lf 8191345245313766752282)) (node (lf 52228882915343) (lf 12839492374438441861148) (lf 9297969755648862617644) (lf 52228882915343)) (node (lf 7315234853) (lf 1908841) (lf 140747018862606) (lf 7315234853)) (node (lf 12953575583) (lf 16712114357) (lf 127556637229126) (lf 12953575583))) (node (node (lf 7822230220957683957892) (lf 7583965257) (lf 3178861) (lf 130857453863016)) (node (lf 1318945) (lf 70925010329693) (lf 1008916275210747976) (lf 1318945)) (node (lf 131403384938639) (lf 66527500509225) (lf 120956614574106) (lf 131403384938639)) (node (lf 106115288670369) (lf 8389501021) (lf 129757271130206) (lf 106115288670369))))))
set_option maxRecDepth 524288 in
private def p12400 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xaca087c10f04ce1a4a1d1c44708810cd624c833487271274221435d88f6127a158c49705610d2624b8488867b125c23b425188ba094219ac45b04a10c9622f825085631164128427b8916123423c427386320d2404981ff02261b1c01581750095093607380a1022a003403581f903fe011c124c175034d082623d848e840f0cd419e83da83eb10241d141d782fa0eaa0dac21b032b11341c9412d87fe0b7a092c145034d002e096800b024905fe015817f009505c61f0840281eb03d40d3410f8d1a09bc138869a800316bc13d800082170e1c1c2832506b9042607c84ea81b3126421840018b5a06d4000826f04e6155a000c6ef04b2000405481b501b21bbc2d6827304aa042406580b90192183c374860c821302a430980b5018a1b4431f86d30c7503b6238848d089d00063778259036a16b4139855b01da16b413982710dde03640da855d049a092c1248159040e037407480010212186430781f507f60e5423f8485092e123421f844508e21af404c81d70c1a018c0ca82550492083430984af05c2043c145807a82130564104400181d203740ac8185049a092c124810b0212000430c860f03ea0fec1ca847f090a125c246843f088a11c435e809903ae1834031819501ae083430984e705c205c4145802300f900060ac824b05620e54000854685630fec2af4209849a092c12a82530c920e54243800108f618f421b8019007d081e18a8185041209cc2928159049a092c1038649072a121c23d8437007e0064129854e840f056406b824d0496157c2a283fb002a1aa41ca40ed8b5a09cc13886ef01b206d42ae8315050a03b415841b581b21bbc2d6826f036a02a410380a904b2095427484ed81ce13ae25480a089d313a431880b90c4513a605a80cb0cbd0ace07386d2840f0c540788113062a0bcc1598284836b1bbc06c85ad036a081c13785fe840f096410344e587fe0e52103c26f04aa1394106818502da081a272c15904a6129c29d85fd0d6e174a253c321081f091414241b58dde096437780d904aa03c418a8185036a05b4348820d050a081c373854909da13ac27482d50bed081e0ac86cf09d906d62d682710b71041e03e80da81b31bbc2d6827304de0364083864300b6096430a41078dea036437785ad04de041c0da80bf0186096431841b58cc6032c12c8626820f1bbc12c85ad04de036437a858f020e103c17d8159095a016c31841078b5a09bc06c858f0c2216b413780d90dea163c083861708f611cc02d86310cce18e2083c1590b5a09bc13880d90b1e187c0f981850c42139410381b502da13ac08384a68c4310440c083ac8c3f016c31b461782b2092c243839507f6180a308c26f081f016c31a40d98dde16b4138827301b20c3c12a840f0c2e096430880bf0186184a308c6410196184230bc0a90c3e096430b80bf015a030c310461f81f2028c17a86e30db5185e30b80cb0172187a30bc625016a1952207c259081e19940658628881f02fc06186328563103c21382b105e112b6125824907fe1b5a06cc6ef04b216b413984ad01b2185c02d86448ccf09241fe859586120b7a06cc6f5095a1bcc2c881f30a921bbc0c280d9030a1654370454982ae18b2256c6f30dde16b413984ad0dea199c2a48159030a0362324c3fb07fe1922333c1f302b206143338313040208340f98159030a1bdc367c3fb07fe17ea333c6cf0dc1152602d8524895b056437986ef0b5a09cc0c286f50a9212b406cc0f901b112b6256859586261b3a256c159030a080410686670df2165206cc0d902da12b237cc1f50def05b4273466787f60ffc33346f38dde096437946f584aa1bba379c5ad04e2150402d859284131b8c08a8113036a0822378c1150126036a36bc6d707291bbe2d682670b5d1b9600781268977029c254c00d0091040625d810109511b8610084e481db103c37286e1075203b409b81fc8ddb0b74375c46f08c51206240849908c51ba607486d28d6f093412580190d6e1aa6354803e8dcf0a9c179469181e21b92346c6930d2209d4346469384d609a434944e582da1392372c3170d9d1b8e20a82f48dc3103c1d643f387e606fa36fc0cf01411b7617f82de80030934124847f090e125c23d843f086e0264000803e8db70fd40df46d983fa045a35ec24d04921af221cc447087111be24c846e8daf121436ac6b105bd1b4e03380a08da303c4074863e8d9f103c17a46cd87d20afa365c6c508e507f60fe8203034d1b2635483948d8f03ac07781a68d8b11ec24346c380ce004a360c44b08c51afe24c84808937127424d46bd80ca0262225c49908951aee21c844708a519c615082f2892b07ac1d5449181921882202c3f1082d022e0458405092910ae02e842a885b0f7c0d883ec87a710b424883d28c570c941ad443d8bb208d42f5443b8b2601742a0442b80aa1522202c42b0879100633881610c550f5e02a855086930c6404980d702310d16246843a841b10141ea840084170d141eb8348840308340ce820a83f708040fd81a689270a84115444d890606e6249844c829f06cc0dc8116829305240cf814e8d7304dc19283588d6f0cb41c946b585be1ace21a86b1891a11c2357c20f0666007410d4455892e1152356c2c305d91aae24b843e8d53121c23d8436826304c40d341c187ea0702353c13706b904fe0a3813f034d) (ReplayFast.packedGroup 6 0x11dc2bb85630262174c28580d500120b6a0aac44d0b6605fc0c080f1062203ec2d885970ba61abc1998155022e11440fe86c5088e16ea226c17f030216c42d980f1062213ac07d85d3022e044c00781250d6e1aa40fe80d50652048c2dd856302a211dc22684468d6f13ac00780fb062203c40c081170d52049409446a982fe06040d581308d37098c0bf81810b6e0f241108693042f16c43078463089611dc2da85630262174c19680d5042e002614586af001206642cb46938426091c2d885b302fe06041e480f1062203ec2e9811703fa16ec18284fe8d1b0ffc05c82de8c1f09a430744df89be11da030c0610b5d1a0610d844d072d188e1c4848a85270e2413882b08513018429b41e183c21072034c29300d1018603085a8817b11dc14680bd0c46113a034c06905110e0e1f2838285db0374176401185160042030c0610b0d18a601c86288ccf0bf42c7438f87120e5216dc24f089611bc10b838f05b518a616286288ccb114436283988cc70b14314847e8cbf099c13486808cab007423c464987120652272c1e3030512ee0ac84e485c303e425d413d842a0b82092c13d0249191603380d300f1142e01c850a8c8710f42efc2390466177a320c5af047216d231fc5ed047218120efc179009a077c0c7400b8332002a31ec15d0cd5117e359803e81f700a407d424988be0694015824881d700b41f080eb049118c60b386308c7702d406285608c7305e407780468c6f0b1416185808c6b09ac13385e28c670bf418286028c6318c40ba81790262051e0ff8147032518c6025804d031a00a4077813e8c1b099c13485dc8b9f11dc35d83a08a3717cc31285da8913019c24486d28a170b2c158450581f20122276c0d109d90a5e078804c82631b1c14b408782fa075c19b83ad031a063c026808703da06cc098450382fa0cdc1d6818d009a021c0f6813e829706340c781b3029507d613a81f489cf08d410d43df82c60f7a002c03900090d8e135860c83970d8c0e5434d80360d320cac1950435138e118828489c310bc19e82ec892b12541d444df8d820a0a24cc0bd0931137613a8208888b0a84120844489b700b420144d7805a123a269c0d30649134615082ba89170b0c24541b5841e06d21bcc2fd0c5211b41bc409f80ce027a267c54b099701542d744c983d61072254c1e307590e9607384a90dbd0ba611f828484f70e9413d82e888830a941ab81a685d700b41f0822b01ba0a6c175440b8dd60b7a072c17d0c25028600386e480d701ac07280a0821b04341f043df87fe0e24310437d84d611dc360860c83bb0774205437b81860c041bcc2c302590dde00c821886eb05e40ba85d30d8e045a1b2c5d3022d0c6e18d828486770cec1ce436181ce0f821a9c0f107c1074611d8492810300c404041b187ca11020cdc02f06a501f6004806707be06c40cd8078804700b41154011804601f4008812883970d9426783610995070e0e584e709be070c27141cb83a213840e584dc83a3071c0e884da86df0dbc2e84373865a08e410d43718d7600fa1b7c239046e173a1b6c36f06d90d961bd83650a150d8e1b1837906fa135a1b7c37106e60df41b784d286e70dc426c83770a350dc61bc837f06e613421b6c36d06e2140c1ba850c86e30dc41bd850486db1334267836d099118a61c4826b0561189e194821e8c4b00b424946238d620b8a0f2c0a503ca0282310c6c9007d026e18e828480e7026c03981cb05c1187e1ff82e081330b1404c447581da0b821d1c3a308e91866217803e8c2f086407682dc8267039c0244013802604cc0d3418183021856077804c8c2700b4025461185861b72307c2fd0505183618283bb0505123624686d283cb07941f9427381e2045a06bc0d704e50936068824c8ba7025404781a684a3094435882da8a93033437444eb81e20122274c205023112be18882f2893f03c421f449d81e20bd20c5c43f02fa1b1c0ff814103150c9607c86d28413082419240fb81f6012222ec45d04311266146847708bb03b422e449787f20c2417141b5865a06d2201c2410805123e1208492891b07940524477803611da245c275056109260248249009501ee03d803e849307a4124445d8602117207bc2a5034d03d607b80f48913029407b83f283cf079c36d419b8046066a1a9c031034d0a2614e8288845f0d4c0c1408186a608ba03dc6bb04350026040800900f5121e04a8118890b10fc0be817f01de03ac363813f03fe064223dc1e307e511e6197821a88ef0a3410c4471863e10a220fc31f07e310a421383f1083d0fd60f383f5083d117e3638049009a00a40bc81a6852f012401481a685230a4414b83da88bb0b0c16e404380420594021445b86220bd204cc0650166026222cc01f0085111e1fc83c7073111161a7822888870a841144327848208b208dc11b064d110618f82be886308140c843a1818e005401f4343819a10c219cc33906860f6a1a6c28d04390cd635f833505a60e52104c2090741001635582c501320014158409b858a019404d433782fa012a046c08d0122069a193c337069a0c9a21fc17d0099013e016804e8863019c03c4403869e08b21f0c02d009108661078218843b083c10e4217841e085a10dc20f0435026e01c809a8447084411142278422089a04cc039013108961088224807f00d401f42b3819a)) (q (ReplayFast.packedGroup 6 0xec41c48035041e142c13a83fb07be0e3c23f848300720ac40dc82c704320a3c1e9846a8acf0fec1c7455d86320932285c2d70032058c1d8838906ca17cc273c0d709cd122e242867c88cb0a5c01581790ba604c40ff8272815f0b5c05783f902c6122c23283ef078a1386242867688cb0b5c0578163091612142d240af85ae121428581630aba138416b8019021e16943578453037210e4232803f0c0202bc1e284dc815f1a5c18c80d7049a1944057865a8abb0b5c078843f0b71142e27082d70032083c1cf83890762142c087816307920ccc2cf855d09ba16742308319049a00842ba455d8cda0c6406b824d0c9e088c32b450b85ae0d9627580f106220a5c015817906ca07fc09844e185ae136c0b184e10b710b461fc8019006a083c1c483b1071e188423f8483056206e4168821889db0ccc340448b87f2006401a820f07120f241d8838f0666188423f86c5015202dc24584690b3e0d8c0848656814313ac0788315052e03ec003800f005602840bc8129034e061c0d7811689cf0f7c2b544e180320f24199859689bb0c0c14144d787421aec1a644cb8462026a253c333065a19ba212c019084909de13b82b084a309d4128442987f20e3a14ac34f08060e141f58495033501f61c485f108520ec41fd83df06ee0c6431085670afa02a4049829500f901d6227834500e9115602a855c80fb01f416042d785ae08c404d84ce88830fcc2da42ff81e60bca128c3f9071200d410782ff0586122c128847f042a129a16bc44105ae00640b184550b6a0cb410d805508a610e401f84cb019617c412a85fa899700642da8493865a124a22ac16305ae0064265832d0436114436284550c8d132e2208558894f0e241d883908927086c22886c508ab0efc226c3fb0731111e199832d0b4111061f984ce8853179c2f7842587620b22208c31505090fce122809a87df0ccc33286ae87bf0fec0628620871f0ec41c743c9876219221bbc3fb016a188216bc32706ee0b5a1c5c429084a0fa4208819b0456110411642d785ae16d419684cf0716058c00c821b08a610e401f83a10152081419081190126158a1c5c2550b610e1e00c82cf04350e0e0cd849286ef08c41bb42d3806a114422484530d8a0ac421c839705a600fa1bbc30b0b5d0cd61c483b307290c9e02a854a86170c8414242e587ca0fc216cc3f303ce109216bc54b094e132a167c0cb06e10b2e1d982c981960f7a149c01908a610e401f8449006a083c1c4829305a61a0215ec0c107f21652143c3e5070d08be2b8828d0bf108961d986488023006410d837706520042111c0af00421862104c1f1015204420aac019065a139a092c28d0586187a000c0010b5d034602d858a80730e2c16482b08003000410780d1046208e411982090b7e17242e3802d045a124c26d834b0b8a172c1d983890072085a068c001041208bc2e480d102c60f042e383b30b960f142e686910b8a136c32f83e5063e0064140818102fe174c09881a10406055408c842701ba039c05484070af200fc16584e081a30004104822f0b9203440b181250b960e240168019041e06d42e384d7064e17141a5803987c2184c0738173007215e2092c4db0b8e058c00c837303721194229843908a21b1419681b504961132068c209000208bc2e485bf09ba171c09285cb02c60e241338019041e0654198832b01a20ddc228845303721b1421c8465072a00fc16c828281a30e2413380ff006a0a2c111803f0c4210bc06c83f70526118c14382cf07de0a0c2e183d305f611f417280d107f615e4010830a84470a2c01a822308c60a0c16b8446844702a435f8335072a170c1fb831905c904960b1818102fe04c42e982670032088c1bb86af04360a2c2cc83290249088e22981b90872119401f828301520f2417d81130232170c07882030c6504960c0817f0262068409283eb0ba6099c00c84ed007e10bc06c845508c60a0c17d82bd053608941118027069613ac1c185c506061732276c3c90196170a26ec2090b7e099c000822f0b920064196837308a2114c0dc86c508721194226c28302c60e6401f82d985b2111e2e183c989da02d42bc422f8412000410bc05d0b1106d61e081b48413017c000406187d60afa01cc03905961372000c0010b5d008613a850a80030184107852f000208c411c8233042e0e9413185790b8e16fc2e485c3007200b426d83530c2608b431b85cb004205cc1a583b30712082210bc217046608c41d28263045e0f2401683e10c2608b4077813703050f261e4820f0bb6178c2bd83890c5211fc25d422f842e08cc31f85e1005a0f84309832701de08ba10bc2390466085c2d642db8d960e6210bc4db0b6901de024800d00ee06ac0884155863e1b62004c48105050006030852f0b520b6c00080090b6d008613582690c6a0d4c30040098792083c1d28263089a0d4c2d640018b6e0f240008007004213ac2d9826302a90006004826900020d4c2d9400984c616dc1e4817f0302002422382170b65111e2db826300120b9c1a9869285b716dc16d83c9041e0e941318447089b16cc2d8860f08c216e43148576888f03c418884eb052e00ac0c181eb83d60bd216dc2630b6e0f24133869b0012001c01084eb0b6605562d8860f08c6112c3578596801305fc0c083c9041e0e940aa85b105fa183c23184610896) (q (ReplayFast.packedGroup 6 0x20207ec1e901f9072e0188357045906363768282826b08d4087404b809600a40c681df026900de01b8276836f06dc1f6418383060a5a01cc03903950b5625884b305aa12d20e7c3470c860dba0acc159039d085e1b585c281a3085c06885c086d7163402d853886cf055c0e740b58afe02d429c4039885600e20e5c5250a6e015c295414186d605040e5836706fe13521b5c1410396147c1b584d884e709cc1b9861b017218721b9c0b1092109ce0628272868f190c2ea417580560122023c02b02ea011a17fc0530a9d0bae16182ea81030fe430840618ce203cc040819b0ba6018215fc6af057e113c12786d4857f0074276410587aa0f641a341018202040c08284a283ab0a8404983110482123c15f83eb05fe066a0d6c1ad034d07360ea81cd09e1073e2008668838b07140e981cf09e5080e18f820281a3017c068421780be085a13dc067091909d613a827a868700940498299068508fe0bf81810261080e101848683f308fc31241ef882a07e40f7437181aa010a1b4c0d508b10d2606386b507410cc619684d6843b006410e803e865705f421843218056139402642d987120ed425d42b181f20bd20f4c04b03d201220d7c02d045901fe120834f070901e603c81af00fd09c606182b083f707ec1f842198b0e0c6412f8319043216bc13285b704e2084416c83b306420c1c141846308c211bc314837b0b66134c2bb432184c616c218cc5af00ba14ba189c0250532090c10f42198b0e086416982e384ca16da10cc2d305c616bc10c825f0b5508662b18233076609c410c85b085c7098c16942d9846616aa10cc30709bd01d603a8218843b087421942d787660ee430242d38b5e06660cc852e85a30d8c2408428859f01742c842c7814216ea158c3ff05c502ee00a80ba85270014236428f851e1a7c11a868e851f08cc11c8694843b06e410e428787961372139c0b501961932128c1bf014d05060e5850d0a120da4266413b821e16da09ac1410276069a009c013026a069a0b0c15d0b2d050e0b08142814b019c06680a4849b18cc2f983030bf5092e00c82258196117c111c3fd0c21065618884d0831709ac3254143821e050c302416184ae133a0a1c1950316043c0b08142832b01440a1418b821e0fcc2c8416180aa17b20a1c10f0ab502ee05d803e82530c4c142410f8032043c0ca85b50252058400c8163021e095405f803f086606e421a86b10286086c194838d0b620ffc1bd85b3048a0a1c18785bb041a0c24280416182c200640b1859703161aba0b0c129002200642c281610d5e114c21c803f04aa032c2c641f580a2152a0dac24506350656196821b08a610e40b18194833301742c34195817e00fa094c1290b5d062e05f837082530174087c0110b0d01f602a855e8073154c028858a80230b5c03e8613002208c401c81290bbe10f4185810e82530fcc16b807d0c26004401c838d007604a41028191028608140b7818e825317c411985e480fb01f4008823101361902087c609046a179203ec2d702f205f40fa8205063e0f941b283f080230b5c1c6803b002205f40bf81810c260a5c08783ab075a0d6c1ec8131083601f4218814102dd043e16b8485002300442dc402182821b1a008c01102c600640ca85b480230fcc0088021028610c40fa402185ae00443098297021e058c0108205031e00ec1c6816e80430e2401c82d70032083c2d383330d5e089422482d30d3a008434c855d0cb9004600c8163032a00e416b803b02ea05e409481b504460954008820506420b640c583f107d204c2008c0190d4a04c42e781410ca602440cc82cf0021088e16b8019032a0e2410782550b42111c35784490cf2088c149867284470d4c1f080e70cb2008433d41b58252058c0da85ae832b0e2419683af032906d61c48019036a16d20c5c0f104e60b84378412985ae05e40fa820506ca062c09441f5807216ea0c5c3e7083d04a6102831f06e901f6102818e807301f42658038815f16d411a85ac814309442d9403985ae00e421080a102fa05fc0c08613052e0eac1d6835b07b2106a050c01902c6028424980390cfd02860b180af05ae01f401c801907120ec41e4832d0142013407382c906ee095433040a180320f24196832907620b5c03e803908420e340bc80a1083a095410683fb0592148c20486a2814305e40ba80a1028204c2057c039015e0ec41df867e815f058c01c8019015e129c10d84510d8a1132057c019088e0f2203ec5af0072190403e818b02520f1401c82d70032181c1b281b506e6180412580ae825300e416b8019041e0e2413581b505a217d41b2831901ae17f4126856d0446160a03ec16102a20b5c03e803905ae09ac1b2812883170b5c0be82970c26183401c8129878a00642da85b306e602be36084dc80fb16e40bf818b0b2d00e61f982d700fa138403e803905ae02bc26d85b8815f08cc24285e280fb00e4118842100320e7c057816300f902be1d8838905ae058c0578251025211fc2b340af85ae08cc0b18231015e109428d41298466083c1a4802103ea05cc30985db0aba15ea057c3b107120b5c00c831909ce11942754039807202bc16b828f09c2050c16b8019078a0c0c134828308c6112c10d83290b7205f419b8007001e06443548128851f0b5c1b2848b007300641d882c90032058c1e4832b0662) (ReplayFast.packedGroup 6 0x1542ad855702c60ffc17e82c301ee0d1c1a4823108e6151436280250532189c1cc41378a8200bc29f83c10a7900c609b803081bf09e4013804e802b097c00a405780ae161a00ac0df0a5e01542a28015059609742ad40df84f200e40a383b307fe0d0c06f803500aa058c1648547066a000c33140df87fe0e24135839f0a4a14a405c80310a76037c1498346828f09742ad80550a7d018611d80250532097410f86b9068205bc0a3403180c208ec0e882a10622110c018835907b219c417880f308320e0c2e986cc80c308f40e882a1062201820a2c2e103ce06da04cc0b3013104de11d81cb06220a84221813706aa174c1488194817f008c01682a5054202fa051c0cf01d2028c0f3845a82630bf40c6408f84d2023a092c33308990486119837c80130024256824f08160a0a04cc0df01320e8c1a3411f888e082c28e4087865a021a08dc32d00f5043617e82c3046604c2047c26d0315021604785a880bb01741f2831f010a0d3c0e5838103fa04140b8838a820711b40a640f787fe032c045408f8b5e023c02c8200810b0d3c08d824100ba0f940e281cd03960e040a2833f010903b609280ed08ed03660648086811f097c1bf85ae8117183c3758346810b0c7c1ed80f703fa1034213406f802a15aa02ec241011e0a940d8404f88aa150201ec04f0bd2013c29d805d007a163c027c5af04c2013c01e8421004e0c8c03783030842161c0dd84090a32057420e81ed020612f2037c04f004e0eec0dd404f84c20c0c01e8421004e0c8c0278409077614640ae83f5080a13e40e38516809f00f4013805d0b2500f62d985af007a017c0b4403d84c20e1c2108027009e0e1c01e85ab003a054c08f81cf077610240b483030a3205840868121045a143c23182b9056e0ad415580d9095614842888513007e01bc042808a824308cc2d6410d86c2043401d84b6807b00f40b4404f883a132430a403d84c216ac01e859d02c2092a01ec03d009e054412585c2809f073c1c38421004e074c20e83f503c2105c20284c9034603bc1ea83d906760e7409f804f06b2066c2e38121048e05020e9c3bb0606102428c85c306da032c35884b708ce04340e98362807b073c1dd8409070e108401381670c6200f40f484ee807b00640e783bb060610241c38421004e16d401e8239045a118c225821b06520e742028519096e143c086824683d30784264818e83af031c1d086b305b9073e01385b8837709942a0415d8a32078427e41538472054c15f4017802e0574112404b809606ec34183bd0d41073614f822883770edc1e6868680970f4402583bb0d1102d614e81ba807700ec05a40c5818a0dd20e4c35f04ed07161208294838703442ec41bb81e212ba0dbc3110939066e21681b7027d006e00d80190a4d03de0cd80f68353035c0d3419183ce12a40de40f781ee08aa0bdc17b01e607ba03ec07d0a8504fe09f81c3039a13d40e484f6827f07c40e281c2826f03cc20a82f6804f099401340fd819204c203fc3070ccd00be1a78495005d009e2d7852f00aa152c297802701ca0b4a017c403005e066c09f83eb00fd009e01385ac81a30f5c29a40bf81fa0122043c28d026d012e1e781a8804f021c0c8802704ca012c0684027804e021c0fb822104ca09740e7858b0a6e02fc31e859b0bd60cbc2e84027810e0a24043858700ba099c0c881f703ae0cdc132852d0696009c29e8237044e115c225825d0caa14ca0c8c08704ca00e2043c5af02d2021c1bd804b05a505a6132852e82a71b040f44131851a006c30b408784ba021c13281f70442091c0e7814902d204c409c84c10c7a054c317413186fe098429885bd0b8e16642e181610501021e1c3817f030207dc110817d03ae021c24f83ad06b604c41ec81ff083606441cd81bb08e10e1e2d7837b84ca0de61bc854a865f0cbc03d42d380be16a20fbc26505a6099412e8387071a12141bd835f03ee14940a1854e871b0e1c242837b0aa50a2613280d181a20a221c3c2650b5e16a41bfc05f0a5d0dee13285af06f30154297426f84de1ab204fc0e7013d0dde07986e2827317ac2e081390b35054e0a9866a86eb032c2b440b580da02dc05a432b816e01b20abc1570b5100860bf843f00420caa148c29108260bc21b9c311082612720a6c2c50d1904ae095814d03590dbe18f84e88583090c16042e5840a0c7c172436d8196088a1b5c0cf00850d9e18385868403152c00085aa83ef08cc2a741f3840213ec0f981f70b990d5e2ad82190c150afe11c8478809705f40254281865e0e1a0afc3ff02be0a020c6c2c303190a0615f828107dd0b7614682dc868f0b0c17e82de8097059c02542db85860bf430b428782ca05f4025412d819604b2004c3ff072a12b4004409f819a027a13bc36d0c5605020e9c5bf0466170203dc01900f506962c885f70bfe175c24c856e829b06840d2814c824b032409241cd83a60732048c01f0c8901de048807681630b0c1bc4075803601d2032c0b100360192116c26909b907a6134828683530f2c2e6415980aa155209bc4750699022e0d4808b07ba0f8a06bc3a9026e0eb2039c15906ce18b2036c06d0afa0954039406d80da01742b9406d80da01ce065857e80db01b42b0805500be151c06b857880db01b431d406580ca0b1414684770892113c35583450d6201ca0efc3f905b6)))) (q (q (ReplayFast.packedGroup 6 0xc741748039009100de065803b006d013e1298012800b0a6418880930486001415d82a3062201a4189820706ee104c0d44049802204ec118809b051d011e12c801280870a2c0ca404180a616a201ec01304b214ba01dc6b3025900e61af84e3028500de0b1803e8067095c013403181fe07ca001c003027100be001830c804b000c34f4023800619d2010c0030d09007e001868a803b000c3414013800616ba004c553000700242d580090006017c12f852e8013002402c801304f200240c282130401006e024800700ed004e1328012802b02ac036401386fe002600d800904c60662004c5b1003e002400d85a90006008413c8013004e0cdc21f801502fe161c1b3800d000e03e411980c3003a0ffc0af80bd0b2e0594021850301a615b42b583c10115007607c8213034a17fc07a80d300f2010c14585a3003a1172009c013004201fc13c82e307fe008c2c385b904d608642b1828d017a09c4118846d067a16b417585b280470b8c1ff820f01a6161c0618489094216cc05885b8802700841098279008a099407c82e10a0a042407d81e7009a0f84023809d000e003c15882f902f2004c23d8587037e01041ec86a7055a0aac157802307fe04040c481ab0282042c091811f05ae181a011c3570bc1005607285ac801316c400f801b001216a40018265002a008602b854a802b005407285b70b5a08cc0af82870b2d00561078587060e16e400a85b6803f006c0cc400980121634056857e8037006c13180030b52007c008852e803f006c13085b68037008400d85a90006009401185b106d616dc1ff801f0b660b0c2cb833307fe03642b1401f874a033c1b58213003e0da4033815103ca029413d806b03ce06fc1ec81050b660bf40188033047216e401785b48067007c2dc802f088e141c28a82b505720242018c2c3041e0e2419a847f006e152a017c0d70752047401940238b6216dc01780390aee008c11c85b507fe00c42dc84850b660ffc2a580990ac500e62db802f047216d41b4837102a215dc1ff80b9006216e41198231042616cc1a384730b2e16b402e86c50b7609fc092402f807600bc01c403b8aee0dc405c815f0b2d00e62b080ed0b01009601080a30036000c2d480210b6216dc0128039046608e42dc85b5088a16b201cc23907fe16d401c8023006215da01cc23307fe083c1b48151066a075423f86290af500c61c483b3041e0b14314847f08da04f41c84025804a00c41ff836906e203540a885b900720fbc2cb4039878a0f040c885b502f600e41a885bb011a081418b8118804b0094018c577005f01942b1402586d20354049815106de0b442dd4023817203242b040218a5e006c00185a9002216da00dc2650a5e000c2d48021003608cc19383610b59008600185a9005e14bc2d8801b064e08cc13c80270b7218dc1188279004e16b40758613035e008c13e827f033a05cc1a5829b004216ec01285b2805f14bc2d4836502b209e42d48365004e013c01d80030b52006c1b28233047208c4188802f01b600c42dd8305077612ca018c311040a080c08a80f307060342017c27900aa070c0ea8558803709e4013802f007a006c04780310a72150429d82fd058603f429380cd05860bf4049836f0a860d8c1dd840908c611a4230846f06ba0cf41768060806305640a18279004e023c0658055009e155c1dc82fd058600c4098808b01fa01f414583f70a8a0c7c06682d4803700f401783610566006c03185390a76149c29a80c90219018e2d882b3018a09e401380630c0208bc16d406386c2018c03780310b7501be2ee856b0242180a031c0e7040a0c7c08b8095049100f60178279004e1524074801b028a013c19385390a4e11dc064828d06fa113c2a18345040a0c5c08b808900ea01c40cb80630a5a029c0b38193031e04bc0f185d2805f00bc297403187fa0eec045402f8b620c9c0378279004e16e41098279005e00f42dd402f8aee0c7c13c8027042601942b185b3005e0bf401885b5048e0ee427f406f8a5e01541b2854a80c30ff41118209084500c60168027006100ce1a780330d8500e61d583a902ee061c046811905de0442017c20505ca0c7c049802e806303ac31c8020805f03bc08b4021833e068418f83e903f500161f582c0800716ac001825b0b61000e0018005000609742de4009818602e42b9400584f20212001c5ab0006097c00285ad005e0664242817d093e05fc2978031001200843194009859a05f402680e70076121413c80270b6e16d41ff8163078208dc004403184f2009c0b7814a805f16b40028279005e086421d402f8b5a0014017852f042209742dc8365059a00ec01a85b7016216ca017c5ad04220014166852f028a00c40b182b3018a00ba018c25d0b6d00be1ff802f0c0215c416182fd069100be01a80b100de0b2a00ac5770c52040a002c25f06f1000e2d5825f0b56005407285ab002a000c002823b017d000e2d580030029009620482748007001421d802d0a0a001413c802507660c64295858f006a032c164800301610096002825d059e14fa002c0eb0b720d841f080dd06a618dc166826b004a09cc06d825d0b6e0e2401783ff000a0b7a017c2cd04060932002c46d000a15da012c613047601840d7401584be005413c803901be013c0178025026e01542ad83c10ab10096018852f0196) (ReplayFast.packedGroup 5 0x58c0098001048a0052000c0130252006400085870026002412a82530b56003400185cd0b8603041fc8309007e10dc21a86c50d620af424b824f072e08541878030802b005402785aa802b007400c80010b0e004c004801f03f2000c2e385bf065a08d403d80a9064a005200fc00103ea161a00ec0010b0e016c00c80010b0e004c00485c700b215940fc80bb0b7e10cc0dc8155007100660008587001201242e4804700c5002600480178b62004612a80128013004c01380470a5e01242db8011001205f4072804d0b5a037400b850304a605442d5800d007e043c2178231067a0a1417d830f075a16cc203826e802f01242db8013004e011c297800901ca16b42da81350071004601380470a5e030419580c70b0e0acc2b1400f836a16ea004c5b90026002401c8013004e011c29780490b6e043c11880af063607e416340098026011c29780490b6e094c0da840f0b5616ec18780a1021d001e2dd80170b65000e0108001800e095c004800100b200440008019014601442a4800f0006008c0ad82ff003a114c21c8060803b0094196834d0089006600080570002001c00e825900a2007c0ad8003016e003c0258019007e10cc0dc809300220094196811b02aa0874118804300a9007e0008022803b00040118001008a000c162800f000202cc2d58011004a0ffc043401187e6001a007c253000d002600382570002094c12c8051004600442d540038012000a006c0190b55002612a800780020022001c05300030d940098297062a03c40f5800101e205d40c140018002097c18880f1005e000c27580290056003417a8413082a069c1288040800b06cc0d6813e8007000412e825309d600ac0078007093e0e7c07882e7062202d41b98093000a0ddc001816d06720072000c02f09d6001c00680f10002004c18a8259028a08fc04a8113022e1aa40834001862203c417982a9054e13ac015837700521044019849f0002069c24e802d01e20a5c0a783a703920e1400f402f893e098412a800104b616aa00ec12b024d000e0b5807301fe000c0a484b909861294041801d005e11f424d839303ba017402f84c703b6025c25f81d903810076210801d0989018e02d853e80c30e8402240238046156a02fc02301c1017601180e280b3008c2a640578046151a02ac0230aa1014e011855480a3008c292404b8046153a022c0230a89009e011854a804b008c2ac400980460022010c05b0b0d00760258027004200941e3801c80430f341df80208083025406d81128047004c12c852f00a2161c00980230073094c2d54023808a010400880490072008a024c257002500ee1f980128073)) (q (ReplayFast.packedGroup 3 0x16cc00780110006060411f817f037a068400c801f0b76083400381df000a165c194800a803f004c02485b7007a000c1858253046216ac08d82450b69006600980490b6e00242d483c30881003601e8017000600d402785ab001a006401f401d84a60032007c0130072004401e800300260004024800f0bfe17dc2b782c30b9e075c11882fb0509003e00f800f0022007200fc03b003d003e00f8563007a000c0098001018e0e8421a86b10b660204007401f8ac6004401e80030b620cc42da401d8012011c10b4019841e00040048437085e1b1431182d90b89005604f813301ce0c82001c00902ad0006023852f0032) (q (ReplayFast.packedGroup 1 0x5c01e8001009217142e482c30602007401b4005802a039c066801b047d000e00485a9007a008401e8017065601242db800d0b720024023816d0002) (ReplayFast.packedGroup 0 0x27007a00240078003000a161c02d80090026003c00180050b0e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12400 : (runProg 5 (evenMask 217) (s12400,get4 s12400 0) p12400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h68 h85 h94 h102 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u38 := (R u102 Z1905 102)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z5977 u4 4) u21 21) u68 68) u85 85)
  have u89 := (R (R (R (R Z5978 u4 4) u21 21) u68 68) u85 85)
  have u59 := (R (R (R (R Z5979 u4 4) u21 21) u68 68) u85 85)
  have u123 := (R (R (R (R Z5980 u4 4) u21 21) u68 68) u85 85)
  have u30 := (R (R (R (R (R Z6807 u4 4) u21 21) u68 68) u85 85) u94 94)
  have good : Claims4 f s12400 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1650,(R Z3208 u94 94),(R (R Z6876 u4 4) u68 68)⟩,⟨Z511,(R u8 Z2031 8),Z3811,Z7655⟩,⟨(R u8 Z782 8),Z2439,Z5772,(R u8 Z782 8)⟩,⟨Z1194,(R Z2694 u120 120),(R (R Z6774 u4 4) u68 68),Z1194⟩⟩,⟨⟨(R u65 Z67 65),Z1765,Z3264,Z6926⟩,⟨(R (R Z666 u69 69) u109 109),(R u108 Z2201 108),Z4181,Z7813⟩,⟨Z924,Z2481,(R Z5870 u120 120),Z924⟩,⟨(R u91 Z1381 91),Z2829,(R (R Z6802 u4 4) u68 68),(R u91 Z1381 91)⟩⟩,⟨⟨(R u102 Z293 102),(R u108 Z1852 108),Z3449,Z7076⟩,⟨Z686,(R u108 Z2275 108),Z5317,Z686⟩,⟨Z1026,Z2583,(R (R Z6729 u4 4) u68 68),Z1026⟩,⟨(R (R Z1496 u89 89) u94 94),Z2871,(R (R Z6821 u4 4) u68 68),(R (R Z1496 u89 89) u94 94)⟩⟩,⟨⟨(R u8 Z373 8),(R u102 (R u101 Z1939 101) 102),Z3689,Z7384⟩,⟨Z746,(R Z2354 u38 38),Z5443,Z746⟩,⟨Z1114,Z2652,(R (R Z6748 u4 4) u68 68),Z1114⟩,⟨(R u91 Z1586 91),(R u121 Z2977 121),(R (R Z6853 u4 4) u68 68),(R u91 Z1586 91)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1654 u94 94),Z3219,(R (R Z6880 u4 4) u68 68)⟩,⟨Z565,(R (R Z2112 u97 97) u109 109),Z3818,Z7683⟩,⟨Z804,Z2451,(R Z5779 u120 120),Z804⟩,⟨Z1232,(R u37 Z2703 37),(R (R Z6781 u4 4) u68 68),Z1232⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1812 u97 97) u103 103),(R Z3316 u120 120),Z6944⟩,⟨Z671,(R u108 Z2252 108),Z5010,Z671⟩,⟨Z933,Z2541,(R (R Z6715 u4 4) u68 68),Z933⟩,⟨(R u27 Z1404 27),(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R (R (R Z6806 u4 4) u21 21) u68 68) u85 85),(R u27 Z1404 27)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R u37 Z1879 37),Z3632,Z7162⟩,⟨(R u30 Z690 30),(R u37 Z2290 37),Z5376,(R u30 Z690 30)⟩,⟨(R Z1038 u68 68),Z2593,(R (R Z6733 u4 4) u68 68),(R Z1038 u68 68)⟩,⟨(R u30 Z1505 30),Z2875,(R (R Z6826 u4 4) u68 68),(R u30 Z1505 30)⟩⟩,⟨⟨(R u65 Z441 65),(R u37 Z1960 37),Z3694,(R (R Z7489 u21 21) u85 85)⟩,⟨Z754,Z2403,(R Z5477 u120 120),Z754⟩,⟨(R (R Z1142 u85 85) u94 94),Z2656,(R (R Z6758 u4 4) u68 68),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u91 Z1596 91),(R u108 Z3097 108),(R (R Z6858 u4 4) u68 68),(R u91 Z1596 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 (R u1 Z1672 1) 37),Z3246,Z6886⟩,⟨Z603,(R u108 Z2145 108),Z3833,Z7774⟩,⟨(R Z824 u72 72),(R u108 Z2468 108),(R Z5813 u120 120),(R Z824 u72 72)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z2774 u38 38),(R (R Z6790 u4 4) u68 68),(R (R Z1252 u72 72) u120 120)⟩⟩,⟨⟨(R u65 Z130 65),Z1818,Z3373,Z7022⟩,⟨(R u30 Z677 30),(R u108 Z2257 108),(R Z5161 u120 120),(R u30 Z677 30)⟩,⟨(R u91 Z971 91),Z2558,(R (R Z6719 u4 4) u68 68),(R u91 Z971 91)⟩,⟨(R u91 Z1424 91),Z2861,(R (R (R (R Z6812 u4 4) u21 21) u68 68) u85 85),(R u91 Z1424 91)⟩⟩,⟨⟨(R u8 Z355 8),(R (R u37 Z1888 37) u38 38),Z3639,Z7270⟩,⟨Z701,Z2336,(R Z5404 u120 120),Z701⟩,⟨Z1095,Z2627,(R (R Z6739 u4 4) u68 68),Z1095⟩,⟨(R u30 Z1513 30),Z2879,(R (R Z6840 u4 4) u68 68),(R u30 Z1513 30)⟩⟩,⟨⟨Z481,(R u37 Z1970 37),Z3746,(R (R Z7575 u21 21) u85 85)⟩,⟨Z759,(R (R Z2429 u103 103) u109 109),Z5587,Z759⟩,⟨(R Z1147 u94 94),Z2660,(R (R Z6762 u4 4) u68 68),(R Z1147 u94 94)⟩,⟨Z1606,(R u121 Z3132 121),(R (R Z6862 u4 4) u68 68),Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1734 u38 38),(R Z3259 u123 123),Z6900⟩,⟨Z640,(R u108 Z2158 108),Z3868,Z7807⟩,⟨(R Z829 u72 72),(R u108 Z2474 108),(R Z5849 u120 120),(R Z829 u72 72)⟩,⟨Z1347,(R Z2779 u38 38),(R (R Z6794 u4 4) u68 68),Z1347⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z1830,Z3380,Z7030⟩,⟨(R u30 Z681 30),(R u108 Z2267 108),Z5193,(R u30 Z681 30)⟩,⟨Z1002,Z2577,(R (R Z6725 u4 4) u68 68),Z1002⟩,⟨(R u91 Z1428 91),Z2865,(R (R (R (R Z6816 u4 4) u21 21) u68 68) u85 85),(R u91 Z1428 91)⟩⟩,⟨⟨(R u8 Z363 8),(R u102 (R u101 Z1935 101) 102),Z3661,(R (R Z7328 u21 21) u85 85)⟩,⟨(R Z721 u94 94),Z2345,(R Z5412 u120 120),(R Z721 u94 94)⟩,⟨(R u30 Z1110 30),(R Z2642 u123 123),(R (R Z6744 u4 4) u68 68),(R u30 Z1110 30)⟩,⟨Z1553,(R u121 Z2939 121),(R (R Z6848 u4 4) u68 68),Z1553⟩⟩,⟨⟨Z507,Z2011,Z3754,(R (R Z7619 u21 21) u85 85)⟩,⟨Z765,(R (R Z2434 u103 103) u109 109),(R Z5689 u120 120),Z765⟩,⟨Z1182,Z2664,(R (R Z6767 u4 4) u68 68),Z1182⟩,⟨Z1640,Z3172,(R (R Z6872 u4 4) u68 68),Z1640⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1651,(R Z3209 u94 94),(R (R Z6877 u4 4) u68 68)⟩,⟨(R u27 Z518 27),(R Z2032 u38 38),Z3813,Z7663⟩,⟨(R u8 Z785 8),Z2443,(R Z5775 u120 120),(R u8 Z785 8)⟩,⟨(R Z1196 u85 85),(R Z2695 u120 120),(R (R Z6775 u4 4) u68 68),(R Z1196 u85 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1786,Z3288,Z6927⟩,⟨(R (R Z668 u69 69) u109 109),(R u108 Z2203 108),Z4935,Z7833⟩,⟨Z930,Z2485,(R Z5871 u120 120),Z930⟩,⟨(R u91 Z1387 91),Z2830,(R (R Z6803 u4 4) u68 68),(R u91 Z1387 91)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R u108 Z1858 108),Z3460,Z7077⟩,⟨(R u30 Z687 30),(R u37 Z2278 37),Z5320,(R u30 Z687 30)⟩,⟨Z1028,Z2587,(R (R Z6730 u4 4) u68 68),Z1028⟩,⟨(R u30 Z1501 30),Z2872,(R (R Z6823 u4 4) u68 68),(R u30 Z1501 30)⟩⟩,⟨⟨Z406,(R u102 (R u101 Z1940 101) 102),Z3690,Z7474⟩,⟨Z749,(R Z2355 u38 38),Z5452,Z749⟩,⟨(R u30 Z1115 30),Z2653,(R (R (R (R Z6751 u4 4) u21 21) u68 68) u85 85),(R u30 Z1115 30)⟩,⟨(R u91 Z1590 91),(R (R Z3076 u44 44) u59 59),(R (R Z6854 u4 4) u68 68),(R u91 Z1590 91)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1656 u94 94),(R Z3236 u59 59),(R (R Z6881 u4 4) u68 68)⟩,⟨(R (R Z589 u4 4) u44 44),Z2117,Z3822,Z7744⟩,⟨Z806,(R Z2458 u44 44),Z5780,Z806⟩,⟨(R Z1248 u72 72),(R u37 Z2714 37),(R (R Z6785 u4 4) u68 68),(R Z1248 u72 72)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1813 u97 97) u103 103),Z3337,(R (R Z6959 u21 21) u85 85)⟩,⟨Z673,(R u108 Z2254 108),(R Z5053 u120 120),Z673⟩,⟨Z934,Z2547,(R (R Z6716 u4 4) u68 68),Z934⟩,⟨(R u91 Z1421 91),(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R (R (R Z6808 u4 4) u21 21) u68 68) u85 85),(R u91 Z1421 91)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R u37 Z1880 37),Z3633,Z7165⟩,⟨(R u30 Z691 30),(R u37 Z2291 37),Z5377,(R u30 Z691 30)⟩,⟨(R Z1039 u68 68),Z2594,(R (R (R (R Z6735 u4 4) u21 21) u68 68) u85 85),(R Z1039 u68 68)⟩,⟨(R u30 Z1507 30),Z2876,(R (R Z6827 u4 4) u68 68),(R u30 Z1507 30)⟩⟩,⟨⟨(R u65 Z443 65),(R u37 Z1961 37),Z3707,(R (R Z7493 u21 21) u85 85)⟩,⟨Z755,Z2404,(R Z5490 u120 120),Z755⟩,⟨(R Z1144 u85 85),Z2657,(R (R Z6759 u4 4) u68 68),(R Z1144 u85 85)⟩,⟨(R u91 Z1597 91),(R u108 Z3098 108),(R (R Z6859 u4 4) u68 68),(R u91 Z1597 91)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z1712,Z3251,Z6895⟩,⟨(R u108 Z604 108),(R u108 Z2147 108),Z3854,Z7789⟩,⟨(R Z825 u72 72),Z2469,(R Z5834 u120 120),(R Z825 u72 72)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z2776 u38 38),(R (R Z6791 u4 4) u68 68),(R (R Z1253 u72 72) u120 120)⟩⟩,⟨⟨(R Z139 u68 68),Z1819,Z3375,Z7025⟩,⟨Z678,(R u108 Z2258 108),(R Z5174 u120 120),Z678⟩,⟨(R u91 Z973 91),Z2560,(R (R Z6721 u4 4) u68 68),(R u91 Z973 91)⟩,⟨(R u91 Z1425 91),Z2862,(R (R (R (R Z6813 u4 4) u21 21) u68 68) u85 85),(R u91 Z1425 91)⟩⟩,⟨⟨(R u8 Z356 8),(R u102 (R u101 Z1932 101) 102),Z3641,Z7289⟩,⟨Z702,Z2339,Z5405,Z702⟩,⟨(R u30 Z1106 30),Z2630,(R (R Z6740 u4 4) u68 68),(R u30 Z1106 30)⟩,⟨(R u30 Z1515 30),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z6843 u4 4) u68 68),(R u30 Z1515 30)⟩⟩,⟨⟨Z484,(R u37 Z1971 37),Z3747,(R (R Z7601 u21 21) u85 85)⟩,⟨Z760,(R (R Z2430 u103 103) u109 109),Z5596,Z760⟩,⟨Z1148,Z2661,(R (R Z6764 u4 4) u68 68),Z1148⟩,⟨(R u30 Z1620 30),(R u121 Z3138 121),(R (R Z6869 u4 4) u68 68),(R u30 Z1620 30)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1735 u38 38),(R Z3260 u123 123),Z6901⟩,⟨Z643,Z2170,Z3880,Z7810⟩,⟨(R u65 Z866 65),(R u108 Z2478 108),(R Z5857 u120 120),(R u65 Z866 65)⟩,⟨(R (R Z1355 u89 89) u94 94),(R u102 Z2799 102),(R (R Z6798 u4 4) u68 68),(R (R Z1355 u89 89) u94 94)⟩⟩,⟨⟨Z247,(R u108 Z1846 108),Z3417,Z7047⟩,⟨Z682,(R u108 Z2271 108),Z5266,Z682⟩,⟨Z1016,Z2580,(R (R Z6726 u4 4) u68 68),Z1016⟩,⟨(R u91 Z1429 91),Z2867,(R (R (R (R Z6817 u4 4) u21 21) u68 68) u85 85),(R u91 Z1429 91)⟩⟩,⟨⟨(R u8 Z367 8),(R u102 (R u101 Z1936 101) 102),Z3663,Z7375⟩,⟨(R Z722 u94 94),(R Z2350 u38 38),Z5431,(R Z722 u94 94)⟩,⟨Z1111,(R Z2644 u123 123),(R (R Z6745 u4 4) u68 68),Z1111⟩,⟨(R u27 Z1565 27),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z6850 u4 4) u68 68),(R u27 Z1565 27)⟩⟩,⟨⟨Z508,(R u8 Z2021 8),Z3756,(R (R Z7623 u21 21) u85 85)⟩,⟨Z768,Z2435,Z5710,Z768⟩,⟨Z1183,Z2665,(R (R Z6770 u4 4) u68 68),Z1183⟩,⟨Z1641,(R u30 Z3173 30),(R (R Z6873 u4 4) u68 68),Z1641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1652,(R Z3210 u94 94),(R (R Z6878 u4 4) u68 68)⟩,⟨(R u27 Z522 27),(R (R (R Z2062 u72 72) u103 103) u120 120),Z3814,Z7664⟩,⟨(R u8 Z794 8),Z2449,Z5776,(R u8 Z794 8)⟩,⟨Z1201,(R Z2698 u120 120),(R (R Z6779 u4 4) u68 68),Z1201⟩⟩,⟨⟨(R u65 Z70 65),Z1787,(R Z3314 u120 120),Z6940⟩,⟨(R (R Z669 u69 69) u109 109),(R u108 Z2205 108),Z4937,Z7839⟩,⟨Z931,(R u121 Z2516 121),(R (R Z6713 u4 4) u68 68),Z931⟩,⟨(R u91 Z1390 91),Z2831,(R (R Z6804 u4 4) u68 68),(R u91 Z1390 91)⟩⟩,⟨⟨Z300,(R u108 Z1861 108),Z3602,Z7079⟩,⟨(R u30 Z688 30),(R u37 Z2285 37),(R Z5323 u120 120),(R u30 Z688 30)⟩,⟨Z1030,Z2590,(R (R Z6731 u4 4) u68 68),Z1030⟩,⟨(R u30 Z1502 30),Z2873,(R (R Z6824 u4 4) u68 68),(R u30 Z1502 30)⟩⟩,⟨⟨(R u1 Z411 1),(R u102 (R u101 Z1941 101) 102),Z3691,Z7477⟩,⟨Z751,(R Z2378 u109 109),(R Z5460 u120 120),Z751⟩,⟨Z1133,Z2654,(R (R Z6752 u4 4) u68 68),Z1133⟩,⟨(R u91 Z1591 91),(R u108 Z3095 108),(R (R Z6855 u4 4) u68 68),(R u91 Z1591 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1658 u94 94),Z3241,Z6884⟩,⟨Z592,Z2135,Z3823,Z7771⟩,⟨Z807,(R Z2460 u44 44),(R Z5783 u120 120),Z807⟩,⟨(R (R Z1250 u72 72) u120 120),Z2753,(R (R Z6787 u4 4) u68 68),(R (R Z1250 u72 72) u120 120)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1814 u97 97) u103 103),Z3341,(R (R Z6968 u21 21) u85 85)⟩,⟨(R u30 Z674 30),(R u108 Z2255 108),(R Z5098 u120 120),(R u30 Z674 30)⟩,⟨Z935,Z2553,(R (R Z6717 u4 4) u68 68),Z935⟩,⟨(R u91 Z1422 91),(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R (R (R Z6809 u4 4) u21 21) u68 68) u85 85),(R u91 Z1422 91)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R u37 Z1881 37),Z3635,Z7182⟩,⟨Z698,Z2329,(R Z5378 u120 120),Z698⟩,⟨(R Z1040 u68 68),Z2621,(R (R Z6736 u4 4) u68 68),(R Z1040 u68 68)⟩,⟨(R u30 Z1509 30),Z2877,(R (R Z6828 u4 4) u68 68),(R u30 Z1509 30)⟩⟩,⟨⟨Z459,(R u37 Z1962 37),Z3742,Z7540⟩,⟨Z757,Z2406,(R Z5504 u120 120),Z757⟩,⟨(R (R Z1145 u85 85) u94 94),Z2658,(R (R Z6760 u4 4) u68 68),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u91 Z1598 91),(R Z3100 u123 123),(R (R Z6860 u4 4) u68 68),(R u91 Z1598 91)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1726,Z3257,Z6896⟩,⟨(R u108 Z610 108),(R u108 Z2156 108),Z3863,Z7791⟩,⟨(R Z827 u72 72),Z2470,Z5841,(R Z827 u72 72)⟩,⟨Z1307,(R Z2777 u38 38),(R (R Z6792 u4 4) u68 68),Z1307⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z1821,Z3376,Z7028⟩,⟨(R u30 Z679 30),(R u108 Z2260 108),(R Z5188 u120 120),(R u30 Z679 30)⟩,⟨(R u91 Z979 91),Z2570,(R (R Z6722 u4 4) u68 68),(R u91 Z979 91)⟩,⟨(R u91 Z1426 91),Z2863,(R (R (R (R Z6814 u4 4) u21 21) u68 68) u85 85),(R u91 Z1426 91)⟩⟩,⟨⟨(R u8 Z357 8),(R u102 (R u101 Z1933 101) 102),Z3642,Z7301⟩,⟨Z708,Z2341,(R Z5408 u120 120),Z708⟩,⟨Z1108,Z2632,(R (R Z6742 u4 4) u68 68),Z1108⟩,⟨(R u30 Z1518 30),(R u121 Z2931 121),(R (R Z6844 u4 4) u68 68),(R u30 Z1518 30)⟩⟩,⟨⟨Z485,(R u37 Z1972 37),Z3749,(R (R Z7609 u21 21) u85 85)⟩,⟨Z761,(R (R Z2432 u103 103) u109 109),Z5606,Z761⟩,⟨Z1180,Z2662,(R (R Z6765 u4 4) u68 68),Z1180⟩,⟨(R u30 Z1621 30),(R u121 Z3144 121),(R (R Z6870 u4 4) u68 68),(R u30 Z1621 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1737 u38 38),(R Z3262 u123 123),Z6911⟩,⟨Z650,(R u108 Z2197 108),Z3881,Z7811⟩,⟨(R (R Z878 u85 85) u89 89),(R u108 Z2479 108),(R Z5858 u120 120),(R (R Z878 u85 85) u89 89)⟩,⟨(R u91 Z1379 91),(R (R Z2801 u117 117) u120 120),(R (R Z6800 u4 4) u68 68),(R u91 Z1379 91)⟩⟩,⟨⟨(R u8 Z261 8),Z1847,Z3437,Z7058⟩,⟨Z684,(R u108 Z2272 108),(R Z5294 u120 120),Z684⟩,⟨Z1019,Z2581,(R (R Z6727 u4 4) u68 68),Z1019⟩,⟨(R (R (R Z1494 u85 85) u89 89) u94 94),Z2868,(R (R Z6819 u4 4) u68 68),(R (R (R Z1494 u85 85) u89 89) u94 94)⟩⟩,⟨⟨(R u8 Z368 8),(R u102 (R u101 Z1937 101) 102),Z3666,Z7376⟩,⟨Z724,(R Z2351 u38 38),Z5432,Z724⟩,⟨(R u30 Z1112 30),(R Z2646 u123 123),(R (R Z6746 u4 4) u68 68),(R u30 Z1112 30)⟩,⟨(R u27 Z1572 27),(R u57 Z2949 57),(R (R Z6851 u4 4) u68 68),(R u27 Z1572 27)⟩⟩,⟨⟨Z509,(R u8 Z2029 8),Z3758,(R (R Z7625 u21 21) u85 85)⟩,⟨Z773,Z2437,(R Z5734 u120 120),Z773⟩,⟨Z1184,Z2666,(R (R Z6771 u4 4) u68 68),Z1184⟩,⟨Z1642,(R u30 Z3174 30),(R (R Z6874 u4 4) u68 68),Z1642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1653 u94 94),Z3211,(R (R Z6879 u4 4) u68 68)⟩,⟨(R u91 Z555 91),(R u57 Z2070 57),Z3816,Z7665⟩,⟨(R u8 Z795 8),Z2450,Z5777,(R u8 Z795 8)⟩,⟨Z1229,(R Z2699 u120 120),(R (R (R (R Z6780 u4 4) u21 21) u68 68) u85 85),Z1229⟩⟩,⟨⟨Z88,Z1788,(R Z3315 u120 120),Z6941⟩,⟨(R (R Z670 u69 69) u109 109),(R u108 Z2251 108),(R Z4962 u120 120),(R (R Z670 u69 69) u109 109)⟩,⟨Z932,(R (R Z2537 u97 97) u117 117),(R (R Z6714 u4 4) u68 68),Z932⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2850,(R (R Z6805 u4 4) u68 68),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R Z1867 u68 68),Z3613,(R (R Z7106 u21 21) u85 85)⟩,⟨Z689,(R u37 Z2287 37),Z5326,Z689⟩,⟨Z1033,Z2592,(R (R Z6732 u4 4) u68 68),Z1033⟩,⟨(R u30 Z1504 30),Z2874,(R (R Z6825 u4 4) u68 68),(R u30 Z1504 30)⟩⟩,⟨⟨(R u65 Z437 65),(R u37 Z1959 37),Z3692,Z7478⟩,⟨Z752,Z2382,Z5462,Z752⟩,⟨Z1134,Z2655,(R (R Z6756 u4 4) u68 68),Z1134⟩,⟨(R u91 Z1592 91),Z3096,(R (R Z6857 u4 4) u68 68),(R u91 Z1592 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u37 (R u1 Z1666 1) 37),Z3245,Z6885⟩,⟨(R u108 Z598 108),(R Z2140 u44 44),Z3824,Z7773⟩,⟨Z809,(R u108 Z2466 108),(R Z5785 u120 120),Z809⟩,⟨(R (R Z1251 u72 72) u120 120),Z2758,(R (R Z6788 u4 4) u68 68),(R (R Z1251 u72 72) u120 120)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1815 u97 97),Z3372,Z6974⟩,⟨Z676,(R u108 Z2256 108),Z5146,Z676⟩,⟨(R u91 Z967 91),Z2557,(R (R (R (R Z6718 u4 4) u21 21) u68 68) u85 85),(R u91 Z967 91)⟩,⟨(R u91 Z1423 91),Z2860,(R (R (R (R Z6810 u4 4) u21 21) u68 68) u85 85),(R u91 Z1423 91)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R u37 Z1885 37),Z3637,Z7207⟩,⟨Z699,Z2335,Z5379,Z699⟩,⟨(R Z1041 u68 68),Z2626,(R (R Z6738 u4 4) u68 68),(R Z1041 u68 68)⟩,⟨(R u30 Z1511 30),Z2878,(R (R Z6839 u4 4) u68 68),(R u30 Z1511 30)⟩⟩,⟨⟨Z472,(R u37 Z1969 37),Z3743,Z7562⟩,⟨Z758,Z2418,(R Z5505 u120 120),Z758⟩,⟨(R (R Z1146 u85 85) u94 94),Z2659,(R (R Z6761 u4 4) u68 68),(R (R Z1146 u85 85) u94 94)⟩,⟨Z1603,(R u57 Z3111 57),(R (R Z6861 u4 4) u68 68),Z1603⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1733 u38 38),(R Z3258 u123 123),Z6898⟩,⟨Z618,(R u108 Z2157 108),Z3866,Z7806⟩,⟨(R Z828 u72 72),Z2471,(R Z5848 u120 120),(R Z828 u72 72)⟩,⟨(R u30 Z1324 30),(R Z2778 u38 38),(R (R (R (R Z6793 u4 4) u21 21) u68 68) u85 85),(R u30 Z1324 30)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z1824,Z3378,Z7029⟩,⟨Z680,(R u108 Z2266 108),(R Z5189 u120 120),Z680⟩,⟨(R u91 Z980 91),Z2571,(R (R Z6723 u4 4) u68 68),(R u91 Z980 91)⟩,⟨(R u91 Z1427 91),Z2864,(R (R (R (R Z6815 u4 4) u21 21) u68 68) u85 85),(R u91 Z1427 91)⟩⟩,⟨⟨(R u8 Z362 8),(R u102 (R u101 Z1934 101) 102),Z3644,Z7312⟩,⟨Z710,Z2342,Z5409,Z710⟩,⟨(R u30 Z1109 30),Z2639,(R (R Z6743 u4 4) u68 68),(R u30 Z1109 30)⟩,⟨(R u30 Z1526 30),(R u121 Z2932 121),(R (R Z6845 u4 4) u68 68),(R u30 Z1526 30)⟩⟩,⟨⟨Z506,(R u37 Z1973 37),Z3750,(R (R Z7610 u21 21) u85 85)⟩,⟨Z764,(R Z2433 u103 103),Z5661,Z764⟩,⟨Z1181,Z2663,(R (R (R (R Z6766 u4 4) u21 21) u68 68) u85 85),Z1181⟩,⟨(R u30 Z1622 30),Z3158,(R (R Z6871 u4 4) u68 68),(R u30 Z1622 30)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1762 u97 97),(R Z3263 u123 123),Z6917⟩,⟨(R Z665 u69 69),(R u108 Z2198 108),Z3891,Z7812⟩,⟨Z883,(R u108 Z2480 108),(R Z5863 u120 120),Z883⟩,⟨(R u91 Z1380 91),Z2806,(R (R Z6801 u4 4) u68 68),(R u91 Z1380 91)⟩⟩,⟨⟨(R Z272 u38 38),(R u108 Z1849 108),Z3441,Z7062⟩,⟨(R u30 Z685 30),(R u108 Z2274 108),Z5315,(R u30 Z685 30)⟩,⟨Z1022,Z2582,(R (R Z6728 u4 4) u68 68),Z1022⟩,⟨(R (R (R Z1495 u85 85) u89 89) u94 94),Z2870,(R (R Z6820 u4 4) u68 68),(R (R (R Z1495 u85 85) u89 89) u94 94)⟩⟩,⟨⟨(R u8 Z369 8),(R u102 (R u101 Z1938 101) 102),Z3668,Z7383⟩,⟨Z739,(R Z2353 u38 38),Z5441,Z739⟩,⟨(R u30 Z1113 30),Z2647,(R (R Z6747 u4 4) u68 68),(R u30 Z1113 30)⟩,⟨(R u91 Z1585 91),(R u121 Z2976 121),(R (R Z6852 u4 4) u68 68),(R u91 Z1585 91)⟩⟩,⟨⟨Z510,(R u8 Z2030 8),Z3810,(R (R Z7628 u21 21) u85 85)⟩,⟨Z777,Z2438,(R Z5770 u120 120),Z777⟩,⟨Z1193,Z2667,(R (R Z6773 u4 4) u68 68),Z1193⟩,⟨Z1649,(R u30 Z3178 30),(R (R Z6875 u4 4) u68 68),Z1649⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12400 ok12400)
