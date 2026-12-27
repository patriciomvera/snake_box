import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s15013 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 14765654058) (lf 286727) (lf 286727)) (lf 139100905971869) (lf 958547) (lf 1035935127954047016)) (node (lf 963857191810515078) (lf 1794243) (lf 14020102025499227619388) (lf 1080973874818842696)) (node (lf 11342766245) (lf 139103322218715) (lf 141304358904001) (lf 9371729708147047514152)) (node (lf 33538661720085) (lf 7584145509) (lf 3539297) (lf 1071955127135223822))) (node (node (node (lf 2483200005) (lf 1071964476071067708) (lf 2483200005) (lf 2483200005)) (lf 12819325103) (lf 2007157) (lf 131954482970736)) (node (lf 121508719730837) (lf 123159329751240) (lf 139104127525053) (lf 1117010368419266646)) (node (lf 1062952877965025444) (lf 8265145767599913156766) (lf 9482770504547611443392) (lf 1135009372222488634)) (node (lf 1515687) (lf 16040960235) (lf 3441021) (lf 129754386006064))) (node (node (node (lf 11275387012) (lf 1071978771064406110) (lf 11275387012) (lf 11275387012)) (lf 12953559217) (lf 16443547861) (lf 878307492533633076)) (node (lf 15101075613) (lf 14295802005) (lf 140203773386943) (lf 1080990367493259366)) (node (lf 1071961176731410574) (lf 17248821469) (lf 3457321) (lf 8412616113201252728878)) (node (lf 8120705081) (lf 69826572574767) (lf 123158389325848) (lf 15839396019))) (node (node (lf 10134659219) (lf 8486466157489772093634) (lf 1153058410315284664) (lf 1135014320964337722)) (node (lf 8412490009117514285188) (lf 16711950549) (lf 70926889590897) (lf 837768497206870068)) (node (lf 132504104607919) (lf 134705543946405) (lf 3375425) (lf 8855337974269622157364)) (node (lf 35738222026805) (lf 70926084202545) (lf 136352529350776) (lf 1153035863346642958)))) (node (node (node (node (lf 1204357) (lf 129755526856752) (lf 1204357) (lf 1204357)) (lf 9298023808193998979228) (lf 2056437) (lf 1144021519011135528)) (node (lf 153935386189846) (lf 14027448519) (lf 139105067180253) (lf 963886881576763476)) (node (lf 12416589993) (lf 139103053717661) (lf 141304224751809) (lf 8486529186987256873000)) (node (lf 103916265447573) (lf 8121098343) (lf 3342703) (lf 114361223118884))) (node (node (node (lf 13221798021) (lf 129755661238342) (lf 13221798021) (lf 13221798021)) (lf 17114325167) (lf 8389566565) (lf 878300895061114926)) (node (lf 10671579279) (lf 5839167571) (lf 9445872513899808129212) (lf 1035951072684589152)) (node (lf 61026184060943) (lf 1843297) (lf 3514795) (lf 1144046258291196016)) (node (lf 1564839) (lf 139104396091621) (lf 3441023) (lf 16577593540))) (node (node (lf 13423149188) (lf 17248559281) (lf 1040503) (lf 1026927929504596020)) (node (lf 15033958558) (lf 14967038163) (lf 9445881518900173848766) (lf 1117024662070427760)) (node (lf 35737416622121) (lf 6913040483) (lf 3309867) (lf 9371846805035894243374)) (node (lf 16711622837) (lf 140203907735783) (lf 136352529055768) (lf 936838891976294414))) (node (node (lf 46732801155093) (lf 1646665) (lf 8523833403) (lf 1008911878976176192)) (node (lf 6912548903) (lf 136354475983060) (lf 70926889525313) (lf 1135009371148746810)) (node (lf 132504104607913) (lf 1099004218327990436) (lf 3547567) (lf 8486529204579442917448)) (node (lf 1423172670715281460) (lf 132507192107185) (lf 954870333990141982) (lf 129755526627348)))) (node (node (node (node (lf 1335431) (lf 120960239140912) (lf 1335431) (lf 1335431)) (lf 4228341807) (lf 2056439) (lf 107214867365946)) (node (lf 102815008792731) (lf 16040714439) (lf 141304224719069) (lf 1080980471888609364)) (node (lf 163831125205026) (lf 1135028616763703452) (lf 141303956250849) (lf 1035923583350390830)) (node (lf 9002857885867424759956) (lf 6912811049) (lf 3424633) (lf 13960110122))) (node (node (node (lf 1368199) (lf 130855843954798) (lf 1368199) (lf 1368199)) (lf 11806208975238779568176) (lf 7852433461) (lf 1026927929101942830)) (node (lf 14966579351) (lf 186924762046546) (lf 70927023726687) (lf 1135030264486920288)) (node (lf 105015240155279) (lf 15101321425) (lf 3408153) (lf 7379508373079091216430)) (node (lf 2023591) (lf 1135039063399416036) (lf 107213658325016) (lf 130855038509166))) (node (node (lf 3154370575) (lf 1728707) (lf 2089207) (lf 1135014320561684532)) (node (lf 1351717) (lf 14430036119) (lf 70927023841377) (lf 1144050654123114616)) (node (lf 4362477609) (lf 1876069) (lf 3424565) (lf 9150611976940543574062)) (node (lf 33539064422427) (lf 9372026984762366017710) (lf 107214061928494) (lf 882808890587578382))) (node (node (lf 954862087519248530) (lf 14027399365) (lf 16980598971) (lf 1080971125838446656)) (node (lf 11342766215) (lf 14832853203) (lf 70926620958785) (lf 6862972514117985091624)) (node (lf 1080969475564880040) (lf 7449927751) (lf 3490133) (lf 806234502782550030)) (node (lf 139100906021021) (lf 141303419347121) (lf 1144021518340046878) (lf 882808892063973412)))) (node (node (node (node (lf 1597579) (lf 1071986465498316848) (lf 1597579) (lf 1597579)) (lf 12953575611) (lf 2056371) (lf 117660831809622)) (node (lf 14832345243) (lf 16040714383) (lf 141304224522429) (lf 1008923977362178134)) (node (lf 130304812884133) (lf 69825498701855) (lf 9482770506747171700960) (lf 900818893063913524)) (node (lf 516119) (lf 8120999977) (lf 3187075) (lf 135802840809520))) (node (node (node (lf 13355835527) (lf 140753327652992) (lf 13355835527) (lf 13355835527)) (lf 12953575613) (lf 16712114357) (lf 1116999921649516590)) (node (lf 8191210140077751713934) (lf 14832804037) (lf 141304358985967) (lf 1080989267981631588)) (node (lf 131404458745999) (lf 15101305041) (lf 3244315) (lf 8412580084404233699374)) (node (lf 3825639449) (lf 1135039063399366828) (lf 107214866432024) (lf 135803646296134))) (node (node (lf 927837191354310794) (lf 8412670170696942895236) (lf 13872528070710259515448) (lf 1026927929907249210)) (node (lf 125905692598437) (lf 15101255881) (lf 70927023808577) (lf 94568604467230)) (node (lf 97318524526761) (lf 125909316706469) (lf 3359031) (lf 9298194936729743179822)) (node (lf 9224227824150620029082) (lf 9372022478413690945710) (lf 116561320050772) (lf 936857583674245134))) (node (node (lf 2080579607) (lf 1695939) (lf 16846250171) (lf 1144019867797536832)) (node (lf 15503515783) (lf 16846151899) (lf 141304359002337) (lf 8412499016312405999656)) (node (lf 1482931) (lf 1108016365720846502) (lf 3490135) (lf 891811142040076302)) (node (lf 139101174472877) (lf 1085498367919390896) (lf 900827139132686376) (lf 114361020842026))))) (node (node (node (node (node (lf 1161947396767268868) (lf 882808892869279792) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 139100905906333) (lf 958515) (lf 1080971124227833896)) (node (lf 153933305790484) (lf 1925315) (lf 141304224768237) (lf 1117002671837872200)) (node (lf 11879653543) (lf 139103053766813) (lf 141304358772929) (lf 8412616109902717845544)) (node (lf 93091568025198314593337380) (lf 8121016421) (lf 3539301) (lf 806241101328810020))) (node (node (node (lf 1220741) (lf 120960239239228) (lf 1220741) (lf 1220741)) (lf 12819325087) (lf 8389599349) (lf 136352529481848)) (node (lf 990895282651873428) (lf 131955422773448) (lf 9445872513900345131228) (lf 1135024766928781398)) (node (lf 1433647) (lf 9371954918371161194654) (lf 9482761497348356702400) (lf 1116998272247857216)) (node (lf 2023609) (lf 15906726115) (lf 3359103) (lf 1071955129416925232))) (node (node (node (lf 13422870660) (lf 130857723101294) (lf 13422870660) (lf 13422870660)) (lf 17248559293) (lf 16443547829) (lf 954870335466537012)) (node (lf 15033680028) (lf 9003002017000365523092) (lf 9445881521099734106334) (lf 1117019164512288870)) (node (lf 8781505959783715618958) (lf 17248821457) (lf 3506473) (lf 8486403089496225153070)) (node (lf 8120639513) (lf 69826438291503) (lf 125357412614168) (lf 130855843815534))) (node (node (lf 10403111059) (lf 7896134315035445444742) (lf 2056315) (lf 1144021520219095098)) (node (lf 8412526037914533249156) (lf 16711852233) (lf 70926889590881) (lf 864790094971142196)) (node (lf 106114751766697) (lf 1099008066820260036) (lf 3408193) (lf 9150485879449511854132)) (node (lf 68723839311931) (lf 8657969201) (lf 138551552606332) (lf 882802293920366612)))) (node (node (node (node (lf 1597573) (lf 1071964475265761328) (lf 1597573) (lf 1597573)) (lf 4362592315) (lf 2007267) (lf 95669055479854)) (node (lf 153935386189844) (lf 14966989007) (lf 139105067180221) (lf 1008922877850550356)) (node (lf 828759099802173604) (lf 1135030266232520916) (lf 141304224686305) (lf 9150611973642008690728)) (node (lf 134702859460773) (lf 7584145449) (lf 3482023) (lf 135803646017572))) (node (node (node (lf 4764852231) (lf 14765654212) (lf 4764852231) (lf 4764852231)) (lf 17114325151) (lf 8389566549) (lf 878307492130979886)) (node (lf 12819095707) (lf 14430150867) (lf 9335178535360133824700) (lf 1080987068958376032)) (node (lf 61026049810447) (lf 23623114846) (lf 3547567) (lf 1135043457082949752)) (node (lf 1564823) (lf 132507057823917) (lf 3506559) (lf 14765555891))) (node (node (lf 1171595) (lf 9445602264933595545776) (lf 974951) (lf 1035935128759353396)) (node (lf 15033958556) (lf 14430134471) (lf 9408965512754617893054) (lf 1135039060579942512)) (node (lf 3288719401) (lf 15504023779) (lf 3326251) (lf 8412724199592309817390)) (node (lf 12953526441) (lf 140203907735727) (lf 138551552344088) (lf 114358739091470))) (node (node (lf 117110136348821) (lf 13490512069) (lf 17114833147) (lf 1008913531800387648)) (node (lf 6912598055) (lf 136354475983048) (lf 70926889394241) (lf 1135012669683630144)) (node (lf 864788446912544936) (lf 9003074083391570215076) (lf 3211591) (lf 9150611991234194735176)) (node (lf 139101174472891) (lf 141303419363505) (lf 1008913529518686238) (lf 120960238911508)))) (node (node (node (node (lf 1597575) (lf 129756332163120) (lf 1597575) (lf 1597575)) (lf 8523341883) (lf 2023635) (lf 107215270019136)) (node (lf 8043492070650799079562) (lf 13893165199) (lf 141304224719037) (lf 1117009268907638868)) (node (lf 103915728511141) (lf 1135030266232471708) (lf 141303956250817) (lf 1116988376643207214)) (node (lf 9002839869819446395028) (lf 8121098341) (lf 3449251) (lf 15839158314))) (node (node (node (lf 1630343) (lf 140751448604800) (lf 1630343) (lf 1630343)) (lf 96718788228421268288241712) (lf 16980582645) (lf 1035923581135798318)) (node (lf 12819095695) (lf 1531287650685304852) (lf 115457138711704186634747998) (lf 1144037459983581280)) (node (lf 131404458762415) (lf 17248821471) (lf 3424537) (lf 8412526041208705155118)) (node (lf 9076653869361316282518) (lf 1080994218402152620) (lf 13087637528) (lf 135805659545710))) (node (node (lf 783713206178758790) (lf 1859779) (lf 2023655) (lf 1144021519816441908)) (node (lf 55528894308389) (lf 9076798001593970114710) (lf 70927023841345) (lf 1144050657881211000)) (node (lf 7583703081) (lf 1603345245797105700) (lf 3473717) (lf 9298185929530488422446)) (node (lf 138001528627387) (lf 8855513644349823500462) (lf 107214464581684) (lf 114362363789326))) (node (node (lf 954862087049461892) (lf 14027399365) (lf 17114816747) (lf 1116998270033264704)) (node (lf 15503532199) (lf 16846135515) (lf 70926084087873) (lf 7084333443002902364200)) (node (lf 1080969475564863656) (lf 131407143526599) (lf 3539285) (lf 98415820488718)) (node (lf 106115557138589) (lf 132507057660081) (lf 107213927809064) (lf 114362363969572)))) (node (node (node (node (lf 1597587) (lf 891820490975920188) (lf 1597587) (lf 1597587)) (lf 12953575599) (lf 1859795) (lf 123158389948512)) (node (lf 12684861589) (lf 8781650092566125265038) (lf 139104664527069) (lf 1026938375871692886)) (node (lf 103365905588388) (lf 140202833862815) (lf 9482770506747171700928) (lf 1035926881885274164)) (node (lf 93696104730989123072213014) (lf 6778593321) (lf 3219847) (lf 891811144321777712))) (node (node (node (lf 13355901063) (lf 120960239321158) (lf 13355901063) (lf 13355901063)) (lf 12953575601) (lf 16980549861) (lf 1135014320159031342)) (node (lf 12953313437) (lf 16443482325) (lf 141304358985951) (lf 1117018065000661092)) (node (lf 855780697969049742) (lf 17248821469) (lf 3293467) (lf 8486367060699206123566)) (node (lf 8120639541) (lf 1957999) (lf 107215269134360) (lf 129755661099078))) (node (node (lf 7600842271574514024582) (lf 1026937276495052932) (lf 17249018101) (lf 1035935129162006586)) (node (lf 125906229469349) (lf 16711950551) (lf 70927023743073) (lf 98967590502452)) (node (lf 132503030849709) (lf 134706081079493) (lf 3178813) (lf 9371981913024715604014)) (node (lf 1126003273486450842) (lf 1974385) (lf 123158389817440) (lf 120960238862350))) (node (node (lf 5838675991) (lf 1794255) (lf 16846119099) (lf 1144021520621748288)) (node (lf 1384489) (lf 14967070875) (lf 141304359002305) (lf 8486285992607378423848)) (node (lf 1532083) (lf 1108012517094375590) (lf 3375457) (lf 114361222938638)) (node (lf 139101174472861) (lf 9445818464107209818288) (lf 954870334661230632) (lf 108864805060650))))) (node (node (node (node (node (lf 1106053) (lf 891820490170613808) (lf 1106053) (lf 1106053)) (lf 9298023808194401697964) (lf 679987) (lf 1116999921246863400)) (node (lf 1261038683667218452) (lf 1925339) (lf 141304224768221) (lf 1135017070347386952)) (node (lf 11879653541) (lf 123709890928797) (lf 141304224751857) (lf 8486403086197690269736)) (node (lf 93091568025198314593337364) (lf 6913040457) (lf 3211631) (lf 107764153352228))) (node (node (node (lf 1351813) (lf 129757137567804) (lf 1351813) (lf 1351813)) (lf 17114325179) (lf 8121131093) (lf 138551552737404)) (node (lf 1302559) (lf 131956429430990) (lf 9445872513900345131196) (lf 1144031966183538774)) (node (lf 26941189349391) (lf 9371954918371161129118) (lf 3227907) (lf 1135012670757371968)) (node (lf 1564851) (lf 16846266603) (lf 3383707) (lf 135802975191110))) (node (node (lf 109962438164612) (lf 12953526449) (lf 16443416757) (lf 963877534721294388)) (node (lf 123158188507292) (lf 12618104422856248672278) (lf 9445881521099734106302) (lf 1135033563021803622)) (node (lf 1071961176664227982) (lf 1843409) (lf 3162411) (lf 9150485876150976970798)) (node (lf 12953526453) (lf 1648379043718676526) (lf 126456924258328) (lf 140751448465536))) (node (node (lf 14161207443) (lf 8486430125394151096454) (lf 8523849851) (lf 954870336271843392)) (node (lf 8412526040113556504708) (lf 16711950537) (lf 70926889590849) (lf 1135006072613863476)) (node (lf 132503030833321) (lf 1099008066820260004) (lf 3440961) (lf 8855473082258443518004)) (node (lf 68723570860085) (lf 141303419363565) (lf 139651064234110) (lf 114362363838484)))) (node (node (node (node (lf 1138823) (lf 1153029268558577712) (lf 1138823) (lf 1138823)) (lf 4362592303) (lf 2007251) (lf 107214062059566)) (node (lf 155033153003538) (lf 14027448463) (lf 139105067049149) (lf 1026937276360065108)) (node (lf 163830319898658) (lf 1008927827197329564) (lf 141304224686273) (lf 9150620980841263448104)) (node (lf 6936804533563976614036) (lf 8121016393) (lf 3252619) (lf 98418102239274))) (node (node (node (lf 1171591) (lf 122059750932574) (lf 1171591) (lf 1171591)) (lf 1581121) (lf 8389566517) (lf 963877534318641198)) (node (lf 14966579355) (lf 8043744303020015894674) (lf 9445872510601273245884) (lf 1117015862219309152)) (node (lf 97318524477583) (lf 193522637217886) (lf 3383707) (lf 1144050656337707128)) (node (lf 2023615) (lf 139104396091565) (lf 3539327) (lf 15839297715))) (node (node (lf 1269899) (lf 1614019) (lf 974935) (lf 1080971125033140276)) (node (lf 2885984291) (lf 14967038151) (lf 2105473) (lf 1144046259834699888)) (node (lf 4362477615) (lf 15369789603) (lf 3178801) (lf 8486511175887282241582)) (node (lf 16711688377) (lf 140203773452463) (lf 139651063988248) (lf 936845489046159374))) (node (node (lf 810733704834072708) (lf 14027399367) (lf 16980599019) (lf 1026927930309902400)) (node (lf 11342766243) (lf 136354475966664) (lf 70926621089889) (lf 783720904437121064)) (node (lf 1080961229026328744) (lf 1099008066820014244) (lf 3227975) (lf 9150620998433449492552)) (node (lf 139100906021045) (lf 132507191877809) (lf 1116999920575774750) (lf 936845489851465754)))) (node (node (node (node (lf 1204363) (lf 1071971072335527984) (lf 1204363) (lf 1204363)) (lf 8523341871) (lf 2023603) (lf 109964250415176)) (node (lf 8043618171440365453450) (lf 16040845519) (lf 141304224653533) (lf 1135023667417153620)) (node (lf 130304007577765) (lf 1826911) (lf 141303956119745) (lf 837768498280611892)) (node (lf 9002857884217955877012) (lf 7584129065) (lf 3506553) (lf 130853897093162))) (node (node (node (lf 10134610055) (lf 15839494340) (lf 10134610055) (lf 10134610055)) (lf 11806492703664705601592) (lf 16712114405) (lf 1035935128356700206)) (node (lf 14966579343) (lf 14832804051) (lf 115457138711704186634747966) (lf 1144037463741677664)) (node (lf 131403519221903) (lf 1843423) (lf 3490073) (lf 8486313017503677579310)) (node (lf 4362543157) (lf 1135039063399415980) (lf 107214061027352) (lf 140754065850496))) (node (node (lf 927828394254614662) (lf 954873085387358340) (lf 2023639) (lf 878307492936286266)) (node (lf 10773132748219717271556) (lf 14430150857) (lf 70927023808625) (lf 1144052856904466556)) (node (lf 7583834161) (lf 130307497681093) (lf 3506485) (lf 9371972905825460846638)) (node (lf 855787295844221082) (lf 9372026984762365821102) (lf 107214867234874) (lf 129755526578190))) (node (node (lf 954862087519248516) (lf 1646789) (lf 17114816731) (lf 1116999922857476160)) (node (lf 15503515811) (lf 14832853147) (lf 141304359002361) (lf 7379481348182792060968)) (node (lf 434227) (lf 131407143297191) (lf 3359063) (lf 806241099852414990)) (node (lf 139101174472885) (lf 141303419117745) (lf 878300894658461736) (lf 129755526758436)))) (node (node (node (node (lf 1597603) (lf 114362364166204) (lf 1597603) (lf 1597603)) (lf 12953575583) (lf 1859763) (lf 125357413204068)) (node (lf 14832345237) (lf 132506252353737) (lf 139104664527037) (lf 1035945575126450262)) (node (lf 129754989985965) (lf 140202699579551) (lf 9482770506747171569856) (lf 1135006073687605300)) (node (lf 1515699) (lf 8121098281) (lf 3391869) (lf 114361223217200))) (node (node (node (lf 13356032135) (lf 15839494352) (lf 13356032135) (lf 13356032135)) (lf 17248559295) (lf 16980549845) (lf 1144021519413788718)) (node (lf 15100797085) (lf 14832803989) (lf 141304358887615) (lf 1135032463510175844)) (node (lf 1071961176731410598) (lf 1843421) (lf 3178789) (lf 8855301942174068244526)) (node (lf 4362543145) (lf 69826572574823) (lf 116561319460888) (lf 14765654195))) (node (node (lf 401423) (lf 1630279) (lf 16712114361) (lf 1080971125435793466)) (node (lf 125906229502117) (lf 16711868617) (lf 70927023743041) (lf 102266125385786)) (node (lf 106114751783081) (lf 134706081079461) (lf 3244349) (lf 9372026949020989390894)) (node (lf 1126004372998078618) (lf 8657969263) (lf 125357413072996) (lf 129756331884558))) (node (node (lf 5838725143) (lf 1925327) (lf 9372081034554964132026) (lf 1026930679290298440)) (node (lf 3288670245) (lf 16846119067) (lf 141304358969585) (lf 9150368779262130241576)) (node (lf 1466531) (lf 1108016365720617126) (lf 3490145) (lf 135803645837326)) (node (lf 103915996946589) (lf 1153054011731607728) (lf 1008913530189774888) (lf 13960249386))))) (node (node (node (node (node (lf 1138821) (lf 114362364067888) (lf 1138821) (lf 1138821)) (lf 9298023808194401697948) (lf 2023669) (lf 1135014319756378152)) (node (lf 1261038683667218452) (lf 1053962173398139018) (lf 141304224768189) (lf 1144024269602144328)) (node (lf 12416524453) (lf 139103322218653) (lf 141304224751841) (lf 9150485872852442087464)) (node (lf 93091568007182266614972436) (lf 6913040425) (lf 3244399) (lf 135802840711204))) (node (node (node (lf 1613957) (lf 114362498449478) (lf 1613957) (lf 1613957)) (lf 12819226783) (lf 8121131061) (lf 139651064365182)) (node (lf 10671579287) (lf 131956429430984) (lf 9445872513900345000124) (lf 1026943873429831776)) (node (lf 61026184060971) (lf 9371954918370892693662) (lf 3318163) (lf 1144019870012129344)) (node (lf 1466535) (lf 16846282987) (lf 3408255) (lf 13960249523))) (node (node (lf 13423149190) (lf 17248559289) (lf 991351) (lf 1008913530995081268)) (node (lf 123158188507292) (lf 12618104422856248573974) (lf 9445881521099733975230) (lf 1144040762276560998)) (node (lf 1450033) (lf 2105569) (lf 3195179) (lf 9298059828740921819182)) (node (lf 12416622761) (lf 1648386740367253550) (lf 131954482479128) (lf 140753327513728))) (node (node (lf 1220629) (lf 8486466157489704943750) (lf 8389615675) (lf 963877535526600768)) (node (lf 1368103) (lf 123159665344712) (lf 70926889525345) (lf 864793393506025530)) (node (lf 132504104607917) (lf 1062975421309026468) (lf 3522881) (lf 9372026958916594040896)) (node (lf 68723839311925) (lf 132507192107217) (lf 878307491057238046) (lf 120959433605140)))) (node (node (node (node (lf 1204359) (lf 936857585955946544) (lf 1204359) (lf 1204359)) (lf 8523358271) (lf 2007219) (lf 107214464712756)) (node (lf 155035032051730) (lf 14966972615) (lf 141304224719085) (lf 1035944475614822484)) (node (lf 163831125229611) (lf 1135030266232520860) (lf 141304224555201) (lf 900815594529030190)) (node (lf 9002857885867424759972) (lf 8121016361) (lf 3375481) (lf 16577495082))) (node (node (node (lf 1237127) (lf 15839396036) (lf 1237127) (lf 1237127)) (lf 70922862567473) (lf 7852564533) (lf 1008913530592428078)) (node (lf 10671546511) (lf 1744981) (lf 2089087) (lf 1117015865977405536)) (node (lf 131403519221927) (lf 15101321437) (lf 3375385) (lf 1144052855360962684)) (node (lf 1368215) (lf 139104127590573) (lf 107212987154456) (lf 16577822916))) (node (node (lf 1171471) (lf 1630403) (lf 2040055) (lf 1116999922052169780)) (node (lf 1017911383462019235) (lf 14967038103) (lf 70927023841401) (lf 1135043458626453624)) (node (lf 7583703087) (lf 15504007331) (lf 3391797) (lf 8486529190285791756334)) (node (lf 16711622825) (lf 9372026984762366017742) (lf 107212988186654) (lf 8781442890692871716878))) (node (node (lf 954848892909928580) (lf 1646791) (lf 16980599003) (lf 1035935129564659776)) (node (lf 11745435815) (lf 14967087323) (lf 70926621089857) (lf 6641611585233067819048)) (node (lf 1080969475564880044) (lf 1892455) (lf 3391829) (lf 9150621013826612281444)) (node (lf 139100906021037) (lf 141303419347153) (lf 1135014319085289502) (lf 114362363887642)))) (node (node (node (node (lf 1335435) (lf 1153035865628344368) (lf 1335435) (lf 1335435)) (lf 8523341855) (lf 2056419) (lf 116561320181844)) (node (lf 10537361557) (lf 14966972559) (lf 141304224653501) (lf 1144030866671910996)) (node (lf 130304812916909) (lf 69825498701911) (lf 141303419248833) (lf 864790096044884020)) (node (lf 466967) (lf 8121000009) (lf 3539321) (lf 107764153450544))) (node (node (node (lf 11208351879) (lf 130857723002990) (lf 11208351879) (lf 11208351879)) (lf 11806492703664705568816) (lf 16712114389) (lf 1080971124630487086)) (node (lf 14966841503) (lf 14295916741) (lf 115457138711704186634616894) (lf 1035953271707844708)) (node (lf 131403384938639) (lf 17248821471) (lf 3522841) (lf 7379562416274619760686)) (node (lf 3825639465) (lf 1135037413930598572) (lf 107214463729688) (lf 114362498310214))) (node (node (lf 927837190347636870) (lf 1026930679425286276) (lf 2039929) (lf 1008913531397734458)) (node (lf 99517413531813) (lf 16711868629) (lf 70927023808609) (lf 783718697226534936)) (node (lf 11216124835161333678120) (lf 130307497681061) (lf 3522869) (lf 9150620984139798331438)) (node (lf 1126004373065261234) (lf 9372026984762097385646) (lf 107215269888064) (lf 1071964472984059918))) (node (node (lf 1237015) (lf 1712329) (lf 17114816699) (lf 1135014321366990912)) (node (lf 15503581351) (lf 14967070931) (lf 141304359002353) (lf 7822203205952626606120)) (node (lf 483379) (lf 1108016365720846534) (lf 3424599) (lf 846775145766289422)) (node (lf 106115557073053) (lf 1153054011731837104) (lf 878307491728326696) (lf 120960239042596)))) (node (node (node (node (lf 7158066364012550996100) (lf 129755526955068) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 17114341567) (lf 9224480056518695862450) (lf 126456924831846)) (node (lf 14832607389) (lf 1080987069898670280) (lf 139104664395965) (lf 1080981571400237142)) (node (lf 129754989961380) (lf 9371954918371161194702) (lf 9482770506746634698944) (lf 864793394579767354)) (node (lf 1564857) (lf 8120770601) (lf 3416479) (lf 135803646115888))) (node (node (node (lf 13490266247) (lf 130856649359470) (lf 13490266247) (lf 13490266247)) (lf 12953559225) (lf 16980549813) (lf 878304193998700596)) (node (lf 15101075615) (lf 16443416773) (lf 140204578824383) (lf 1144039662764933220)) (node (lf 1071953480082833550) (lf 15101305041) (lf 3227941) (lf 8265042160611307880494)) (node (lf 4362543129) (lf 62129856897071) (lf 117660831105048) (lf 16577691856))) (node (node (lf 1812111379) (lf 1468229558448218118) (lf 17249018041) (lf 1116999922454822970)) (node (lf 6641602578041397330052) (lf 15101239497) (lf 70927023611969) (lf 105564660269120)) (node (lf 132503030849705) (lf 130307497435301) (lf 3350935) (lf 8486403092794760036404)) (node (lf 1548349) (lf 7584210993) (lf 131954482839664) (lf 1071971070053826574))) (node (node (lf 14429708439) (lf 1695883) (lf 1711438235534573684) (lf 1035937878545055816)) (node (lf 10920724719606218145828) (lf 9224371956933029675162) (lf 141304358969537) (lf 9297942731852075089960)) (node (lf 1466515) (lf 9076870067985174806694) (lf 3514795) (lf 129754385727502)) (node (lf 139100905971885) (lf 1153054011597390000) (lf 1026927928699289640) (lf 130855037943850))))))
set_option maxRecDepth 524288 in
private def p15013 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x23e605a856891ef0e841ea48f5888623d20ecc47103b123d606e885e851f00cc127826f051d23ce0d7813c91e30d541ad841e85fb009c126889704aa0d542ce82bf05fa0a1a23bc29900a90896112847703ad23b612788ec859300f40d942ad85920ab2477c0ef027923b61d0824491d7072c0854823802222f240ec81d0572208a474c0b5052e229a473c299006e0c9c45348e5857a01c246dc341061d167e14c859e919f0ea41d78172874b0e941d1c3a3083d22f606f80e106ba064203ac0cd119d01c603a800900e104b624d8489025a22f420f45878742045446d458585261522292c02d04bf009c13a804280030f142c285870a8e1494429800104bd238e01680b3015e130402048e1891e107a46fc4950761157e013855e826f045409b403580aa00d40d948dd8742236e1f483b2918b0094462459d874a0e8c15fc2b7057e107a09bc02507d2041409b859d02e523660708011008123461ad83b7087a096a160c0270582234246bc43d094d228e014835f04ea095a2afc26b0066010a055c0ab012a157c45148d5801e010a469c0cd0219234613a8254919f04ac08648c5805a2312466c10506c309d4023435986b20d8420f408f80be023a465c37104bd232601288c4918f04140b948c5820a0102456c2490191212e0208171847605c22cfc1350a9116760b880408b1b0a44131457f8532229a2b4c13505320162260c103021206ca25bc29300720152226c02d00850b3614a84c0851f0a3c16642c5889a0b1225ac44d1095116622384588893112425b44b3889212ca0c1c449096905d60ba8182830f05d40c34233841608ca2afc17b115914de2b485368a97157c2a545798afe15e22b8c57f0ae115b62cf859c8007163400145258b1a15b2001c5250005225e013825684b3093412c484f88a6225a0a0c451028119ce280867286fb114c1be4095809a0252133c24f04cd0986127826080a7012c029405b8096016a261c451098507760bd81dc83b705ec0ed44cb88a2132a262c4510989024e0268092855b094415644c988a213220c8c17903210dee229837a908b114c422437f88a60dfa1bbc45306ed098e127826284b7093412d4257849a095a067c17d019d01560258054882b012c42742d388aa0b4a01bc299006d0de620a837891870a3445348c18a0a221a256c03300460bc61378042848b0a44143412d85e60bc2053c0ab014e06ca063c1090081018e02580a9095a031c007806304760914029812d0365164e25883c68573009c12682b90b2505c61228057805e015a09bc23b026605c202bc03103650126037800f0081011e0238005009100de0258037026e015a178c2f1083d22fe293853a915f147c457852084ab093412a48bd84a20a1a423c17b108d22ee335867b09ae19d223ac475098d22e603980a2916f00b4011804083b305ec0ec41d782f6075a2c9c27504a915de11584c68adf164c2bb405980960162298c5310add22d613b82a691670cfc15048b180ba1f62260c4c1064922be21984aa915b11c40eb48ab84a6107a454c2470191229e025802d00a90de60d3841d06f1229604f80ca890f121c249841e848f08f412381b282ff05fc0be801e864f02bc05981b286470c9c13d83228a5b1144112852c898f11442634259804e09d412c41d582f60752451c33d061d075611181d49143087c1254891868a224244fc2eb05ce13f42d2c43708c1168e2d285a2811b017c04645518b2615420c2c06903092276072810a913703bc09d819f02152266113813a912f03cc1bd48938436224a0c7c43b039605e40fa80db031d225610183b2912703bc0ae813a90cb113c432489184fe223e13b82a0911b0ad420f488b801a001c021488984520f2c0778144910f113c0e78864910b08a41e94871887621c2339c1cb043e05a412545578aae19ca33cc24b0352042a230c44f039e1182334c44f08c1155e33486788a5714ac2ab418582ea06122c5c45108d6130a2acc4530ab115062c58540910705ec23b81dc8d670eb425446798cf213c435948818aca16462c9859090ff10ec253487d811221ee2948594832b05e40ca466989ae1364334487988d6129243bc179038a064243ac3ad023921ce1d580e290e30ea4252486f88760ea41b184170945159e29585668a67164c299486d80ce0212435c44f08720724230408780d2021a298c59f0a6121a62a785308ab30d2c1bd454f8b3e153a296c477098d066e2968559033521460cd88510a5d219e29985930ac92196219846090c710640d94535859202c404045298a5214d2430c17b08a211dc20f485f82f2063a0c9c179032515d62d28574828311ac262413f827e06a40a0485d867a216e04e80ca895b0bd4049418d82f20632254c4ad081212a242cc17b08e2076a205c43d09550db61068237033621442b0436786ce102c1b646d188820d8a166c2cd04c51ab60d4824a858f11341634265849e0992339c6d10d5a137c3394599839603221bec0f306f9152602580568a8b16642a245278a4e152242bc3a1050d21561f982a48b370bdc20f45478b36151a429c127021921462d28558808b04140224849845611ac424453f8b1a14fa427c28d00ad213613e82a08afb15fc2be484b85520b12424c451063613e42634847844a11dc0ec43cd88a20f34422c0f706fd08ce0da81e10465) (q (ReplayFast.packedGroup 6 0xbf21a7c1d1021e156c0f440f581ea0d3c1bd4855837201a40c3435f86be24f23dac549044e01523d5c02d034e0694133813d04f215223cac09d11c91e3e095878c880b0e84202453b809614ea3c3c42d0ac7158c0ba47738f0e049c09487728f0f1e0409287948a7f14fc06a46eb822a1b9e08288d28b3f04d414c83a107d20f4a29dc02d00c50cee37581e50dcd0ad60e887fc851b110c20f42858676125414282b50761008e4628022810320a408a894e8047167c01180810a4a1eca040c5250101023613a88968103008c3d4802301661e9420a828d0f1e048c3c38371021a0f743d787b506862152030c8bf0119008e011804b005a0184031c24d004e05fa030c7a711661eaa011c063004600b404087d5116e130429d88e302ba018416c80c880c700b40408063118602bc260890480c700b4040895d0fca00b4040895d0fe61ff441580cd067a117c031881d12b21fba4aec02704ea24ea4adc60f01a61872088c1d1019a04424acc1d10223044404748cb84a60a0c1da88cb0765234e0128828917f22fc46948ad868e22b224fc33b092a147a246c48d093d218e2088862823f047c0b5494d83fa01ca0cfc1a1033d24de23082ec833f067c0a248a983620512446c21f07a915de0978576905305e40be80de8aef04cc0d9452790d6038a22fc33d0a4d113604e82ce877311441e840498046027402441138482044a131c44f08a2148201dc2910a46147c22f84bd0076098c414826481170fd40454113822605ca062c3b901890a9613c82a4848b093c12283d5080a0bcc2bb432f85762232189c02d0136239a167c33d057a0c4a002c2cf00090c8e21d836a807300e414982650b0a03dc49b42ef804a1132166c32f05de0b32029c02d00a508fe1a388a8831311542288322828313ec0a0409b804a2532038c09b047e062406582df00e1255e10d824a92ab113c1754131823a04c24a9c21b0279132610f84c888f311e40ed48f3835623ca4a8c17902fa038a0c6c0d7038e07f40c6494f82f205f4207841d06c6038a110c22102790c7618e851c81670a4c0594937896e24dc2c24267809600b4012817e826305e40be80e48167114c22a803904cd020609880b300a5018603080809143045c450428587620a1418548b3851a09dc459494d820e01024a5c02d0fa92526005801d01bd09f613e83b69253102420b8368806b0c9c01a491d88aa01fc0d94209840a024410448cb88760da22b1c4d10ac51da60e1876885ef083c49442138426247202cc29900b10ab617b82ac83e707cc465492d83ea24b24a3c43508c1251613e83b4928709040b949418436050a49fc44306c5221644283ce90970414425426b84d6225a49ec273112d24ee021802f0982011a022c025008924e64618415126f089c09e4935804e0102455c02f05160baa180c301050d0f5e12888aa87a30f5c13e83d086430b3c190431b83860c6a499c2bd032124c603d8088925f0d1c28e492580f60212213c427124924b60e2885f887e217a0ddc427037524ae11484c89253134c493c4650891249644081ba924714a423749218ac2247e2d181828ac7083c2a785630469043e2a2810e90cf219c04148fd884623f224cc499061d247623484489237071c22180db032524660e481909213072421c885e919711140358876914b0fc424b83b4914312841da4853839a13fc45047d58046010a19fc82f067e202402e87d5051a214c459883490a709dc4174837819a214a24fc49f083d20a616883750365162614183d8878b0d14150410d819a0f14144810c8a9700ac465433f905e0cfc48242898a961622136c28904da1fd6019826486970d2c1bb47e98512242219fc835105e0fb40b48165105204143fa8109067e032c293809d103e06343f4818104ee1c62414c33f106e09a4459828910520df41b88105021221743fa85270fd2207c0c681810e35105601684148a7700b40848103064e014a293c2411149044629d852702211c860e3818c8e3f0d741ab841e8e3b0d1406443398742101423a8286853f0cc438e419786720a7a045c343054d021e0dc80868107022c0cb80828593119425941bb8376116201dc03b05910a2e144828b05a5091612782448e3b0a2c1504717867a032a212c4a1093e0d8a18dc42508b108ae18d822b09911b7e36e86db03c21b7a38ac7150e4a1c740f087208e2b1c5438f81e50e2d1c560f181e70e291df602e877c922f24543ce47058e0a022248ac05d0ef5204e22a844f05d11f76409805d0fb9244e18b84b4922301743e9490f88a611441e7400580120014040416f848205ba486c345054d0bee17d80ad0641242e013826b0899242613682a0920f0d1c12180ca920b09dc02340ab8156024a2cfc02d0b3d240e43580de920303bc085446f80f20222236c46d08de0a1a10ac2150305016609c80b300b123fe19f82a48b0b00e42c2476d88ca060a215c42b037e079c0c2476b89ee08a41e581408ed31094383c0850e0b21ec22c47038ed21c1c38283830e051da63b58399071e1da23b5c76d070e1daa47ec4e503821164440823491f70e841da44cb88d6131a202c2ef052a0a1a1dcc22b09950e9620282c480c7026403143a381320bd418642b5856a0aec1d2429787720ecc23683a2816b0a5c05a80548b3b09240b9425b86be045412d859d0765) (ReplayFast.packedGroup 6 0x3b613b8047068a022c2cc82a7054200fc3f4823f00ae097c19f408b85160b5c13b8345008e0a9c20e808b05d6141444f83fb05ce00fc426827b10720a84448824d004e24f412f82b701da015c085821906b10b5e1a28277054e011c145841d07de0cfa145c34500fe0b5c206828b111d0b5e1a28277054e0fb41f783c505ae0cfc0138254878b09dc1a2807f07890fb603f834504ee011c23083c5878a0bb2155c3f907d908fe1a2827b035206940d681ab019208fc10f841d08721034155893688730b4c1458324883b0b9c2d282ea84330864111871c854311544aa427b84f60a821a0c34109310dce13783730fe9098622a845304c10fee0e782ea87f30fe439284cf0e450fe626c84d30e550fb6397872709ca1cb21edc94d00dd0e7e0e281cb01c50de61af83b486eb0dc431a43658906123c1eb435f891612741eb427387ce0ed20c8c43f0321075636c81d50db9001613a8335000909b627f84c484cb1ed409e403d807a0dd4132410d86e2049c086426b90f606ea0f8c1cd0cd1076621681e702e9069e1548069056506262188869010d05fe2bc85aa82fb10e448c415b887207240c9415783ea1424125414583e20762098c1890b160ed2040c0810f4e03f604082b90f7902061a2803f1169018e05f8054807f00fc011803f083a103c03183f301021b9c1b2893d067d020603183ed007e0de4136819d081e0fd433481a5083213141f9808102b6059c3bf87c70f760dc407e812b0f2503f639d875b09b21d5a031c77b01021e441ed803f025603f43c4810d034a0fb40d3814506e2018c3db40fd8dd61f02040c3ed0f8600fc1f6840f033a0fcc1fa866901fa04c4012808104e6011a098c379083a103c1b2839e81fb0fb401f83f3083a103c0828365127a1ec201fc3ed02ae069401f81a7027a105201fc0fd0f4203f41f6803f02ae0f6c1bc835f0f1a04c43c1802502fa0eac41441318f460434136817e81fb01740ab813104da00fc0d381a507da050c3bc877307da1e041b886fb0e2203f43b8817d07561dfa098c3ed06f100fe0ab83ed06f206740d3826d021600940d28143026200fc1af83f904d605fe3d183710f3504c609881a707da06940a1817f06bf1dcc3d1878f0ee905fe0ce81a702160fb41bc8157081e05fc1fb835f07f61c3c3a2874301b212021fdc3fb08ce0e3438980d90ea1119e38880d90e9d0fee1c283970ead0d7e0ef80d102f605e4289850509fa144410280d907f60d7c1c287350e761d6c3ac874d036a10bc2b1435f8e721d4c3a5875506be1cca1fdc7310e6e1d243a3873f06bf06d43c3417f87de11841fd413182ae0fb41bc819d034e042c0d28143081e04c41f7835f08c205fc3cb877307f70fec233870f0e8a0eac240c3830e81119e1c2838d0e260eac3a843fb8e861c443ab83ab072e1d3a0bfc19d034a055c09883ef0496103c230841907da13140d3810b06f209b40128143053a00fc1fd87a3101a1dd43cd878d0aae0dc4095817e87f706940d381430ee60fe4135c26b06e2230a1fcc63302ff18d40bf413182ae09dc1f683f702ae0de40ce81a704da042c0d28143026203641fc87a30eea1e6c3c6837102561c421fcc0d907da0de43b9870f0e220e3438985130a0a1c52098c19d034e042c012813084d701743c04157922e055c1f681a7033a1eac085417d804a25420abc79d02ae0fb40be83f882af1e741f683f907da1f0c0ab879107da0de426681a7034a05ec0bc8127027a1bbc37886ed0df60eb41d586ff0df210a40f28467070a0e0c24086f50dfa168428982e30aa21bcc36b842b0ded055e1f68419034e06940ce84c507f61f0c3ce87c5027a1e4409381570dda1e2408c824b04d620720abc3ed07b6069c0d28127106e04f437687010a8a0eb42a686ff09a6055a135c22f0de5018e01987a70f82018c13583ab0c1505f60be817901f603f43c4802510e6037a1f6c76f10be0fb43d0805d0efe14ec3d6471582f605e4102871500ba1dda461c05d0ef10e7e13b839e90bf1f043b7c3e907ce1dbc48b48578cda19d41c1866e90070e3435d476f8a761e9a386c3d309891c2e10f84c686b311f41ac470985060eda18cc319042e249a2c4c2790b111c0e1e0821488ef04ec23b813c8abb113c22885188a7f093c1bd44c386a214fc261439f8e060e7c1c2839b072e1c321cfc39f071a0e44385439f8e120e7c3b7453f87320e4c30144c38c0a1b241ca86ba88e70ed41b140f19222201a076c0f101d909c640e8271103d0d3e479823e85e300cc178434d879604f2138c80304e624341f7827083d3035c42f40ed81da007a0a5c0cd03a20d3c0f4814b0a7e15720c4c473098502de025829910ad001602381090206001405b80b1123a25542604005808e062406481710476010c00284c0819f0d3406744178836105c17f48ab8386249240bc0a9114d2036406881704e309cc49e802704aa0adc1a28271008e097c4a388aa90bf071c42f485d81de217245fc1c91265215627e88b2904b0934465443188622152166c0b705991fa61a287e8903f207c15c88249073002446a480990720f8c40448b3879608a426242278436089c0644897844e050a42ec22712391e560ae81cb12ad0f16155828b0541057e0af890084e309c41e2455b892a236a17ec2d305d10b3e42e809d0f2a24b4167404d809a))) (q (q (ReplayFast.packedGroup 6 0xe141a483530b0614ac2a1818683b306d40ec418788c210dc210840d030e08242698686830f1034172853d036a07640c3869500d2172a155c36f027203b408c804501160ff417380d701a201f433a866d06920aaa173c7950ce61622155c045050609e42308421086e0d4c2c1852b0556214c3ca83d88557190433284310b75082635e83850d0903b609c807d008a082415583e701d90b5e1c186a709c61af2092c62307061872076c38d049a162c092889b01da18c41c186388557011409c807d04121034126801304f20ff4155838305ae19d4078854907961b4c26986cf075a188a16bc045049a0b5a155c04507fa103412686bb055619b416bc1cb021600dc07842ab89ca1af41d6861c84ef09dc401867c84ef0e1416b4209808a04e404581cf02be08220eec6490d1a170c34d81b78372077209cc07d02720eb413b8387071e0e4435e86bb0cfa21ac17186490d1a06dc21682dd0d3607742e14277803a002c2ff8385070617e430282e310d6038c2fa85fb05020934005801b05ca0c2c17385b100d21f9a09cc07d0c3a0e1c2f9407d86de0eac09c857900f907760348276827304e41f983e7128e0ea41d58045049a004c13c81dd007e09341e582ab020e1e6447380f08557188c312840d049a004c13c84cf09ca138c35a867b00c6244209cc04507e60f9c4a383a907560dbc206828304f204e42d083d90f2a0aaa2d0c24d002609e42a1c3cb03b904e6126825306d2110c494804507e60f9c1d483ab06de04e41e5804504130934009827903bb152407841398506004c13c83d9113603bc0af8139039608140ee820908ed0fce4a383a907560dbc022840d021e0ff2076c12701d90e36126824f10160dc4402410f871a1894311861509c60a7430d4045821e01141f985450a8508ae11586068b330934127881b06e220822c5c24d049e1fec1b887fe8a8701142a183a9049e094c0878377076610344a3816901d115e6129824d003a002c481843506d1150e022824f04a6043c1bb840d0a861adc2bc816702ca0eb4337860101d21b141cd84eb0cfe0b943544579849e094c08783770c3e150e02283f3021e15121d9c00b072b004c02042d787061a0a022c10f0102093c1298377050601141d983b105ae0e5435c8383070e1b244438602872b0e041ca8389110e1aea16bc283021e020402283b30762094c12783770d821adc1ca8393110e1b0a022c283081a043c16b83b50ac601140a585428ac7093c1298377049a1e943d9837107ba1b022a1c40d021e0b5c4128543003a002c4358557928e037a2a1c40d021e14ec16bc24f04a60ddc12682d7075e10d42628163072a1b24360840f871e180a14bc253049a09444a48369052d0ede14188650cd210d41d8419d833a103c334410f8102043a0a5c28304a6006413c812d08d621fa022c40d0506093413c804502961ecc1f4890e8297093412787a508a2113c22983710d861b1c26c82410cdd011608b840d0506094c126824f029600fc1f983e906be0ddc1db804506d210d42a1816901d21516126824f0a8a0dc44134545849a20c2074c0e90d890e36311838d0c3d150e08b8283029600fc1af83b7049a094c1b48435049e0fa41bb807d8c46187c1c785f2808b045c0a5803f06be0fa400e800b020a240c009807d04d20112115c5f709ca1812074c6c309ca19ba03ec24f04a60ddc03e86c50d9e0e3c303407d81a2093c1298377028e10342a286830d86181407482410cea13ac0de84d30d5e03fc369822b05b2150c2f686a10b9214a403e80888a8b103427282410cde0e3c2fb414b8102052a262c4c50d961b24272867089c3151435786b109c21aaa2a6c5e30bbe13842f045458a8a1b2c27686ce8a8b139c27186c88a7b191c26f86528a77189c31084d50c4514c629884dd09de1b4a298c67b09aa19d2262c4c50cee138433a44c589de13a4367449d89de1aba24cc49909c213a42f080c10ce912662f186cf018213bc33b448f904a11ac38f427385060d7c13944558016004c021439584a609342478601072a0e7435b84550d85123e129824d07120e2c1c0860508aa17fa240c38907161812233c39d0c01115621a82d686ff03cc1bf4439887e038a0f2c64103ca195220ec61306f30784307410f84f20a0c1f4890f04a6002c009824f008204dc427810e82970a0c08b8378821f0f4c0ac882481ab0744066814b02a2053406a810f0a79106e18a82d2882b01743f0440d8116093441943f980f6070c383433b867607840f386e887df009417843ed867a0c2a1edc0f70ab20f3a156c32f055903b640580ed0fad0f160d4837b11090d663b183890ebd0bae0df8867046d0b9e03983db12110b5e1b4811506c503e601980f906f50ace235843309ea1292153c3170b4615d4493819912250a8618488d682c307d428681c502c2255a14fc47109550a2e21a836284fb18ec272863884f7108c47e8459033221f213bc2a9124a14c4159423f8846138c22c41ff8a1207c2043c07b010d05160488223028905d6217817483d307fc0f44219829a083411b40f7879e03dc1ea40f581ea0dec129801e824b1054077893881db049409487fe811703b413b8047068a022c2cc82a7019205a4150803f0fd208fc02b8043004a042c0d7825f0186223c1f7829f083a092c16981f703f6103420d836904f9) (ReplayFast.packedGroup 6 0x24c18381dd06a2065c022840d049a09b420c8785094a080c4ad426d8866113c129824d04a212341eb82b308e214f406987f103c2195c0fbc4df0cc507360ee835104da0c2c0e681f701250c2e049828105c60b94185426d83ba10a40cb840d09d613a4049805b04da193435582db060a1a7c34882a9056215cc295842b0b8d07de1408461086e0c2c172845483bb065c049805b008a10340ee8253049a0c1c0fb832305571a9c27886ba83ef094c128844f03ee1a9c27984df0d720aac35f41dd832e024c02d840d06921af432484e509d610b435d86a7060a0b6c0ee4349808a09341b34197808a093419f809300b6043c022840d0ce20d2433b84c5021e103433884e70cd60114126827905ca065c4174349860e19ac26d84ed0cf619d419882b2868b0e642fb43318406184a170c33f09890b5e272862281c31af41c180e881bf0114129824d003a002c070893f01bd0ad626283b303fa0a8e0b2812083ef094c12681f6834f0114129824d0516034400e800b0d7a21ac32880e3085e0a8c35882e10d2a172c21885550ae20b6c0d386a28547103427984df0d961b542308165081210dc42a863b0d2a1944126800b0036172c0398069029a1f8a0fbc43506d5016e02d8093808a093441a405b821e175c206828104a60934128801304f2006c15182b50bc213c426c84ef0bb617942ef84510ed62124235803f00b6174404985cf091a0f5c423843f0baa174c0f081f6856b043c2eb82a3008a10341298251089e0cf42ed84f309be177c2f282ab807e123415942a3881a0a0418785e30622139417085e0852f135c36441f780a21f420f8c01d001610ec21c418b850609e410d888c821f011420681f104e60a5c12083ff03ee043c0fc83450bc6178427185da821f10340f88273008a0a5c12083ff021e188c129824f0556213c0c582a28557094c126861f024a109443741f783ee07ec06086230c4a138c30d410f8c4618942678627036e043a151c5f30732187214bc2970c4207c4022824d0482202214bc27303e210340fb81f90a9909ce022824d04f209b441782a505ca0a8a136c045049a0cfa0dbc253049e06da0f8c1f1008a0ecc129824f109e0b9c0b483f683e301141268279106a23fc41741cd8c0e1a141cd86bc8317094c126801d00160d9c1b1818b01bd061e0c381cd0d6a133c35841cd89ae138c36a41878d9e1b4c26886ae80c7004c13c806282c3207415a87ee810f021c36784f10d6104e636984d30d9d02fe31581550c6d021e27284eb0d5d01f611488ee808b0114129824f00fa04e404380bf075a188c0c3816107320e5c33f884f0bf1058609c80bf075a01f40228253049e061c1cc81610c3e06de1e4837682c30ea41d6803f081a06dc26c84d7034a073430086a902c20a742c483fc82c3072c00e800b02c203940af41cd84a6093c229837b06be06860d086ac836f094c12786c7109e18220d2c253049e19bc42785f6830f0ea401f840d04a6093c35b845306ee0dec1e4835f034206a435f824b09b219b205fc0bf029703ec1d940bf810e04e403e8045081a0934009827902961b0c07486c509c61aa405f8055068a03c20a5c253049e052c1bb418584a6093c35b884f0bfd052e129824f109e0f243028607099e1822043c0870016094c127884f0729021e09c807d010e0eb430f408790d601f4325840d0d8a10b404386c709a21aa417082db0b8a1a3c0db869c810f01f43628139008a09340098279010e19bc0f8821f081209b442a854907ce03c2043c86b0c9610b420681b509d6079c35482e10b8a1a3c0c285550a52021c16d869c827301f4022840d0506094c1268279049e0aac0c383e307ba1e5c4058139076e06840e6845d06f60f5c1e7866f08d613a43624139849a0114206818707c61e5c155807d04a6093c0d284c50a620d7c0a58209109e130c09c866c84131b0c1c986b6834b0114126840d030e0f8c1ee880b04120aac03e8253049e06940d081cb06f6119c36142098506094c13c824f0789069612680450f2e1034125835f093213820c3c07d04a6002c009824f0d82213c020407d80fa08240d28187081a01f41558209034a08b41b780450506093413c829707c60e243cb838d100e19d435d888507a6072c12580ef04e60364085429780fa08240d2822d06de011435c86c90ce2072c14b840d0506093413c83b50d960364267892902161b340d480ef0e190aae1418279121e158a14bc3af0c4108b6240840f0d9106961db81a5039a19c41c585f6841301f42068209089e21ac0ce83b7034a117414b822d05560e2c27485ff075e181a155c22d0d72180c1d783910d961a0427582e50d5508b61c083870c05082603e8139030f0e0c1c086c8827308b4022840d0272061a0d2c1cf076d061e12682510d92131435d83e30a620ebc3cb8799091d04e6116840d049a094422b84ef09e2136426286b90d561b341d7845108d6209438f81a50f4e0cc426340ed88a211ac1eb407d80fa03b409c8709110e0492076c0ed027201f41b78045081a0eb408c818708ae0e0c16b82770d7a0a7427283fd05ce19b20c3c13901da035c08c83ad01160aac0c386cf0412193a0c3c2ab011604e407680d702320eb403e81870d7a1924104c1e71039061e09c846108420aac022808b07fa03b406b83ad01a201f4126801304f2)) (q (ReplayFast.packedGroup 6 0x2240cc876d077604f20c9c045099a1abc2e0869908460a9a0a1c5950a5224c2041c24d049e011428b85130396063423284cd04a6213c01f827301061aa435785c10846070c22c858f0b4607fc31780ef0436050c1dd83e50eda085c1c185eb0d4e217436882e88107093c0228513031a11942668253109e094404186c30b8a070c11f858f0b2a168c2948089126201dc0cc869d08361122041c0450a26072c0c68465099a00fc13981e70106069c0ff85ed0c720a2c42e83bb041a1a82041c0450a2617240e5818d08ca16a4299808300ce09ec10a8421085a064c327427b81a209ec32780d70c4509ee2d485330b4e153c21881b90d2624c416a86a0842b01142d3856d099a11fa0f3c1cb03ce01142668253049a08542d4859103760e0c2db85c301b6110c1b4421588ca011426681a70b5e07fc2da828b10ba0eec2df820d862e12ca0ffc3c30429079e2328045099a094412781c3047e163c2ca85a30a5202244988077033211243b6831507760f0c169862d01de25020c6c045099a0944127818d0a26145c28086d30d6a17340e1823f0b2a14a42be8089126201dc35282d3062a0cb20c6c1ff03ce19ec0c680ef008a09cc1a38899019106360058013008618f402284cd0b9a06fc0c682190da6159416e853312621a920f3c045099a13f444481e70cea16ec21181c308b21654294893108de199c13b85e683cf0114266818d0c7217240a6820d037e08dc2b28533126211bc35082770bd9063602284cd0382108c22c85950b2e14a42b382190b6a09ec04181e700ce18342e8818d0c5107fe22a8273055209e4009854901de07fc02284cd0cf617340df82ab0a220b6436986a508460a72155c2790026152407787b5008a00fc28e844f039e00d2154c2790026152402a8045099a00fc0e585130a02217436986a508461734153c1c3053b01ec382426581de088209fc265027d0a2e077889684fb220411b4277808a0944127807f05a60ccc18e4273876609cc0b28253049e213c30f804507d60fd42a2422b8506094c126822b086a03642394273849e094c1d9884f0506093402284cd020a09f436586c104e61b241c186b906ce0da42e383b50886070c0b1864d04ee19c213ec3b3020a0114141824d04fa0e241c0828b04560ec4122882e851701141278253109e0a0c12682790d9e1aec1b3836903b20ed4221816302b2193c33a83d303ce166213ec3b3049e094c4278105008a1334141824d0d8a171413982090d860d9c1b481c3076a110c0b1864b0cde09de0f3827a84e70ecc0828045050608ac1d8824504db0934417425b83ce078c31f424586860a92115c43504a609341b440298dd600a20ffc2290699021e194808683bb134415341c9813e0d020abc1c902ad076608b88a4836f111445f40b1866a02c20d3c4d10631066e1488372832f10cc0ff403d852200f20a0c21f0281052614882448077098c01d40298052096a026c275009904e637587aa826f1bac09b410f84a6093c42740ff8502027c18740b1850209e4058832081d305a41d940e3888e070c044852f0aea0e940cd40e1843e220a06fc1b90111037606085e281430b7c22a40938126251c2bc40938756069a043c15b0cf6136c338405b861622ea022c0dd04e602840688197021e01142068253049a016c1b1840908761314043864f0d9e04e40da81d9036e22cc2a980e904fa1504049822b01b2188a049c0eb029203fa043c045049a1034139810f00b6094c1b1843b098a065c05084e509b2189436a80d9036e08ac1c780e880b7037413980a1032e024c02d810f081a094c00e800b049e038c427808709ca03842788253049e213c18383510555021e06e80a1003a002c07280e304e6065c049805b008a1034043830704061abc13681650239021e129824f0142002c06e801d01c6213c13986c301ca065c0878045081a1314043816507fe0a7413b40dd84e6065c049805b021e011420681fd098a077411580dd09ca04e40db80e901be0e1c35d40df84a6093449f40dd881a09cc087804500b6024c0cb81fd03ba08ac05086cf01be03741cc86bc83bb0114206827300b6024c0cb81fd0142035c16b8624839b149c0d3c253049a0a2a0adc34909e6137435a40fb90d610340ee819701f60c8c4a380a101a2024c02d815b034e13a427581cc83bb024c14088c108c210dc1f641cd8c9a1aac35c842f03b20c1416d85550d221a7c2b882a90561056e00e800b0aae0392050c09300b607340ee89090142056a0eec1cd032e024c02d810f008a10340ee84e503fa0ad431241fd881a0c1c10082e083bb073402d81fd03b90b8621f8879061507f60fe862283bb0734049805b0766027439041cd821e0114206824d039a0b840e681970126016c206830703ba0a8e136849d0d5509b627984f10d9107762068197039a016c04983070616114418481dd008a094c128803f091a0d4c278864f06d6034c13682a30c450dae185824d0fe2078432f83a3108d0d4e3578353073217f21a9c253049e213c1a8c3830d510c2e18586b509b21aba185c4f109be1b4a136c5fd09e218120e6c1970126016c022840d039a0c1c219826d06160acc23085fd09be1822191c05b01260c1c0cb840d110e0c8a1a4c6cd09be1aaa191c60309e617f2185c44f0126094c128819d091909b60e6843300b6) (ReplayFast.packedGroup 6 0xd426682af01ba01be01f805501da23040b481cb099a0a0400e800b04a209e400d824f0496038c0d5821d01b2039443b806f01820c9417e40e780261f5206cc87500a900d602a8169099a00740058407087610fc06c803501ba038c43a80e481c705a426681cb0cf103760b4803f00aa0d7c1fb403582d2094c127884f007e072c13c82e70b1208e4077803481b3015421d88c104a6093c427867303f202f6092861e816310341248055081a1434287850909f6002c009823d0082093c129807d06ee0a94206808981a20154129824d08760d8c1b4808906ca02c43be879e8163004c13c88ef0a91022609c891680fb0a0c0058019002609e400d824f01ee03d41e7407b80f6180c0a8867080f7054c0aa85f680ab01541d94069802609e409f405580f60a0c08783b1076a02f402a81c711e9015603d8283021e02c40228055076208ac28d80bd044a036407380bd04e609c4058807b0506043c1d8822b01120154071807d008a146c11480ff099a03bc1298251002611dc47782770972107c22080dd02aa01a2071c17902f6036440e40bd80fa01ec058804500aa0a0c08783b10456146c114824f04a60f3429180ff099a03bc1398251002611dc4778277097202f40758089040e218422080dd01c61782075c25304a205e414640698b76190433a866700d2199206cc25b03c9015602a807d01de09cc475405581ce01f4077807b04e60a0c09480d9076a01540e5824d01d61f7202ac07b050604a406c83b501ce011403e80ef04e603fc3ee810700a904a603d82830762043e073826c81ff113c228851a81d71ebc02ac7c1002609e4193805481cf011403d824481c70e2434e864b0d1e01a42e240dd8d921a7c2e3864d00d21a42068c0d101b9038606880e70d81037607586c081a3038c10440b181a201ec03e80ef0506094c13c824f01620dec1e740b1849e094c03e83cd0d8a01ec13c828301a2243c36580b1008900d601a813a8163020412982510972107c22d80b081af094c29f40d180fa094c12788450d8a01ec36580d1045602c2068c07d04a6093c42286c500f60384365407d850601ec087822b076209e403e83d5017e09cc068808301ae1b3436380ff0c79035e03d807d04f20a0c1ea80bf021e08ac0688083076209cc12680d701ba1b041e1880a81bb09cc03d8279050601f41ea80bf021e08ac1d880d10106035c1e0881881af18dc31a83bd1031034614183b1008a09e41ea80130a9209cc28a82a501a2035c31b8635077a210a06bc2a504f2004c2a4827301ae1b041e180dc81a309e414183d50d9a034431e410f80fa011403d83470a3103fe1df881881d71b24073c3830d71038e1c083890d7503861c086bc81630e24367405180a21f3a03ec07b0506094c13c824f0122011403e850309fe02fc03d82a504f2004c2a4827301c202c406e40e180f618dc31c83890c6902c605887cd024e1f2a058c1290161037640a805d0fbd035e13c80130a9209cc068c14f102a02c43e640bf84a6093c1bf407d80f6020c03e40b182561fe2048c84f07a5020e05f814d029e19c203ec27300f609e40098549008a09141418279049e203c3e6810f07a620543fc812b06e901ee04185cb0106034435180d702861b3c129824f109e1b14139807b0162011433b84cd012218ec1e5807b012201f431d40918386112c075814d04320db42b284030b220242058c08301ba035c339821f0396020c06886a302861b3c03d845104a6093c42786c5007e004c13c82e901fe057c18a82fb016202d407081b311121984073863b0422038a0afc501038601ec225824d04a21c2c264852d08120f2c33082c30c7605dc108806701d62144455414389fa011206bc08301a21a8c22a803f04a6094436a8045099a035c33b820f02861b3c22782e505c6116c35886950b96107c18b807b08c612d40bf8448828719dc02284cd08ae070428e82df0d2a172c0a1831a81af020c36a804501a21a8c28b85130d621b3c2e58317008a13340e1893100f614bc29b85750b2e0b14200809081a3115404182dd05b20b542e586cf0d2a070c0688187081a0c6c28e85950a5211bc2f780bb0bc5034604184550b960b7436781c305aa1a5402284cd0a020c6c13b8595124617ba034c06907f101fe128824f00fe0b4a048c1c308b1022621684230c9d020e0228253049e213c01f827305060a041288279031a12bc041845501120d1c28e80c90196073c171845b05ba107c18f847d0446024405c8077035e042c068815f0b7e1a240c4864501ae18620afc15f03260bdc2d485330ade12d42de81bf126102e6009827910c602e4077854883270114266866b0cca07740cc415f88ca011426683170cd61aa42e0820f037e24c429785a303fe1db431783bb04c90226041818d095e0114227892e8107115412780450a2e144c0e5818d04a6213c01f8273002609e4041854900aa1ed4077885d0326057c36180890b89057e0e580450a26145c0098279010600fc2a4805510ba064c0c684cd02be1724350831700f606642d1857505920dc416341998af60cb20afc273039601142898517002609e404187b5007e152402a885d02be064c0c680ef099a02242df83170332163c0dd83830b6e036c2e14199808a13342d18213059216e41dd82208113011426681c3047e163c2ca85a30a52)))) (q (q (q (ReplayFast.packedGroup 6 0x1f6035803f008600d402a843f01da01fc1f8807c80ff01ac01f8055087e03b401a804300f201f6044840c80f3094c126824f07d614141b183770d5e0d44353406f84a60934229844f00c61aa4357840d07e201e2035c055010201dc206803500d601f4290843300de19c4129824d00a20d8c33783810cd901be03e824d010201dc206803500d6094402a825304c6121c45784710a4210cc037865d00a20d8c32d83810cb101be0408077081a00d4035825100aa094c1318487103e010c03e8147010201dc206803500d6094402a825304c6121c4578471017214840f0806f008601f40a3808100ee103401a806b04a201541298263090e22bc2318471017201fc2db81bf046e15842d1865304a6093c38181830c520eec1de88450c9501fe021808100ee103401a807d0a42094402a825304c6121c4848013119101f603e8043010201dc456840c80fb0154040825100ee1034129803504c6121c035846b081613d403f8055010203b421f843b04a201dc2068253006a098c243806b08d6102c27a807d0016006c05688b880fb177c2f083930bb901de01a8055010e021405d406b806a01541318364808700d402a80b5081a010c1318077016a103401a804304c601ac03e811d014101f602a825304a202c2035c035016a1034021826300aa01ac03bc08106c901be326817d0b8e019c175406b80aa02540358203023901ae01a80b5081a010c13182a5012a01541298251015e0204243836504e201ac21f80ed053e14840be80970c221fb40e887f880d7010c0578251006a02d4206826300aa094c040848704e20d941bc806b08660a7c308406b806a103402a80810a4203b421d86230c420e4c30e4043816a103404a8055007e141427b807d00de0ecc021806b00ee02e431181c1046e15942c881bb0c1d01de01a807700a901ae01a805500d601de0a280c880d702e40a686230c4e1844306837908d203bc0e0823500d215841dd891e808700d402a843f0402071c03580c90322051403380b9018601dc0a681ad0822010c30640c38b66188c30b81bf04fa0c6a05cc20f0416198a03bc14d0c46185c2d9860d0ed203bc1138077036501be02a80b9012901ae035806e80fb015403e80948173080c43a40b5812a00d402a84cd017202ec05a86130183186c05fc4f10c4502ee151866b0cea13b433840b9899a025401a8055050610cc1d988c1128e021c23584a3112a129a05ac2030d65021e043815b0cd502c60408486815f055431040a1806a184a03ec035014221d4309406d88ae00d402a805b00fa03b427684f100d9028601a833100a9025601a80ca811321ac02d407d806a19ac02a805b0d5e03b4277803f0d5501e61c183630d4d01b601f867080c7113c228805a808700d402a825304a2129c255841f00f20f94131403580c6004c005803500da010c16f85d880db01b410e8063018501b60368243008901b603180350bb201b403e407986ca06c409e406d80aa01e400580630026006c0368041125a07140ab818f0202092c06b850d01a101f602a843d00f2002c031828104a609341288013049e0b0c020804303960b8c427824b0a1a156c36880d080f30924074807d081a025403c808909b613543574089852e1aaa03cc0790016004c044409580fa020402a8079087a03b4206800b00261ad436684ed0da60226171804280f301f4040840d006a015434580790d22136c27686970d26021621980ec80fb018c01a80a10bb101e60b380350c2d018e02a80bb018207ec01a806300fa1aac34585c10bd607cc21e830900de01e432380670372021429b8597012a129c23580890d690256266850903761aba044c0350d16103426a86af05c6039a03ec0630182015404a807d081a136c26b81970d9101f600982a5095e0154129800b049e1424124823d0082213c03e8088812b00d402a809502f207cc21f80ed0d2d025602a80bb006a025426684fb0a12194c057826b0da5025602a81fb006a025432180b10ca5025602a803503f6025434886cd016311ac1504095881a02ec02a81fb006a13b404a8537015e11ac15085bd0bd201e406f40af8d2e17c42e6843d00de01e40dc886c812b01542c08095032e1b4a04ac21f09960c54195406380aa143420680c103f600d4031843d087610cc345868d0d26135c34b8673073217ea031c0550a1a103401f80c1006a03b4031806f0d161a5c26b8693012323041d9406f849a094418482c280c70154286801303f600d400e800b013a1acc25483a900c6039402080550a1a072c0b4867880c701ac30b405184a6093c03e8376806b0a0c1298279049e02c426683b3006a0144031815d0121018e0c581cb00aa0a04009801b049607ec0f5809500c603bc4498477016a02bc05c870b00f9018e13c828304a6093c0484051899a01440318457017e01540a0853b03f204741d780e080c7115c02a814102c614ea028c05500a2058c443862280a3015402881f901f6188a028c0bf00aa05040e5801304f2255c1258549043a221c36486c30da618e42f683bd029e014201ac055076623040b48253049e213c01f80b1099a0abc009803501da01bc1738589047203bc4498477016a018c03fc07f05d101be02a80b1076600d40b481cb099a0abc00e800b01ba01bc06c81f503f206c444e40dd87520fda06cc0b10766) (ReplayFast.packedGroup 6 0x3e0828048801b228c001c003001e006c0068037053200b42a48123003a1fcc14c88a7014a01fc00fc7fd0fde01843f2401d916e252c038810a801f000c03f801b001a201c007881d0fca1fbc3f9801d0ff9006e2928002801b000c01b825d0b3e23e42b4805906f602a420b806a8007000c006800f859e20aa006c2c1000701dc040825d07d20e840018027001e228408b805f03b201b44a188d111ba04cc09781090026033c00684c7079e09fc3df8133004e006a006c35507d20e8414a806f121e005400685770a6a23c200dc57711e2015c032801e8013009c1f4827506c2023403d825500260d54004400f800601dc03e800f004e09741f4801b04ea023412a83550055006e40e825d00f206041f4827506c202343b08719002605641ac801b07a2251c25e807a8057009c040802a801f009c134825706aa095404083e904ba0ae43df800e8013002415f407d832a11141ad825880f30ae43f5402b8f16003e49d82bf01060026099807c80071f4c03b83e90742000c450882a800701dc00187f30fca20740c0882b01320bd401580790012003c36d804102c61c5a02dc82b0057026402d4003903a1f943f7802b0fe6000c3fe407780ee1f6c03b805d102101de15c80f080430bd403540038042000a02dc2f5015501661f4804b026a0a642cf803700b223dc2ac807700b501e60ca844509360c42037c07900dd024e1e988850275024623a81a90ab22212024c2bd0091023e08a8105004a04dc02081a310450226189841106260a6403588e90826205c17f4087855a1c7a042c11507d20e8409b8105080e1044487859d0226129c4a2407787ca01da041c01301f224d203fc0a90afd01f625f83d080f703f44ae405f822e05ba001c05f019a07440018539011d01e614a82f9074e014203bc3a111bd01ce144859280df0a54487859b00a101b61f48117091623ea005c00b060101ae00580b680d3002c20240638016099a02dc00b06710156005846c80a3002c143401f8016007a000c1270001011639080468087065448482bb05d900d623d81da803b00840c080d48037114c1dc401989062382009c0f30ab1002e02280550016142c2838019002610fc1b78253049a08b406880db06d1004e00d80190016015427c850b00260e24366401380aa002c2858013006a01ec0a38279050613e400c836f079e010c0414013803a004c107801b038213342138236803b006c00c800b00aa142c1c4864c80370064009800b00aa13e4283850b099a1b243698155077a083c00d864f003a197c23489210465007600580550a0e0064285836f04a609440bd84710c4607bc00e841f0876034200dc00b00aa13e428386d30032142c36483bd00260554266825304a205e421f801b0cbe11c40f6841f003b06b40eb401b841e11a40c185ad0ace08dc0de860503d2188a00cc00b00aa13e4283850b0032014436140198016015427c850b0032014436040198016015427c850b04a609341c9839d00a2061421d8363075e187a009c00b00aa141c28580350ce219d41c4839d0349002e00c80550026002c2068485092200d4129825104c601aa00cc00b081a015400984850922094c128803f00d2107a005c0350016004c02a825304a213340318019007e123400e805b0cea11ac438866d068a002c01a84cd00aa006401f801d00b6094c009806304a212342358871049e006a00ec01d0033006415287c100ed007604880548033002c009803500aa0a0c129801904f2125424d840d00da018c33a819d0259002e009803500aa0a0c140825304a2006413c807900c601f40ef8081025a002c186843d01da107c02d8471036e1b7c037811c801700641298283002600d403c806304f2015403e8081025a01dc0ef84cd003a002c039807f010a07f402d846b10e20474072408580aa007400588c1039901fe039801904a60a0c009803500f2018c13c805500fa020409681df099a0944090807f01821074219841f08e21842039c01904a60a0c009803500f2018c13c805500fa0204096807703be1334039807f00de016c04281650c46107411284f10cad021602a876b006a047a037c01904a60a0c009803500f2018c13c805500fa0204096807703be094421982b3083e14f423881e103ee01ba03fc90903f901ce00c82530506004c01a807900c609e402a8081025a133400e800b00e607c407681cd00b501ce00c82530506004c01a807900c609e402a8081025a01dc266801d00160594460807303fa10ec072407d80f200d4031801300aa0a0c1298251003209e4040848d025a207a03cc40d00f201a6034881280f3015400984850922094c128806b8102107a034c0350026015418480ca808703bc0344013829601ac0218013076601ce01f805501da00d4129824d049e0594460884f00b610341f883630179004e01a805504a6093c21d8433002617dc00dc84f10ad004e0058013012a010403c8055086601ac021816500fa010c0098055087e002c21e801b00e6101c01f80350926028c0638103014e032203ec0bf081901e6035804300aa01f4323806f087610cc353807f00f217f203fc1650c3501e61cc86ae80df00d433581b5007e051c02a825304a203b435a820f00de107c238865703c208c42b2855100fe01e4206805b1182024c2fe86a701a605d203fc3ad0c35)) (q (ReplayFast.packedGroup 5 0x56095807300e9004e04080130fa620b4001883109621fcc00a87fd025601d400cc289078d005e17880188027228c0788115004a000c009823b020a212c454816c802b0f744184013822a231a005c3dd07c62052004c0630625001e1ef810c8007001c1f283a100120a64487802b000600ec3db8312800f000c01d87b700be002c01580310942001c025829900d2008400983ad005a01843ca8548802700ec00187b7000e00bc0154007800600ec3db805f00621284005802b002601a40038017002a161c02b401580d2005414a800300761edc02f848900560e841ab83a9121e021a009c003007600ac00985870035004e001803b0f6e017c018848900161c2c25083a9003a004c0d0855902760f42009c00300761edc02f80310912002c38583a9005612840098049011d00c6015800300761edc0448032805f0a640364021875201c2009c01302ba0f42005c00300761edc02f802f00560e8403780650532002c1d680308017000c01d87b700be1284015881d00d60c0c010885900960e8414c800b0dbe041c42d819080df0194001803b0f6e0224015406d874200c2032c0030076006c0178105005500be0158065000600ec3db805f005e0eb4030402f800600ec3db802b074200bc14c8031921e0c4a017c02f006200aa032c00300761edc02f802b07420d5c1ae83a900da0a54037804b00ca004c1e980ef020a024a032c3a1000600ec3db805f075200ac1ab835d00da01bc0258065003501b601d80030f6e017c1d4806d003601c61d0829900d602441ed406d800600ec3db805f075200ac1d788c680cb00ec00187b7119e017a00ec1a9043e086c00e405f805600ec001805f0f720c4a030c02511b1017e02f802f807600ba02fc02b07420fa408a8945121e04da02cc4151019015e1cf82cd049500f624581d3040900ee1f7802a806f0cec37086e503c61b8a018c11507d205ca015c0370056002415c87a7006100de3fb8009005600b414c807f114e242c2a480a5024612b400f402b8056000c15c88268063012c47682f30166239c137819b067a011c19781cf05d900be001801a803309d4006836104be00c4017810b05a60fea004c009006e00cc0788081003100ce004882a803309bc019858d0596066c16880190522098419e83a107d2011c4458109098215dc11d8149019100661488261007a0f941a38247003200ea01bc0090006209a015c003107500762ac83d08013000c004855f003722c440740098abe03f400187b9001100360138275056e0952001c003001a006c03187a90625006e006801d003603c200ec00d00060214078401b87420fa44508003011e) (ReplayFast.packedGroup 4 0x640008013001614943ec87c9000e1f2a005c0030fbe23a400588408027006400080210025000600088110572201a000c001002a0ae40104015800223a420a8015003600044748337092e090c2ae851f0976009c48a800c802b006c0008029103a000c14780211146023403e834b107e20ec00a83df002d00a616080278002008647480f08037000447487dc802f0dc43b24001803200042928059068e005a000c0190002201c001802b1221000600c8833000620ac00083470392090c04f82f3018a127a000c34710561254226855d0006201c3d38831104e0a141b883df01e20d2c00d826900021ff200dc7e5103a0bbc3f9804303021d9200cc82f0a4a1f7200ac7f703021faa005c02f002a009c25888110006002c01084cd0006006440e822f0036200200cc119003100862668020802b004c15c802700261efc01483dd0fee200400a80230fb5009e001883e802f009c4518016801b0034478808c805f0ae4009402180060082009c82d0006133400e84b100260f84017881d045e006c3fe402f800600c408c80208037051c093801b12561d9c0d0802e8033200400c87f680631fcc3fe8019824e0062017c147024e254c3ae40138026201a015c26f007100860988728803b000c41840138046004a00dc75d09921cf200cc019106d))) (q (q (ReplayFast.packedGroup 3 0x26000845f003220ac000845f0102019c3df80088033022c41782b91079001600080fd0009005e4668000802b022c000401388f200d402840118fe61fbc08887fc800f00440b880071179002e01180008013045c1208275011a0034023807b123600f2003c19f02d50006000852500ed00064038007122200b4012804102020004009809b007e1ea4004800a800f001c41589110b0a0a4c25b8123002a205c052811b0fe6058400f809d03a9001e41380170ffa1fcc003801c802f0cfc00040158002027c483801387fe000c1fe400b864e0d3c02940018026157c00582b900022042005c8070003006400988a300ba) (ReplayFast.packedGroup 2 0x9d412f807d0536222c3df800d02e2013402a80a3002600da003c0090032019c003801b104e09bc41c881d00b6004200dc009103a019c00c80070fe60604000800304ba0dc400d854b04d2011c022837d0e3605643fe812b0e69006e2b5854700ea1ff2003c7a900020204001804f022a009408280071191)) (q (ReplayFast.packedGroup 1 0x1faa001c003002a003c16740038572022c3f2800181160064001800110620ae441f40018002020400c800300ce013c004881d000e157c00b80050572) (ReplayFast.packedGroup 0 0x22c0058003057200043e940038fb60006001808b10560b0400180010116)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15013 : (runProg 6 (evenMask 217) (s15013,get4 s15013 0) p15013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h22 h38 h52 h68 h70 h80 h85 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u14 := (R u38 (R u8 (R u6 Z262 6) 8) 38)
  have u72 := (R u8 Z353 8)
  have u76 := (R u108 (R u80 (R u68 Z609 68) 80) 108)
  have u16 := (R u80 Z777 80)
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
  have u40 := (R u38 (R u37 (R u6 Z1909 6) 37) 38)
  have u34 := (R u38 (R u37 (R u6 Z1912 6) 37) 38)
  have u46 := (R u38 (R u37 (R u6 Z1914 6) 37) 38)
  have u54 := (R u38 (R u37 (R u6 Z1915 6) 37) 38)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s15013 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z7606 u40 40) u46 46) u85 85),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1545,(R u57 Z2917 57),Z4296⟩,⟨(R Z560 u76 76),(R u101 Z1898 101),(R Z3180 u54 54),Z4576⟩,⟨(R u68 Z1018 68),Z2358,Z3299,Z5339⟩,⟨Z1324,(R u52 Z2648 52),Z3764,Z6162⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7695 u34 34),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u91 Z1590 91),Z2946,(R Z4356 u22 22)⟩,⟨Z716,(R (R Z2059 u72 72) u102 102),Z3204,Z4640⟩,⟨(R Z1147 u70 70),Z2430,Z3315,(R Z5452 u22 22)⟩,⟨(R u91 Z1380 91),(R u101 Z2729 101),Z3876,(R Z6482 u54 54)⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u76 76),(R Z7810 u40 40),(R (R (R u68 Z188 68) u72 72) u76 76),(R (R (R u68 Z188 68) u72 72) u76 76)⟩,(R u80 Z1646 80),(R u121 Z2980 121),Z4428⟩,⟨(R u80 Z819 80),(R u108 Z2158 108),Z3257,Z4696⟩,⟨(R Z1198 u85 85),(R u80 Z2477 80),Z3512,Z5545⟩,⟨(R u27 Z1401 27),Z2815,(R Z4096 u76 76),(R (R Z6618 u40 40) u54 54)⟩⟩,⟨⟨(R u65 Z434 65),Z1812,(R Z3100 u116 116),Z4508⟩,⟨Z932,(R u108 Z2261 108),Z3275,(R Z5115 u14 14)⟩,⟨Z1236,Z2587,Z3614,Z5613⟩,⟨Z1501,Z2868,(R Z4180 u14 14),(R Z7151 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7649 u34 34) u54 54),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1552,(R u121 Z2931 121),Z4312⟩,⟨(R (R (R Z590 u4 4) u16 16) u44 44),(R u101 Z1985 101),Z3192,Z4592⟩,⟨(R u68 Z1032 68),Z2374,Z3303,Z5403⟩,⟨Z1345,(R u52 Z2652 52),Z3825,(R Z6370 u40 40)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7738 u34 34) u54 54),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z1597 91),(R u57 Z2951 57),Z4372⟩,⟨(R u80 Z752 80),(R u57 Z2067 57),Z3208,Z4656⟩,⟨Z1158,Z2435,Z3337,(R Z5505 u22 22)⟩,⟨(R u91 Z1387 91),Z2790,Z3883,(R (R Z6540 u34 34) u40 40)⟩⟩,⟨⟨(R (R (R u68 Z193 68) u72 72) u76 76),(R u80 Z1652 80),(R u57 (R u27 Z3012 27) 57),Z4448⟩,⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R u108 Z2197 108),Z3262,Z4712⟩,⟨Z1206,(R u57 Z2490 57),Z3524,Z5550⟩,⟨(R u91 Z1424 91),Z2837,(R Z4112 u76 76),(R Z7087 u40 40)⟩⟩,⟨⟨Z475,Z1818,(R u57 Z3118 57),Z4526⟩,⟨(R u27 Z945 27),(R u108 (R Z2272 u76 76) 108),Z3279,(R Z5136 u14 14)⟩,⟨Z1245,(R Z2591 u116 116),Z3620,Z5774⟩,⟨(R (R Z1521 u14 14) u22 22),Z2889,Z4220,(R (R Z7254 u34 34) u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7661 u40 40) u46 46),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z1564 27),(R u121 Z2935 121),(R Z4324 u22 22)⟩,⟨Z647,(R u101 Z1996 101),Z3196,Z4608⟩,⟨(R (R (R Z1067 u5 5) u22 22) u53 53),(R Z2380 u102 102),Z3307,(R Z5426 u22 22)⟩,⟨Z1356,(R u52 Z2657 52),Z3860,(R (R Z6418 u40 40) u85 85)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z7746 u34 34) u40 40),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R Z1627 u16 16),(R u57 Z2956 57),Z4400⟩,⟨(R u80 Z757 80),(R (R (R Z2138 u34 34) u44 44) u46 46),Z3219,Z4668⟩,⟨Z1182,(R u108 Z2466 108),Z3433,Z5511⟩,⟨(R u91 Z1391 91),(R Z2800 u102 102),(R Z4060 u76 76),(R Z6562 u34 34)⟩⟩,⟨⟨(R u8 Z308 8),(R u101 (R u65 Z1703 65) 101),(R u121 (R u91 Z3038 91) 121),Z4464⟩,⟨Z883,(R u108 Z2205 108),Z3267,Z4726⟩,⟨(R u8 Z1218 8),Z2541,Z3566,Z5574⟩,⟨Z1455,Z2854,(R Z4136 u14 14),(R Z7118 u34 34)⟩⟩,⟨⟨(R Z508 u76 76),(R u108 Z1855 108),(R u121 Z3138 121),Z4540⟩,⟨(R u91 Z970 91),(R u101 Z2307 101),Z3283,Z5328⟩,⟨(R Z1252 u72 72),(R u52 Z2600 52),Z3713,Z6114⟩,⟨Z1536,Z2900,Z4252,(R Z7512 u34 34)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7685 u54 54),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u91 Z1580 91),(R u121 Z2941 121),(R Z4340 u22 22)⟩,⟨(R u80 Z701 80),(R u101 Z2000 101),Z3200,Z4624⟩,⟨Z1139,Z2392,Z3311,(R Z5433 u22 22)⟩,⟨(R u27 Z1372 27),(R u52 Z2662 52),Z3866,(R Z6456 u34 34)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7767 u34 34) u54 54),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u80 Z1635 80),(R u121 Z2976 121),Z4412⟩,⟨Z776,(R u108 Z2154 108),Z3239,Z4680⟩,⟨Z1194,(R u108 Z2472 108),Z3445,Z5536⟩,⟨(R u27 Z1397 27),(R Z2805 u102 102),(R Z4076 u76 76),(R Z6572 u40 40)⟩⟩,⟨⟨(R Z350 u72 72),Z1762,(R Z3075 u44 44),Z4492⟩,⟨Z922,(R u108 Z2254 108),Z3271,(R (R Z5058 u14 14) u22 22)⟩,⟨Z1228,Z2577,Z3572,Z5579⟩,⟨Z1496,Z2858,(R Z4156 u14 14),(R Z7137 u40 40)⟩⟩,⟨⟨(R u27 Z518 27),(R u101 Z1894 101),(R u121 Z3149 121),Z4550⟩,⟨(R u91 Z982 91),(R u101 Z2316 101),Z3293,Z5334⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z2642 u116 116),Z3722,Z6134⟩,⟨Z1541,(R Z2908 u116 116),Z4276,(R (R Z7570 u40 40) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z7633 u34 34),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1546,(R u57 Z2918 57),Z4300⟩,⟨(R (R (R Z587 u4 4) u16 16) u44 44),(R u101 Z1899 101),Z3186,Z4580⟩,⟨(R u68 Z1021 68),Z2365,Z3300,Z5376⟩,⟨Z1329,(R u52 Z2649 52),Z3783,Z6354⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z7706 u40 40) u46 46),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u91 Z1591 91),(R u57 Z2947 57),(R Z4360 u22 22)⟩,⟨(R Z722 u70 70),(R (R Z2060 u72 72) u102 102),Z3205,Z4644⟩,⟨Z1148,Z2431,Z3316,(R Z5461 u22 22)⟩,⟨(R u91 Z1382 91),(R u101 Z2732 101),Z3880,Z6486⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u76 76),(R (R Z7815 u40 40) u54 54),(R (R (R u68 Z189 68) u72 72) u76 76),(R (R (R u68 Z189 68) u72 72) u76 76)⟩,(R u80 Z1648 80),(R u121 Z2981 121),Z4436⟩,⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z2168,Z3258,Z4700⟩,⟨Z1199,(R u108 Z2478 108),Z3514,Z5546⟩,⟨(R u27 Z1404 27),Z2824,(R Z4100 u76 76),(R Z6622 u40 40)⟩⟩,⟨⟨(R u65 Z443 65),Z1813,Z3105,Z4512⟩,⟨Z933,(R u108 Z2263 108),Z3276,(R Z5116 u14 14)⟩,⟨Z1238,(R Z2588 u116 116),Z3615,Z5614⟩,⟨Z1504,(R u52 Z2877 52),(R Z4184 u14 14),(R Z7228 u34 34)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7650 u34 34),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z1554 27),(R u121 Z2932 121),(R Z4314 u22 22)⟩,⟨(R (R (R Z591 u4 4) u16 16) u44 44),(R u101 Z1986 101),Z3193,Z4596⟩,⟨(R Z1037 u116 116),(R Z2376 u102 102),Z3304,Z5405⟩,⟨Z1351,(R u52 Z2654 52),Z3830,(R Z6372 u40 40)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z7742 u34 34) u40 40) u46 46),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1598 91),(R u57 Z2952 57),Z4380⟩,⟨(R u80 Z753 80),(R u121 Z2093 121),Z3209,Z4660⟩,⟨Z1164,(R (R (R (R Z2457 u16 16) u40 40) u44 44) u46 46),Z3339,(R Z5506 u22 22)⟩,⟨(R u91 Z1388 91),Z2792,Z3885,(R (R Z6546 u34 34) u46 46)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z1654,(R u57 (R u27 Z3014 27) 57),Z4452⟩,⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R u108 Z2198 108),Z3263,Z4716⟩,⟨(R u8 Z1207 8),(R u121 Z2516 121),Z3525,Z5566⟩,⟨(R u91 Z1425 91),Z2841,(R Z4116 u76 76),(R (R Z7099 u40 40) u85 85)⟩⟩,⟨⟨Z504,(R u68 Z1848 68),(R u121 Z3132 121),Z4528⟩,⟨(R u27 Z954 27),(R u108 (R Z2274 u76 76) 108),Z3280,(R Z5146 u14 14)⟩,⟨(R Z1248 u72 72),Z2592,Z3644,Z5776⟩,⟨Z1530,Z2894,Z4228,(R (R Z7266 u40 40) u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7664 u40 40) u54 54),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 Z1566 27),(R u121 Z2937 121),(R Z4328 u22 22)⟩,⟨Z666,(R u101 Z1997 101),Z3197,Z4612⟩,⟨Z1132,(R Z2381 u102 102),Z3308,(R Z5428 u22 22)⟩,⟨Z1357,(R u52 Z2658 52),Z3861,(R (R Z6438 u54 54) u85 85)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z7747 u34 34) u40 40),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1628,(R u121 Z2973 121),Z4402⟩,⟨(R u80 Z758 80),(R (R Z2141 u34 34) u44 44),Z3232,Z4670⟩,⟨Z1183,(R u108 Z2467 108),Z3434,Z5515⟩,⟨(R u91 Z1393 91),(R Z2802 u102 102),(R (R Z4064 u22 22) u76 76),(R Z6564 u34 34)⟩⟩,⟨⟨(R Z347 u72 72),(R u101 (R u65 Z1704 65) 101),(R u121 (R u91 Z3040 91) 121),Z4468⟩,⟨Z898,Z2222,Z3268,Z4728⟩,⟨(R u8 Z1220 8),(R (R Z2566 u34 34) u54 54),Z3568,Z5575⟩,⟨Z1477,Z2855,(R Z4140 u14 14),(R (R Z7129 u34 34) u40 40)⟩⟩,⟨⟨(R Z509 u76 76),(R u68 Z1857 68),(R u121 Z3142 121),Z4542⟩,⟨(R u91 Z971 91),(R u101 Z2310 101),Z3284,Z5329⟩,⟨(R Z1253 u72 72),Z2632,Z3715,(R Z6118 u85 85)⟩,⟨Z1538,Z2901,(R Z4256 u22 22),(R (R Z7523 u34 34) u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7688 u34 34),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z1584 91),(R u121 Z2942 121),(R Z4344 u22 22)⟩,⟨(R u80 Z709 80),Z2009,Z3201,Z4628⟩,⟨(R (R Z1142 u70 70) u85 85),Z2418,Z3312,(R Z5438 u22 22)⟩,⟨(R u27 Z1377 27),(R u52 Z2663 52),Z3868,Z6458⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7770 u40 40) u46 46),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u80 Z1640 80),(R u121 Z2977 121),Z4416⟩,⟨(R u80 Z806 80),(R u108 Z2155 108),Z3240,Z4684⟩,⟨(R Z1195 u85 85),(R u108 Z2473 108),Z3447,Z5537⟩,⟨(R u27 Z1398 27),Z2806,(R Z4080 u76 76),(R Z6590 u54 54)⟩⟩,⟨⟨Z352,(R Z1763 u102 102),(R u108 Z3090 108),Z4496⟩,⟨Z924,(R u108 Z2255 108),Z3272,(R (R Z5089 u14 14) u22 22)⟩,⟨Z1231,Z2584,Z3598,Z5580⟩,⟨(R Z1498 u85 85),Z2859,(R Z4164 u14 14),(R (R Z7146 u40 40) u46 46)⟩⟩,⟨⟨(R u27 Z522 27),(R u101 Z1895 101),(R u121 Z3150 121),Z4552⟩,⟨Z989,(R u101 Z2317 101),Z3294,Z5335⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z2644 u116 116),Z3758,(R Z6138 u40 40)⟩,⟨Z1542,Z2909,Z4280,(R (R Z7588 u34 34) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7643 u34 34),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1548,(R u57 Z2928 57),Z4304⟩,⟨(R (R Z588 u16 16) u44 44),(R u101 Z1901 101),Z3187,Z4584⟩,⟨(R u68 Z1027 68),Z2368,Z3301,Z5377⟩,⟨Z1330,(R u52 Z2650 52),Z3820,(R Z6362 u34 34)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z7720 u46 46) u54 54),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u91 Z1592 91),(R u57 Z2949 57),(R Z4364 u22 22)⟩,⟨Z724,(R (R Z2061 u72 72) u102 102),Z3206,Z4648⟩,⟨Z1151,Z2432,Z3321,(R Z5462 u22 22)⟩,⟨(R u91 Z1383 91),(R u101 Z2734 101),Z3881,(R Z6536 u34 34)⟩⟩,⟨⟨(R (R u68 Z190 68) u72 72),(R u80 Z1649 80),(R u121 Z2982 121),Z4440⟩,⟨(R u80 (R Z826 u76 76) 80),(R Z2193 u44 44),Z3259,Z4704⟩,⟨(R Z1200 u85 85),(R u108 (R u80 Z2479 80) 108),Z3517,Z5548⟩,⟨(R u91 Z1421 91),(R (R Z2829 u39 39) u53 53),(R Z4104 u76 76),(R Z6626 u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z1814,(R u57 Z3106 57),Z4520⟩,⟨Z934,(R u108 Z2266 108),Z3277,(R Z5125 u14 14)⟩,⟨Z1240,(R Z2589 u116 116),Z3616,Z5643⟩,⟨Z1507,Z2887,(R Z4188 u14 14),(R (R Z7249 u34 34) u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7651 u34 34),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u27 Z1558 27),(R u121 Z2933 121),(R Z4316 u22 22)⟩,⟨(R (R (R Z640 u5 5) u14 14) u45 45),(R u101 Z1988 101),Z3194,Z4600⟩,⟨(R (R (R Z1065 u5 5) u22 22) u53 53),(R Z2377 u102 102),Z3305,Z5409⟩,⟨Z1354,(R u52 Z2655 52),Z3854,(R Z6402 u85 85)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z7743 u34 34) u40 40),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1606,(R u57 Z2953 57),Z4392⟩,⟨(R u80 Z754 80),Z2112,Z3210,Z4662⟩,⟨Z1180,(R (R (R Z2458 u16 16) u44 44) u46 46),Z3341,(R Z5507 u22 22)⟩,⟨(R u91 Z1389 91),Z2794,Z3886,(R (R Z6558 u34 34) u54 54)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z1692 65) 101),(R u57 (R u27 Z3015 27) 57),Z4456⟩,⟨(R u1 Z836 1),(R u108 Z2201 108),Z3264,Z4720⟩,⟨(R u8 Z1209 8),(R u121 Z2523 121),Z3545,Z5567⟩,⟨(R u91 Z1427 91),Z2850,(R Z4120 u76 76),(R Z7110 u40 40)⟩⟩,⟨⟨(R Z506 u76 76),(R u68 Z1851 68),(R u121 Z3136 121),Z4532⟩,⟨(R u91 Z964 91),(R u108 (R Z2275 u76 76) 108),Z3281,(R Z5313 u22 22)⟩,⟨(R Z1250 u72 72),(R Z2593 u116 116),Z3645,Z5780⟩,⟨Z1533,Z2895,Z4244,(R Z7335 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7665 u40 40),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u27 Z1571 27),(R u121 Z2938 121),(R Z4332 u22 22)⟩,⟨Z669,(R u101 Z1998 101),Z3198,Z4616⟩,⟨Z1134,Z2382,Z3309,(R Z5431 u22 22)⟩,⟨Z1358,(R u52 Z2660 52),Z3863,(R Z6442 u85 85)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z7756 u34 34) u46 46) u54 54),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1629 u16 16),(R u121 Z2974 121),Z4404⟩,⟨(R u80 Z759 80),(R u108 Z2144 108),Z3233,Z4672⟩,⟨Z1184,(R u108 (R u80 Z2468 80) 108),Z3437,Z5516⟩,⟨(R u27 Z1395 27),(R Z2803 u102 102),(R Z4068 u76 76),(R Z6568 u34 34)⟩⟩,⟨⟨(R Z348 u72 72),(R Z1760 u102 102),(R u121 (R u91 Z3041 91) 121),Z4472⟩,⟨(R Z904 u22 22),(R u108 Z2251 108),Z3269,Z4732⟩,⟨(R u8 Z1221 8),Z2573,Z3569,Z5576⟩,⟨(R Z1494 u85 85),Z2856,(R Z4144 u14 14),(R (R Z7134 u34 34) u54 54)⟩⟩,⟨⟨(R Z511 u76 76),(R u108 (R u68 Z1859 68) 108),(R u121 Z3143 121),Z4544⟩,⟨(R u91 Z977 91),(R u101 Z2311 101),Z3291,Z5330⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2639,Z3716,Z6122⟩,⟨Z1539,Z2905,Z4264,(R (R Z7528 u34 34) u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z7689 u34 34) u40 40),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 Z1585 91),(R u121 Z2943 121),(R Z4348 u22 22)⟩,⟨(R u80 Z710 80),Z2054,Z3202,Z4632⟩,⟨(R (R Z1145 u70 70) u85 85),Z2427,Z3313,(R Z5441 u22 22)⟩,⟨(R u91 Z1378 91),(R u52 Z2665 52),Z3874,(R Z6462 u40 40)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z7805 u40 40) u46 46) u54 54),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u80 Z1642 80),(R u121 Z2978 121),Z4420⟩,⟨(R u80 Z807 80),(R u108 Z2156 108),Z3246,Z4688⟩,⟨(R Z1196 u85 85),(R u108 (R u80 Z2474 80) 108),Z3488,Z5538⟩,⟨(R u27 Z1399 27),Z2811,(R Z4088 u76 76),(R (R Z6606 u40 40) u46 46)⟩⟩,⟨⟨(R u8 (R u6 Z356 6) 8),Z1765,(R u108 Z3094 108),Z4500⟩,⟨Z927,(R u108 Z2257 108),Z3273,(R (R Z5090 u14 14) u22 22)⟩,⟨Z1232,Z2585,Z3601,Z5583⟩,⟨(R Z1499 u85 85),(R u52 Z2864 52),(R Z4168 u14 14),(R (R Z7149 u40 40) u54 54)⟩⟩,⟨⟨(R u27 Z531 27),(R u101 Z1896 101),Z3155,Z4568⟩,⟨(R u52 Z1002 52),(R u101 Z2322 101),Z3295,Z5337⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z2645 u116 116),Z3762,(R Z6140 u40 40)⟩,⟨Z1543,(R Z2910 u116 116),Z4288,(R (R (R Z7589 u34 34) u40 40) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7644 u34 34) u40 40),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1549,(R u121 Z2930 121),Z4308⟩,⟨(R (R Z589 u4 4) u44 44),(R (R u101 Z1904 101) u102 102),Z3188,Z4588⟩,⟨(R u68 Z1029 68),Z2371,Z3302,Z5379⟩,⟨Z1331,(R u52 Z2651 52),Z3821,(R Z6364 u34 34)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z7733 u34 34) u40 40),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u91 Z1596 91),(R u57 Z2950 57),(R Z4368 u22 22)⟩,⟨(R u80 Z751 80),(R (R Z2063 u72 72) u102 102),Z3207,Z4652⟩,⟨Z1152,Z2433,Z3326,(R Z5463 u22 22)⟩,⟨(R u91 Z1384 91),(R u101 Z2740 101),Z3882,(R (R Z6538 u34 34) u40 40)⟩⟩,⟨⟨(R (R (R u68 Z192 68) u72 72) u76 76),(R u80 Z1651 80),(R u57 (R u27 Z3003 27) 57),Z4444⟩,⟨(R u80 (R Z827 u72 72) 80),(R Z2195 u44 44),Z3260,Z4708⟩,⟨Z1201,(R u108 (R u80 Z2480 80) 108),Z3519,Z5549⟩,⟨(R u91 Z1422 91),(R (R Z2830 u39 39) u53 53),(R Z4108 u76 76),(R Z6706 u54 54)⟩⟩,⟨⟨Z459,Z1817,(R u57 Z3112 57),Z4524⟩,⟨Z936,(R u108 (R Z2271 u76 76) 108),Z3278,(R Z5127 u14 14)⟩,⟨Z1242,(R Z2590 u116 116),Z3619,Z5749⟩,⟨Z1513,Z2888,Z4212,(R (R Z7251 u34 34) u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7652 u40 40),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z1560 27),(R u121 Z2934 121),(R Z4320 u22 22)⟩,⟨(R (R (R Z643 u5 5) u14 14) u45 45),(R u101 Z1995 101),Z3195,Z4604⟩,⟨(R (R (R Z1066 u5 5) u22 22) u53 53),(R Z2379 u102 102),Z3306,(R Z5421 u22 22)⟩,⟨Z1355,(R u52 Z2656 52),Z3858,(R (R Z6412 u34 34) u85 85)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z7745 u34 34) u40 40) u54 54),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1621,(R u57 Z2955 57),Z4396⟩,⟨(R u80 Z755 80),Z2117,Z3211,Z4664⟩,⟨Z1181,(R u80 Z2465 80),Z3432,(R Z5508 u22 22)⟩,⟨(R u91 Z1390 91),Z2797,(R Z4056 u76 76),(R (R Z6560 u34 34) u54 54)⟩⟩,⟨⟨Z300,(R u101 (R u65 Z1698 65) 101),(R u121 (R u91 Z3029 91) 121),Z4460⟩,⟨(R Z878 u85 85),(R u108 Z2203 108),Z3265,Z4724⟩,⟨(R u8 Z1211 8),(R u121 Z2529 121),Z3564,Z5572⟩,⟨(R u91 Z1429 91),Z2853,(R Z4124 u14 14),Z7116⟩⟩,⟨⟨(R Z507 u76 76),(R u108 (R u68 Z1853 68) 108),(R u121 Z3137 121),Z4536⟩,⟨(R u91 Z967 91),(R u101 Z2304 101),Z3282,Z5327⟩,⟨(R Z1251 u72 72),Z2594,Z3708,Z5854⟩,⟨Z1535,Z2899,Z4248,(R (R Z7354 u34 34) u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7666 u40 40),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u27 Z1572 27),(R u121 Z2939 121),(R Z4336 u22 22)⟩,⟨(R u80 Z698 80),(R u101 Z1999 101),Z3199,Z4620⟩,⟨Z1136,Z2388,Z3310,(R Z5432 u22 22)⟩,⟨(R u27 Z1365 27),(R u52 Z2661 52),Z3864,(R Z6454 u34 34)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7766 u34 34) u54 54),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1631 u16 16),(R u121 Z2975 121),Z4408⟩,⟨(R u80 Z760 80),(R u108 Z2145 108),Z3234,Z4676⟩,⟨Z1193,(R u80 Z2471 80),Z3439,Z5532⟩,⟨(R u27 Z1396 27),(R Z2804 u102 102),(R Z4072 u76 76),(R Z6570 u40 40)⟩⟩,⟨⟨(R Z349 u72 72),(R Z1761 u102 102),Z3052,Z4488⟩,⟨Z920,(R u108 Z2252 108),Z3270,(R Z4938 u76 76)⟩,⟨(R Z1223 u22 22),Z2574,Z3570,Z5578⟩,⟨(R Z1495 u85 85),Z2857,(R Z4148 u14 14),(R Z7135 u34 34)⟩⟩,⟨⟨Z512,(R u108 (R u68 Z1862 68) 108),(R u121 Z3144 121),Z4548⟩,⟨(R u91 Z980 91),(R u101 Z2313 101),Z3292,Z5331⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z2641 u116 116),Z3719,Z6126⟩,⟨Z1540,(R Z2907 u116 116),Z4272,(R (R Z7540 u40 40) u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7694 u34 34) u54 54),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u91 Z1586 91),(R u121 Z2945 121),(R Z4352 u22 22)⟩,⟨(R u80 Z713 80),(R Z2058 u102 102),Z3203,Z4636⟩,⟨(R (R Z1146 u70 70) u85 85),Z2429,Z3314,(R Z5443 u22 22)⟩,⟨(R u91 Z1379 91),(R u52 Z2667 52),Z3875,(R Z6464 u40 40)⟩⟩,⟨⟨⟨(R u68 Z177 68),(R (R Z7806 u40 40) u46 46),(R u68 Z177 68),(R u68 Z177 68)⟩,(R u80 Z1644 80),(R u121 Z2979 121),Z4424⟩,⟨(R u80 Z813 80),(R u108 Z2157 108),Z3252,Z4692⟩,⟨(R Z1197 u85 85),(R u80 Z2476 80),Z3491,Z5544⟩,⟨(R u27 Z1400 27),Z2813,(R Z4092 u76 76),(R (R Z6608 u40 40) u46 46)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1788 u33 33) u39 39),(R u108 Z3097 108),Z4504⟩,⟨Z930,(R u108 Z2260 108),Z3274,(R (R Z5091 u14 14) u22 22)⟩,⟨Z1234,Z2586,Z3613,Z5612⟩,⟨Z1500,(R u52 Z2866 52),(R Z4176 u14 14),(R Z7150 u40 40)⟩⟩,⟨⟨(R u91 Z557 91),(R u101 Z1897 101),(R (R Z3179 u46 46) u54 54),Z4572⟩,⟨(R Z1010 u4 4),Z2325,Z3297,Z5338⟩,⟨(R u121 (R u91 Z1296 91) 121),Z2646,Z3763,(R Z6158 u54 54)⟩,⟨Z1544,(R Z2911 u116 116),Z4292,(R (R Z7595 u34 34) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15013 ok15013)
