import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s24215 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214464286772) (lf 57349) (lf 57349)) (node (lf 128655344107682) (lf 2023504) (lf 128655344107682) (lf 128655344107682)) (node (lf 12027736550504384708614) (lf 129749620490310) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 17114734785)) (node (node (lf 9961593097067773902854) (lf 774711504548495400) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 62125695672361) (lf 4698177544) (lf 62125695672361) (lf 62125695672361)) (lf 8523620383) (lf 3211569)) (node (node (lf 1946378253) (lf 7084360466799689891884) (lf 1946378253) (lf 1946378253)) (node (lf 1466519) (lf 846754799835119630) (lf 1466519) (lf 1466519)) (lf 62129722662957) (lf 3457393)) (node (node (lf 8265006124671624773776) (lf 16577151002) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139101174472885) (lf 129753110380576) (lf 139101174472885) (lf 139101174472885)) (lf 9224480056518695862450) (lf 878300893853155356))) (node (node (node (lf 1597603) (lf 1035935129564659776) (lf 1597603) (lf 1597603)) (node (lf 11879686285) (lf 792710503452475400) (lf 11879686285) (lf 11879686285)) (lf 15906480269) (lf 3514795)) (node (node (lf 96766755192972) (lf 98965711159348) (lf 96766755192972) (lf 96766755192972)) (node (lf 106114751766697) (lf 78074720927756) (lf 106114751766697) (lf 106114751766697)) (lf 64328745918533) (lf 3195197)) (node (node (lf 18144022454287) (lf 103358119960584) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526453) (lf 720660607338283034) (lf 12953526453) (lf 12953526453)) (lf 62129856929895) (lf 3391869)) (node (node (lf 55528357437477) (lf 98417297113124) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341807) (lf 1062939679261229092) (lf 4228341807) (lf 4228341807)) (lf 16443416757) (lf 1008913529518686238))) (node (node (node (lf 1543577607) (lf 1080987068958376032) (lf 1543577607) (lf 1543577607)) (node (lf 130304812884109) (lf 720660604922314760) (lf 130304812884109) (lf 130304812884109)) (lf 184725470445649) (lf 3211535)) (node (node (lf 2080579607) (lf 8855247889082935050268) (lf 2080579607) (lf 2080579607)) (node (lf 417827) (lf 8781388846397831544844) (lf 417827) (lf 417827)) (lf 13208400242012121219110) (lf 3342663)) (node (node (lf 855771900802187414) (lf 720652909616037900) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738222026805) (lf 1071941381092065306) (lf 35738222026805) (lf 35738222026805)) (lf 9372026984762366017742) (lf 107214867136570)) (node (node (lf 8412526040113757855876) (lf 1112519961656279088) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1581121) (lf 11811717168) (lf 1581121) (lf 1581121)) (lf 8523833435) (lf 92367030124555))) (node (node (node (lf 106507) (lf 138551552344184) (lf 106507) (lf 106507)) (node (lf 131403519221903) (lf 90164517175304) (lf 131403519221903) (lf 131403519221903)) (lf 1843415) (lf 3359011)) (node (node (lf 85231410240267290920763402) (lf 8855247895680004816936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1098981675319574692) (lf 129751768203276) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 8255283307) (lf 3457381)) (node (node (lf 10625756950164884652056) (lf 16577036300) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 95507501207548606221221916) (lf 96767761055776) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1974511) (lf 878297595049787416)) (node (node (lf 31338833158153) (lf 135805524607044) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953559201) (lf 1062952873400778812) (lf 12953559201) (lf 12953559201)) (lf 16980598973) (lf 1144021519279570988)))) (node (node (node (node (lf 286727) (lf 954870335869190202) (lf 286727) (lf 286727)) (node (lf 26941055082509) (lf 135805524607056) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175328519692063621130) (lf 1071986461069115462) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16980385985)) (node (node (lf 96217938927759) (lf 864783497096069160) (lf 96217938927759) (lf 96217938927759)) (node (lf 91882494649641645491191848) (lf 130849266237448) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 1843297) (lf 3375413)) (node (node (lf 4093911069) (lf 135800423866400) (lf 4093911069) (lf 4093911069)) (node (lf 1368215) (lf 78070694838286) (lf 1368215) (lf 1368215)) (lf 13429788193594314407980) (lf 3473779)) (node (node (lf 6644080675) (lf 846764694902824992) (lf 6644080675) (lf 6644080675)) (node (lf 139100905971885) (lf 792723698934480932) (lf 139100905971885) (lf 139100905971885)) (lf 8121131093) (lf 963877533110681628))) (node (node (node (lf 73733) (lf 1144021520621748288) (lf 73733) (lf 73733)) (node (lf 15906218149) (lf 9395339272) (lf 15906218149) (lf 15906218149)) (lf 5436465167) (lf 3211529)) (node (node (lf 221203) (lf 1135012668878323776) (lf 221203) (lf 221203)) (node (lf 132503030833297) (lf 6493974566855176880140) (lf 132503030833297) (lf 132503030833297)) (lf 13134604253569890156580) (lf 3375425)) (node (node (lf 2080595983) (lf 12013043720) (lf 2080595983) (lf 2080595983)) (node (lf 12953526425) (lf 738675006653104154) (lf 12953526425) (lf 12953526425)) (lf 69826572574767) (lf 3383707)) (node (node (lf 88255274378863047984037892) (lf 11006271524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341871) (lf 1062939679261245476) (lf 8523341871) (lf 8523341871)) (lf 974951) (lf 1144021518340046878))) (node (node (node (lf 2617368583) (lf 1035953271707844708) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060967) (lf 1062934181702746120) (lf 61026184060967) (lf 61026184060967)) (lf 8043744303020015894674) (lf 3326223)) (node (node (lf 14429708439) (lf 6641584558137745408030) (lf 14429708439) (lf 14429708439)) (node (lf 1466531) (lf 8707655913298387664908) (lf 1466531) (lf 1466531)) (lf 1108016365720846502) (lf 3260747)) (node (node (lf 1318945) (lf 806234502648332300) (lf 1318945) (lf 1318945)) (node (lf 33539064504365) (lf 129752707727386) (lf 33539064504365) (lf 33539064504365)) (lf 9372026984762097385646) (lf 123158389719136)) (node (node (lf 3154436131) (lf 16577429564) (lf 3154436131) (lf 3154436131)) (node (lf 35738221944865) (lf 11811733552) (lf 35738221944865) (lf 35738221944865)) (lf 17114816699) (lf 1144021519011135528))) (node (node (node (lf 1206980094170578948) (lf 711652313672171544) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16040583343) (lf 1062939679260966920) (lf 16040583343) (lf 16040583343)) (lf 1843353) (lf 3195173)) (node (node (lf 85232590957989897410068490) (lf 7084387486198430908456) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 466967) (lf 720654010268516366) (lf 466967) (lf 466967)) (lf 15906726115) (lf 3457383)) (node (node (lf 106113677910173) (lf 806229005224329230) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557187765) (lf 103364830920736) (lf 106115557187765) (lf 106115557187765)) (lf 1974449) (lf 954870333587488792)) (node (node (lf 97318121824421) (lf 12013142086) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953460897) (lf 130854501072956) (lf 12953460897) (lf 12953460897)) (lf 1139548161054703804) (lf 1035935128356700206)))) (node (node (node (node (lf 1204357) (lf 1035935129162006586) (lf 1204357) (lf 1204357)) (node (lf 59926672416781) (lf 16577822828) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925325) (lf 130857722298476) (lf 1925325) (lf 1925325)) (lf 139654889996480)) (node (node (lf 927837190414786694) (lf 1026915282704957484) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 97318524526761) (lf 130849266253832) (lf 97318524526761) (lf 97318524526761)) (lf 7181475939) (lf 3359031)) (node (node (lf 103914654638235) (lf 98415820259336) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825639465) (lf 78070694854670) (lf 3825639465) (lf 3825639465)) (lf 139104127590573) (lf 3424633)) (node (node (lf 15235063971) (lf 16577200160) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401697964) (lf 8707655926492527198244) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 8389566517) (lf 1080971123422527516))) (node (node (node (lf 2483134469) (lf 1135023667417153620) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 738668406630367240) (lf 97318390243469) (lf 97318390243469)) (lf 909391) (lf 3326217)) (node (node (lf 5704458259) (lf 6346436649659320827928) (lf 5704458259) (lf 5704458259)) (node (lf 8855301943827497320616) (lf 87970325725196) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 16443613413) (lf 3178821)) (node (node (lf 88521357615255) (lf 1466376) (lf 88521357615255) (lf 88521357615255)) (node (lf 11585104751533025091634) (lf 96767358402586) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 110620845065368920025317422) (lf 138551552344075)) (node (node (lf 125905692598437) (lf 1071946878650048548) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575583) (lf 129753378816036) (lf 12953575583) (lf 12953575583)) (lf 2023639) (lf 878304193193394216))) (node (node (node (lf 10134610055) (lf 1144039662764933220) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 87965493886984) (lf 61026049777679) (lf 61026049777679)) (lf 1531287650685304900) (lf 3162395)) (node (node (lf 2214797321) (lf 7084324435803647606824) (lf 2214797321) (lf 2214797321)) (node (lf 4094074917) (lf 76971183210508) (lf 4094074917) (lf 4094074917)) (lf 1892521) (lf 3211601)) (node (node (lf 35736342749209) (lf 98415686483980) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860061) (lf 738678304516898848) (lf 68723570860061) (lf 68723570860061)) (lf 62129856946225) (lf 131954482741360)) (node (node (lf 15503532199) (lf 12013060164) (lf 15503532199) (lf 15503532199)) (node (lf 11806208975238779502624) (lf 1062946276331094064) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 68727732019261) (lf 878307491996762156))) (node (node (node (lf 95117487743109) (lf 1008889889079164952) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959783715618958) (lf 96761721257992) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 745499) (lf 3408169)) (node (node (lf 981871590655615122) (lf 864783495485456424) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93696104730989123072213014) (lf 8707583856803861233678) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1958123) (lf 3244397)) (node (node (lf 106113677893785) (lf 98415820718094) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399665325) (lf 10737975328) (lf 103916399665325) (lf 103916399665325)) (lf 811091) (lf 1080971123154092056)) (node (node (lf 11879653541) (lf 129749620408371) (lf 11879653541) (lf 11879653541)) (node (lf 581699) (lf 130849266253892) (lf 581699) (lf 581699)) (lf 14093884496544902529086) (lf 1144021519413788718)))) (node (node (node (node (lf 1335431) (lf 1144021520219095098) (lf 1335431) (lf 1335431)) (node (lf 59927477723149) (lf 1112519965682810988) (lf 59927477723149) (lf 59927477723149)) (lf 1794243) (lf 3195139)) (node (node (lf 97316511015053) (lf 1144008873016803372) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524493969) (lf 15972810760) (lf 97318524493969) (lf 97318524493969)) (lf 8634112179769926238370) (lf 3522871)) (node (node (lf 103364831715482) (lf 87968916439048) (lf 103364831715482) (lf 103364831715482)) (node (lf 8120705081) (lf 1071934784022380558) (lf 8120705081) (lf 8120705081)) (lf 9298240007368015970476) (lf 3539321)) (node (node (lf 24741763391523) (lf 846775147242684452) (lf 24741763391523) (lf 24741763391523)) (node (lf 4362592315) (lf 8707709969688055742500) (lf 4362592315) (lf 4362592315)) (lf 16980549845) (lf 878296495940796446))) (node (node (node (lf 4630814725) (lf 117660831383638) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 78070694395912) (lf 130304007577741) (lf 130304007577741)) (lf 1513271053890756686) (lf 3260685)) (node (node (lf 5704687641) (lf 9297915703657241051164) (lf 5704687641) (lf 5704687641)) (node (lf 8855301943827363070096) (lf 738667309400621068) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1099008066820260004) (lf 3342661)) (node (node (lf 105014166282383) (lf 135805524606984) (lf 105014166282383) (lf 105014166282383)) (node (lf 16845873339) (lf 10335322138) (lf 16845873339) (lf 16845873339)) (lf 132507191861423) (lf 107213659177000)) (node (node (lf 8412526040113757855906) (lf 98418102419504) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325179) (lf 103365904662576) (lf 17114325179) (lf 17114325179)) (lf 2056315) (lf 954870334661230632))) (node (node (node (lf 1188963496369373188) (lf 1144040762276560998) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879702671) (lf 1062937480237678600) (lf 11879702671) (lf 11879702671)) (lf 5839052823) (lf 3326235)) (node (node (lf 10805780631) (lf 9297942731852075089960) (lf 10805780631) (lf 10805780631)) (node (lf 846777897163571364) (lf 9395814412) (lf 846777897163571364) (lf 846777897163571364)) (lf 1974441) (lf 3391829)) (node (node (lf 53328528777241) (lf 98415686582284) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311917) (lf 8781388857392947822624) (lf 68723839311917) (lf 68723839311917)) (lf 1657386792661942320) (lf 139651064135806)) (node (node (lf 1384489) (lf 1466436) (lf 1384489) (lf 1384489)) (node (lf 12953575601) (lf 12617023548) (lf 12953575601) (lf 12953575601)) (lf 1711436586065756220) (lf 1035935128222482476))) (node (node (node (lf 918828891648401540) (lf 864776900026302492) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737416622121) (lf 103358656905224) (lf 35737416622121) (lf 35737416622121)) (lf 6510305311) (lf 3391789)) (node (node (lf 1286173) (lf 1134999473396580392) (lf 1286173) (lf 1286173)) (node (lf 1515671) (lf 8707601871202370748430) (lf 1515671) (lf 1515671)) (lf 62129722712165) (lf 3211631)) (node (node (lf 106113677861009) (lf 1071955127135223822) (lf 106113677861009) (lf 106113677861009)) (node (lf 139100906021037) (lf 1062937480237989920) (lf 139100906021037) (lf 139100906021037)) (lf 2056419) (lf 878288799225069596)) (node (node (lf 12550791341) (lf 130849870561350) (lf 12550791341) (lf 12550791341)) (node (lf 1459221259480481796) (lf 15838576708) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 17114833137) (lf 1008913530995081268))))) (node (node (node (node (node (lf 155653) (lf 1135014320561684532) (lf 155653) (lf 155653)) (node (lf 128655344124066) (lf 129749620490291) (lf 128655344124066) (lf 128655344124066)) (node (lf 745551) (lf 130849266335814) (lf 745551) (lf 745551)) (lf 17114603713)) (node (node (lf 9961593105863866925062) (lf 783718703803252776) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 62126769446957) (lf 5369266184) (lf 62126769446957) (lf 62126769446957)) (lf 6107619359) (lf 3244337)) (node (node (lf 4093878299) (lf 8412526040109193527340) (lf 4093878299) (lf 4093878299)) (node (lf 1564839) (lf 846754799969337358) (lf 1564839) (lf 1564839)) (lf 68727060930605) (lf 3482023)) (node (node (lf 8265006124671490523280) (lf 1071955127940530202) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115557073053) (lf 130852622024736) (lf 106115557073053) (lf 106115557073053)) (lf 2007157) (lf 878304192388087836))) (node (node (node (lf 873787397950718084) (lf 1080971125838446656) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15906250925) (lf 846753699786227720) (lf 15906250925) (lf 15906250925)) (lf 5436465223) (lf 3547567)) (node (node (lf 792721505079378060) (lf 864793392700719162) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 97318390276241) (lf 8707502790911056789516) (lf 97318390276241) (lf 97318390276241)) (lf 64328745918501) (lf 3277117)) (node (node (lf 2214846491) (lf 103366105989128) (lf 2214846491) (lf 2214846491)) (node (lf 12416622761) (lf 87971265249306) (lf 12416622761) (lf 12416622761)) (lf 62129856929839) (lf 3416479)) (node (node (lf 55528894308389) (lf 90165322604580) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341791) (lf 1071946878650187812) (lf 4228341791) (lf 4228341791)) (lf 1135041811574325428) (lf 1026927928028200990))) (node (node (node (lf 2617319431) (lf 123158389522528) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488437388) (lf 738675003700232200) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 5839167571) (lf 3244303)) (node (node (lf 5838675991) (lf 9371756723147742019612) (lf 5838675991) (lf 5838675991)) (node (lf 417811) (lf 792710504794947596) (lf 417811) (lf 417811)) (lf 13208400238163494748198) (lf 3162443)) (node (node (lf 855771900802187406) (lf 806232303625043980) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 35738222026797) (lf 10335420442) (lf 35738222026797) (lf 35738222026797)) (lf 9372026984762366017710) (lf 107215269789760)) (node (node (lf 2751782947) (lf 103366106054716) (lf 2751782947) (lf 2751782947)) (node (lf 35738356260913) (lf 1062946276330995760) (lf 35738356260913) (lf 35738356260913)) (lf 8523833403) (lf 92367030345768))) (node (node (node (lf 122891) (lf 139651063988344) (lf 122891) (lf 122891)) (node (lf 11745419407) (lf 90164651393032) (lf 11745419407) (lf 11745419407)) (lf 1761433) (lf 3391779)) (node (node (lf 85232590831888008332066826) (lf 810740299956912168) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 466995) (lf 130851279847436) (lf 466995) (lf 466995)) (lf 7449960547) (lf 3539301)) (node (node (lf 10625756967207516225564) (lf 1062947927746248716) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 95509714830349899919622172) (lf 8707655924293503942688) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 16175194289) (lf 878300893584719896)) (node (node (lf 31339370061833) (lf 130853897093188) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115288670369) (lf 1071960072789737532) (lf 106115288670369) (lf 106115288670369)) (lf 16980549869) (lf 878300895061114926)))) (node (node (node (node (lf 548871) (lf 963877535123947578) (lf 548871) (lf 548871)) (node (lf 59926672416805) (lf 15838576691) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695949) (lf 15838576720) (lf 1695949) (lf 1695949)) (lf 16175079617)) (node (node (lf 113811198713999) (lf 1134999474738790440) (lf 113811198713999) (lf 113811198713999)) (node (lf 11216124826914795126824) (lf 5369282568) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 6510223393) (lf 3391797)) (node (node (lf 33537319477261) (lf 2023475) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023575) (lf 9530015758) (lf 2023575) (lf 2023575)) (lf 13429788193594314358828) (lf 3252619)) (node (node (lf 10699552943005363372067) (lf 98417028661280) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 139100905971869) (lf 792723699068698660) (lf 139100905971869) (lf 139100905971869)) (lf 8121131061) (lf 1008913529384468508))) (node (node (node (lf 2483101701) (lf 1035944475614822484) (lf 2483101701) (lf 2483101701)) (node (lf 12684992653) (lf 1062926485121237000) (lf 12684992653) (lf 12684992653)) (lf 647239) (lf 3227913)) (node (node (lf 10403111059) (lf 1080989264559079524) (lf 10403111059) (lf 10403111059)) (node (lf 106114751733905) (lf 6936696424625011425292) (lf 106114751733905) (lf 106114751733905)) (lf 15906676963) (lf 3440961)) (node (node (lf 4228112411) (lf 12013060104) (lf 4228112411) (lf 4228112411)) (node (lf 12416524441) (lf 90170288537626) (lf 12416524441) (lf 12416524441)) (lf 61030076833839) (lf 3441023)) (node (node (lf 88255274414891845003001860) (lf 12013830180) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341855) (lf 1071946878650204196) (lf 8523341855) (lf 8523341855)) (lf 974935) (lf 878296496611885096))) (node (node (node (lf 4764852231) (lf 1080989267981631588) (lf 4764852231) (lf 4764852231)) (node (lf 34637904994319) (lf 738678302235164680) (lf 34637904994319) (lf 34637904994319)) (lf 1744981) (lf 3178773)) (node (node (lf 7895918115861830975622) (lf 9297915704756752678942) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466515) (lf 846753700323491852) (lf 1466515) (lf 1466515)) (lf 1892581) (lf 3293515)) (node (node (lf 18144022470681) (lf 806241099718197260) (lf 18144022470681) (lf 18144022470681)) (node (lf 33539064504349) (lf 130852219371546) (lf 33539064504349) (lf 33539064504349)) (lf 9372022478413690945710) (lf 125357412974692)) (node (node (lf 6912532515) (lf 1062952878165819452) (lf 6912532515) (lf 6912532515)) (node (lf 35737953509409) (lf 1062946276331012144) (lf 35737953509409) (lf 35737953509409)) (lf 16846119099) (lf 878297596391964716))) (node (node (node (lf 1206988890263601156) (lf 810731505474502680) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16040452239) (lf 1071946878649925640) (lf 16040452239) (lf 16040452239)) (lf 123159665344664) (lf 3227941)) (node (node (lf 102815008792731) (lf 837761897721184296) (lf 102815008792731) (lf 102815008792731)) (node (lf 417831) (lf 720654010402734094) (lf 417831) (lf 417831)) (lf 16846266603) (lf 3539303)) (node (node (lf 88521357598865) (lf 806232303759261710) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115557187757) (lf 8781496943784004911136) (lf 106115557187757) (lf 106115557187757)) (lf 1007733) (lf 1008913529116033048)) (node (node (lf 11342766245) (lf 7986610246) (lf 11342766245) (lf 11342766245)) (node (lf 7121298999747529801888) (lf 5369282628) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2089087) (lf 1080971124630487086)))) (node (node (node (node (lf 1335429) (lf 1080971125435793466) (lf 1335429) (lf 1335429)) (node (lf 33538124849165) (lf 15972810803) (lf 33538124849165) (lf 33538124849165)) (lf 1695939) (lf 139654084690112)) (node (node (lf 927837191354318991) (lf 1080958478233501740) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 106114751783085) (lf 655368) (lf 106114751783085) (lf 106114751783085)) (lf 6778806307) (lf 3408183)) (node (node (lf 103914386186381) (lf 98416625664008) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120639541) (lf 9530032142) (lf 8120639541) (lf 8120639541)) (lf 9298240007368016167116) (lf 3449251)) (node (node (lf 1368227) (lf 1062947929088426016) (lf 1368227) (lf 1368227)) (node (lf 9298023808194401697948) (lf 846766894463025188) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 7852564565) (lf 107212853674012))) (node (node (node (lf 4630618117) (lf 1144030866671910996) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 846754799297871880) (lf 130304007577765) (lf 130304007577765)) (lf 647183) (lf 3178765)) (node (node (lf 5704491027) (lf 6641584557038233780252) (lf 5704491027) (lf 5704491027)) (node (lf 8855234388183685070992) (lf 8707583855704349605900) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15906676901) (lf 3195205)) (node (node (lf 88521357615247) (lf 974856) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178124558541550665754) (lf 8707655920994969059354) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 110621361578709332567638062) (lf 107212585435160)) (node (node (lf 125906229469349) (lf 1071955128611618852) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114341567) (lf 130852890460196) (lf 17114341567) (lf 17114341567)) (lf 206716307161204) (lf 864783491727163403))) (node (node (node (lf 11208351879) (lf 1080990367493259366) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567662002214) (lf 87965628104712) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 16376307922) (lf 3195163)) (node (node (lf 3825410057) (lf 6641611585233067819048) (lf 3825410057) (lf 3825410057)) (node (lf 93091568025198314593337380) (lf 9395798028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1974501) (lf 3244369)) (node (node (lf 53328528793625) (lf 135799081828364) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738221977645) (lf 738678305187987488) (lf 35738221977645) (lf 35738221977645)) (lf 62129856716849) (lf 13087408248)) (node (node (lf 15503515811) (lf 12013142084) (lf 15503515811) (lf 15503515811)) (node (lf 11806208975238511067168) (lf 1071953475720052784) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 68727329366077) (lf 954870334929666092))) (node (node (node (lf 95118293082253) (lf 83572548370456) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 11811553288) (lf 1450033) (lf 1450033)) (lf 14698569883) (lf 3424553)) (node (node (lf 981886983952629915) (lf 9298023796645367906344) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515699) (lf 6936714440123032567822) (lf 1515699) (lf 1515699)) (lf 1925347) (lf 3309933)) (node (node (lf 106113677893777) (lf 9529876494) (lf 106113677893777) (lf 106113677893777)) (node (lf 103916399665309) (lf 1062937480237973536) (lf 103916399665309) (lf 103916399665309)) (lf 111830139851395718072385586) (lf 107212585238552)) (node (node (lf 12416524453) (lf 129754385449030) (lf 12416524453) (lf 12416524453)) (node (lf 1728707) (lf 655428) (lf 1728707) (lf 1728707)) (lf 17114816751) (lf 878304193998700596)))) (node (node (node (node (lf 1597575) (lf 954870336271843392) (lf 1597575) (lf 1597575)) (node (lf 11068532865974057410596) (lf 693631310173929480) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 1925315) (lf 3227907)) (node (node (lf 97317584773263) (lf 95667176276014) (lf 97317584773263) (lf 97317584773263)) (node (lf 132503030849705) (lf 1071986461069115400) (lf 132503030849705) (lf 132503030849705)) (lf 1876069) (lf 3359035)) (node (node (lf 103364630364300) (lf 98417296834568) (lf 103364630364300) (lf 103364630364300)) (node (lf 3825541145) (lf 129751902421006) (lf 3825541145) (lf 3825541145)) (lf 9298226494919463764140) (lf 3187075)) (node (node (lf 55528088969251) (lf 90164517298212) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362592303) (lf 90164651655204) (lf 4362592303) (lf 4362592303)) (lf 16980549813) (lf 878300893987373086))) (node (node (node (lf 11074117765) (lf 1135024766928781398) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 9529573384) (lf 103915460010125) (lf 103915460010125)) (lf 184724396580942) (lf 3293453)) (node (node (lf 5704687645) (lf 6641602571436743295004) (lf 5704687645) (lf 5704687645)) (node (lf 1466419) (lf 738667310071709708) (lf 1466419) (lf 1466419)) (lf 1892455) (lf 3162439)) (node (node (lf 87421577519247) (lf 130849266098184) (lf 87421577519247) (lf 87421577519247)) (node (lf 138001394393243) (lf 84667764621338) (lf 138001394393243) (lf 138001394393243)) (lf 140203773485231) (lf 107213927612460)) (node (node (lf 8412490009117514285188) (lf 11811577904) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 8707709976285125509168) (lf 12819226783) (lf 12819226783)) (lf 8523849851) (lf 1026927928699289640))) (node (node (node (lf 1188972292462395396) (lf 131954482544752) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16040468655) (lf 1071944679626637320) (lf 16040468655) (lf 16040468655)) (lf 14430134423) (lf 3178785)) (node (node (lf 12416458905) (lf 6862999535715749363752) (lf 12416458905) (lf 12416458905)) (node (lf 9002857885867424759972) (lf 1071933684510670860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 131956832239784) (lf 3318163)) (node (node (lf 53330676293661) (lf 9395658764) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311901) (lf 792721499911225376) (lf 68723839311901) (lf 68723839311901)) (lf 16175194349) (lf 878287699444989976)) (node (node (lf 22542605918217) (lf 974916) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953559225) (lf 1062952873400762428) (lf 12953559225) (lf 12953559225)) (lf 1711436586065690684) (lf 1080971124496269356))) (node (node (node (lf 918828892453732493) (lf 954848892573876252) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 62125695688745) (lf 12616957960) (lf 62125695688745) (lf 62125695688745)) (lf 8523620439) (lf 3440943)) (node (node (lf 2214830107) (lf 1144006672785539112) (lf 2214830107) (lf 2214830107)) (node (lf 2023609) (lf 8781388847497343172622) (lf 2023609) (lf 2023609)) (lf 62129722712109) (lf 3285391)) (node (node (lf 123708011454609) (lf 738675004706947098) (lf 123708011454609) (lf 123708011454609)) (node (lf 139100906021021) (lf 1071944679626948640) (lf 139100906021021) (lf 139100906021021)) (lf 2056371) (lf 878294296783290396)) (node (node (lf 102266259734690) (lf 655411) (lf 102266259734690) (lf 102266259734690)) (node (lf 12027736550504854511682) (lf 15972810820) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 17114833121) (lf 1026927929504596020))))) (node (node (node (node (node (lf 90119) (lf 1144021519816441908) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 129754385449040) (lf 1417261) (lf 1417261)) (node (lf 876623) (lf 15838576710) (lf 876623) (lf 876623)) (lf 16980517089)) (node (node (lf 9961593105864873598986) (lf 810740301567524904) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 62126769446953) (lf 557064) (lf 62126769446953) (lf 62126769446953)) (lf 8523571231) (lf 3309873)) (node (node (lf 33537051025421) (lf 1080959576134516782) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564823) (lf 103363622961166) (lf 1564823) (lf 1564823)) (lf 68726792429613) (lf 3359091)) (node (node (lf 1335331) (lf 738678303241830432) (lf 1335331) (lf 1335331)) (node (lf 139101174472861) (lf 8781713116566119088160) (lf 139101174472861) (lf 139101174472861)) (lf 8389599349) (lf 878307490923020316))) (node (node (node (lf 1089541) (lf 107215269593152) (lf 1089541) (lf 1089541)) (node (lf 12684992677) (lf 76970377445384) (lf 12684992677) (lf 12684992677)) (lf 663631) (lf 3383707)) (node (node (lf 96767761850510) (lf 1026926277821235264) (lf 96767761850510) (lf 96767761850510)) (node (lf 132503030833321) (lf 84671790792716) (lf 132503030833321) (lf 132503030833321)) (lf 59930162274341) (lf 3309885)) (node (node (lf 2214846479) (lf 103362079457288) (lf 2214846479) (lf 2214846479)) (node (lf 12416622745) (lf 8781370839695903424538) (lf 12416622745) (lf 12416622745)) (lf 69826572574823) (lf 3539325)) (node (node (lf 55528894341157) (lf 98417297195044) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341883) (lf 90165322760228) (lf 8523341883) (lf 8523341883)) (lf 991351) (lf 1080971123556745246))) (node (node (node (lf 4764803079) (lf 1135030264486920288) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 792718200033984520) (lf 1433647) (lf 1433647)) (lf 6107603027) (lf 3260687)) (node (node (lf 10671562903) (lf 8855274910680699322396) (lf 10671562903) (lf 10671562903)) (node (lf 1482931) (lf 792710504929165324) (lf 1482931) (lf 1482931)) (lf 16040911075) (lf 3195211)) (node (node (lf 855771900802154638) (lf 720652914179440652) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35738222026781) (lf 1062934181703188506) (lf 35738222026781) (lf 35738222026781)) (lf 8855513644349823500462) (lf 116561319952468)) (node (node (lf 3154452519) (lf 12616958003) (lf 3154452519) (lf 3154452519)) (node (lf 35738356162593) (lf 1071953475719954480) (lf 35738356162593) (lf 35738356162593)) (lf 17114833147) (lf 107213658980392))) (node (node (node (lf 221195) (lf 1144052856904466556) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 90165322481672) (lf 16040452263) (lf 16040452263)) (lf 1843413) (lf 3457315)) (node (node (lf 85232590957989897477251082) (lf 9297969753449839362088) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 516153) (lf 84671925010446) (lf 516153) (lf 516153)) (lf 8255299691) (lf 3359079)) (node (node (lf 10625756967207516209176) (lf 1112518859728715788) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95509714816837451367415836) (lf 8781442900588476366880) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1974509) (lf 878304192119652376)) (node (node (lf 10920724719606218145828) (lf 135805658841156) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12953526449) (lf 12617121852) (lf 12953526449) (lf 12953526449)) (lf 16980549821) (lf 878307492130979886)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008913531397734458) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350157) (lf 15839158380) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679555) (lf 15972810832) (lf 1679555) (lf 1679555)) (lf 139654890127584)) (node (node (lf 783713206245908614) (lf 810742500590780460) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11216124835161333678124) (lf 573448) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1843361) (lf 3424565)) (node (node (lf 4093878285) (lf 98415686025224) (lf 4093878285) (lf 4093878285)) (node (lf 9076653869361316282518) (lf 1062927584633323534) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 139104396091621) (lf 3375481)) (node (node (lf 11208532131) (lf 98417028759584) (lf 11208532131) (lf 11208532131)) (node (lf 139100905906333) (lf 792723699739787300) (lf 139100905906333) (lf 139100905906333)) (lf 8389566565) (lf 1026927927893983260))) (node (node (node (lf 4630585349) (lf 1080980471888609364) (lf 4630585349) (lf 4630585349)) (node (lf 15906349229) (lf 1071933684510195720) (lf 15906349229) (lf 15906349229)) (lf 7449731143) (lf 3260681)) (node (node (lf 14161240211) (lf 1144039659342381156) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 720652910756888588) (lf 132504104607889) (lf 132504104607889)) (lf 15369789605) (lf 3522881)) (node (node (lf 2080563215) (lf 12013142024) (lf 2080563215) (lf 2080563215)) (node (lf 864792845361676440) (lf 792718201510559770) (lf 864792845361676440) (lf 864792845361676440)) (lf 69826438291503) (lf 3473791)) (node (node (lf 88255274414894044026257412) (lf 16577232932) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575611) (lf 11006509092) (lf 12953575611) (lf 12953575611)) (lf 2089207) (lf 878297596123529256))) (node (node (node (lf 4764917767) (lf 125357412778084) (lf 4764917767) (lf 4764917767)) (node (lf 61027123601455) (lf 792721498568917000) (lf 61027123601455) (lf 61027123601455)) (lf 5704933445) (lf 3227925)) (node (node (lf 1253401) (lf 6420241649148895789096) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 103363488743436) (lf 1482805) (lf 1482805)) (lf 15504023721) (lf 3342667)) (node (node (lf 35736342749213) (lf 1112485874379390988) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570860085) (lf 6493992592248802672672) (lf 68723570860085) (lf 68723570860085)) (lf 1974385) (lf 126456924602470)) (node (node (lf 6912598055) (lf 1071960072789655603) (lf 6912598055) (lf 6912598055)) (node (lf 11806208975238779568176) (lf 1071953475719970864) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 9372081034554964132026) (lf 878300894926897196))) (node (node (node (lf 1206988891270258698) (lf 837753103238774808) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 131403384938639) (lf 846773490995822600) (lf 131403384938639) (lf 131403384938639)) (lf 745555) (lf 3309861)) (node (node (lf 120409073901723) (lf 9297996775047603634216) (lf 120409073901723) (lf 120409073901723)) (node (lf 516135) (lf 720654011073822734) (lf 516135) (lf 516135)) (lf 1941739) (lf 3178861)) (node (node (lf 106113677910161) (lf 806234502782550030) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115557187741) (lf 87965628399648) (lf 106115557187741) (lf 106115557187741)) (lf 1007715) (lf 1026927927625547800)) (node (node (lf 11879653543) (lf 573491) (lf 11879653543) (lf 11879653543)) (node (lf 1597507) (lf 573508) (lf 1597507) (lf 1597507)) (lf 8523833455) (lf 107214061633582)))) (node (node (node (node (lf 1597573) (lf 107214866939962) (lf 1597573) (lf 1597573)) (node (lf 59927477723173) (lf 15973376110) (lf 59927477723173) (lf 59927477723173)) (lf 1794255) (lf 138554573062336)) (node (node (lf 927837191354310790) (lf 94567664648236) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 97318524526737) (lf 129749620490248) (lf 97318524526737) (lf 97318524526737)) (lf 6913024035) (lf 3424567)) (node (node (lf 103914654638221) (lf 87964353036296) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362543145) (lf 1071934784022298638) (lf 4362543145) (lf 4362543145)) (lf 9298240007368016167084) (lf 3473785)) (node (node (lf 1859747) (lf 1071944679626792992) (lf 1859747) (lf 1859747)) (node (lf 9298023808193998979228) (lf 846766894597242916) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 7852433461) (lf 1135014318951071772))) (node (node (node (lf 303109) (lf 1008923977362178134) (lf 303109) (lf 303109)) (node (lf 103915728511117) (lf 78069889089544) (lf 103915728511117) (lf 103915728511117)) (lf 7449731087) (lf 3195149)) (node (node (lf 3557007385) (lf 6862945485923151052828) (lf 3557007385) (lf 3557007385)) (node (lf 8855301943827497320592) (lf 8781370831999322030092) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 16443547813) (lf 3227973)) (node (node (lf 105014166282395) (lf 2023432) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819341499) (lf 103364428267546) (lf 12819341499) (lf 12819341499)) (lf 110621361578709332299202606) (lf 107212853870620)) (node (node (lf 125906229502117) (lf 98418102403120) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325103) (lf 8781713118765142343716) (lf 12819325103) (lf 12819325103)) (lf 1693419988264583224) (lf 864783491928686632))) (node (node (node (lf 22541666164743) (lf 126456924405862) (lf 22541666164743) (lf 22541666164743)) (node (lf 11879702695) (lf 87966299193352) (lf 11879702695) (lf 11879702695)) (lf 1761367) (lf 3244315)) (node (node (lf 31338296188937) (lf 6862972514117985091624) (lf 31338296188937) (lf 31338296188937)) (node (lf 103916265447589) (lf 1062926485121695756) (lf 103916265447589) (lf 103916265447589)) (lf 16175112361) (lf 3293521)) (node (node (lf 53330676293663) (lf 98415686500364) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221977629) (lf 90170691190816) (lf 35738221977629) (lf 35738221977629)) (lf 62129722499121) (lf 138551552508028)) (node (node (lf 15503581351) (lf 16576544836) (lf 15503581351) (lf 15503581351)) (node (lf 11806208974138999439392) (lf 129754184122416) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 1711436586065756268) (lf 1008913530458210348))) (node (node (node (lf 774704907479523460) (lf 774704907478728732) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941189365801) (lf 1062946276330831880) (lf 26941189365801) (lf 26941189365801)) (lf 16846119067) (lf 3457321)) (node (node (lf 981886983818403986) (lf 9371810772940340330536) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564857) (lf 738668408912248846) (lf 1564857) (lf 1564857)) (lf 2056427) (lf 3342701)) (node (node (lf 123705863938193) (lf 12013649934) (lf 123705863938193) (lf 123705863938193)) (node (lf 139100906021045) (lf 1071944679626932256) (lf 139100906021045) (lf 139100906021045)) (lf 2056437) (lf 1135014318682636312)) (node (node (lf 12416589993) (lf 130849266253875) (lf 12416589993) (lf 12416589993)) (node (lf 1859779) (lf 129749620490308) (lf 1859779) (lf 1859779)) (lf 17114718399) (lf 878307492533633076)))) (node (node (node (node (lf 1335443) (lf 1008913531800387648) (lf 1335443) (lf 1335443)) (node (lf 11879686309) (lf 720652908340805640) (lf 11879686309) (lf 11879686309)) (lf 1925339) (lf 3252619)) (node (node (lf 97317584773261) (lf 1135002773273673774) (lf 97317584773261) (lf 97317584773261)) (node (lf 106114751783057) (lf 5903597691702104670220) (lf 106114751783057) (lf 106114751783057)) (lf 59930162520133) (lf 3440955)) (node (node (lf 103364831715468) (lf 96760446189576) (lf 103364831715468) (lf 103364831715468)) (node (lf 8120639529) (lf 130851414065166) (lf 8120639529) (lf 8120639529)) (lf 9298240007367613317292) (lf 3219847)) (node (node (lf 55528357404707) (lf 98417297096740) (lf 55528357404707) (lf 55528357404707)) (node (lf 4362592287) (lf 90165322743844) (lf 4362592287) (lf 4362592287)) (lf 16443547861) (lf 878304192522305566))) (node (node (node (lf 1105927) (lf 1144031966183538774) (lf 1105927) (lf 1105927)) (node (lf 130304812884133) (lf 1062927584632881160) (lf 130304812884133) (lf 130304812884133)) (lf 184725470322766) (lf 3326221)) (node (node (lf 10182836931263069306884) (lf 6641611578635998052380) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 434227) (lf 90169349013516) (lf 434227) (lf 434227)) (lf 61029808365639) (lf 3211591)) (node (node (lf 105014032031887) (lf 130853897093128) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150620029082) (lf 10335338522) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 140203773452463) (lf 107214061830190)) (node (node (lf 8412526037914533249156) (lf 12013928496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325167) (lf 96761721421872) (lf 17114325167) (lf 17114325167)) (lf 8389615707) (lf 1035935127954047016))) (node (node (node (lf 1188972293469052934) (lf 1135039060579942512) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 97318524477583) (lf 792723697592205320) (lf 97318524477583) (lf 97318524477583)) (lf 135254360342678) (lf 3277089)) (node (node (lf 101165808427158) (lf 7084360464600666636328) (lf 101165808427158) (lf 101165808427158)) (node (lf 1098981675520925874) (lf 9395896332) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 1925227) (lf 3375461)) (node (node (lf 53330676293657) (lf 12013633548) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570810925) (lf 792721500045443104) (lf 68723570810925) (lf 68723570810925)) (lf 16175194349) (lf 878294296514854936)) (node (node (lf 26940786663433) (lf 2023492) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115557105825) (lf 1071960072789721148) (lf 106115557105825) (lf 106115557105825)) (lf 1711436585663037500) (lf 107213927415852))) (node (node (node (lf 918828892453707908) (lf 1080949682140479516) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 62126769446959) (lf 1062952873400696840) (lf 62126769446959) (lf 62126769446959)) (lf 6510272543) (lf 3522863)) (node (node (lf 18143888236557) (lf 9372080988917983051816) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564851) (lf 96766553096206) (lf 1564851) (lf 1564851)) (lf 59930565189677) (lf 3309935)) (node (node (lf 8264866511433774596240) (lf 98416626024474) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115557138605) (lf 10738073632) (lf 106115557138605) (lf 106115557138605)) (lf 1859763) (lf 878296495806578716)) (node (node (lf 128654538801314) (lf 1466448) (lf 128654538801314) (lf 128654538801314)) (node (lf 12027664488512300269574) (lf 1071986461069115460) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 17114833089) (lf 1035935128759353396))))) (node (node (node (node (node (lf 155655) (lf 878307492936286266) (lf 155655) (lf 155655)) (node (lf 33538393350181) (lf 129750358917200) (lf 33538393350181) (lf 33538393350181)) (node (lf 647179) (lf 15972810822) (lf 647179) (lf 647179)) (lf 16980517057)) (node (node (lf 96216999387271) (lf 837761899331797032) (lf 96216999387271) (lf 96216999387271)) (node (lf 11215908654132681343016) (lf 129749620391944) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 8523538463) (lf 3326257)) (node (node (lf 2214830093) (lf 1035945570093285462) (lf 2214830093) (lf 2214830093)) (node (lf 2023615) (lf 78070023749646) (lf 2023615) (lf 2023615)) (lf 13429734148749317144620) (lf 3391859)) (node (node (lf 2617548835) (lf 806234503990509600) (lf 2617548835) (lf 2617548835)) (node (lf 103915996946589) (lf 6936768495413189017636) (lf 103915996946589) (lf 103915996946589)) (lf 8121131109) (lf 954870333855924252))) (node (node (node (lf 872488965) (lf 1135014321366990912) (lf 872488965) (lf 872488965)) (node (lf 11611185293) (lf 76970511663112) (lf 11611185293) (lf 11611185293)) (lf 7449747535) (lf 3178761)) (node (node (lf 96767761850508) (lf 1080969473349779520) (lf 96767761850508) (lf 96767761850508)) (node (lf 106114751766673) (lf 6051252709085342334988) (lf 106114751766673) (lf 106114751766673)) (lf 13134604257418382426148) (lf 3350935)) (node (node (lf 34636696870927) (lf 4563820552) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953526441) (lf 738675005982015514) (lf 12953526441) (lf 12953526441)) (lf 62129856897071) (lf 3359103)) (node (node (lf 88253503491431971867082756) (lf 90167940087844) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228243487) (lf 11006427172) (lf 4228243487) (lf 4228243487)) (lf 1040503) (lf 1135014319085289502))) (node (node (node (lf 1543626759) (lf 1144037463741677664) (lf 1543626759) (lf 1543626759)) (node (lf 26941189316623) (lf 10334978056) (lf 26941189316623) (lf 26941189316623)) (lf 14698569875) (lf 3293455)) (node (node (lf 14429659287) (lf 8855301932278463594524) (lf 14429659287) (lf 14429659287)) (node (lf 1532083) (lf 96766418878476) (lf 1532083) (lf 1532083)) (lf 16040911015) (lf 3244363)) (node (node (lf 855771350710796430) (lf 1112477078286237708) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723839311931) (lf 1071941381092147226) (lf 68723839311931) (lf 68723839311931)) (lf 9372026984762365821102) (lf 117660831580246)) (node (node (lf 6912548903) (lf 12617932860) (lf 6912548903) (lf 6912548903)) (node (lf 35738222010417) (lf 96762392526896) (lf 35738222010417) (lf 35738222010417)) (lf 16980598971) (lf 1135014319756378152))) (node (node (node (lf 1155085) (lf 702645114417414168) (lf 1155085) (lf 1155085)) (node (lf 12819226767) (lf 11006148616) (lf 12819226767) (lf 12819226767)) (lf 1745049) (lf 3522851)) (node (node (lf 85232590957988797898440714) (lf 9371756729744811786280) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 466983) (lf 6936696425724523053070) (lf 466983) (lf 466983)) (lf 16040960235) (lf 3408231)) (node (node (lf 88521357631633) (lf 1071955127001006092) (lf 88521357631633) (lf 88521357631633)) (node (lf 95509714830349899516968988) (lf 846764695439769632) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 16175177905) (lf 878307490654584856)) (node (node (lf 10920724719606218145800) (lf 5369282611) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12953526433) (lf 129754989428796) (lf 12953526433) (lf 12953526433)) (lf 16980484285) (lf 1026927929101942830)))) (node (node (node (node (lf 1106053) (lf 1026927929907249210) (lf 1106053) (lf 1106053)) (node (lf 59927477755949) (lf 15838666860) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794253) (lf 1071986461069115472) (lf 1794253) (lf 1794253)) (lf 139654890127552)) (node (node (lf 927828394321764486) (lf 864785696119324716) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11216124835161333661736) (lf 129749620408328) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 6913040483) (lf 3522869)) (node (node (lf 88521223397517) (lf 135799081369608) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543157) (lf 1071934784022282254) (lf 4362543157) (lf 4362543157)) (lf 139104396091565) (lf 3408249)) (node (node (lf 1351843) (lf 12013797408) (lf 1351843) (lf 1351843)) (node (lf 7084401006900703232156) (lf 96768029491236) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8389566549) (lf 1035935127148740636))) (node (node (node (lf 106501) (lf 116561319755860) (lf 106501) (lf 106501)) (node (lf 15906218125) (lf 720654007852449800) (lf 15906218125) (lf 15906218125)) (lf 5302181903) (lf 3293449)) (node (node (lf 1946361875) (lf 138548129792120) (lf 1946361875) (lf 1946361875)) (node (lf 7084346957107568115856) (lf 720652910891106316) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 130307497681061) (lf 3547567)) (node (node (lf 4228112399) (lf 417800) (lf 4228112399) (lf 4228112399)) (node (lf 1531963) (lf 792718202181648410) (lf 1531963) (lf 1531963)) (lf 110621361578709332567834702) (lf 13087211531)) (node (node (lf 99517413531813) (lf 1062947929356861476) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 1062939679261327396) (lf 12953575599) (lf 12953575599)) (lf 2023655) (lf 878300894658461736))) (node (node (node (lf 4765048839) (lf 1135032463510175844) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060943) (lf 846764694902669320) (lf 61026184060943) (lf 61026184060943)) (lf 7852433477) (lf 3490073)) (node (node (lf 1677910025) (lf 6641602578033813061672) (lf 1677910025) (lf 1677910025)) (node (lf 4094107701) (lf 76970512121868) (lf 4094107701) (lf 4094107701)) (lf 1974503) (lf 3178833)) (node (node (lf 53328528793629) (lf 846775145632071692) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570860077) (lf 6936714450018637217824) (lf 68723570860077) (lf 68723570860077)) (lf 62129856946257) (lf 131951059927051)) (node (node (lf 11745435815) (lf 1071960077420576828) (lf 11745435815) (lf 11745435815)) (node (lf 11806208975238779568160) (lf 11811815472) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 2072701) (lf 878304193461829676))) (node (node (node (lf 9887652997285959254020) (lf 954846693550620696) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131404458745999) (lf 96761587040264) (lf 131404458745999) (lf 131404458745999)) (lf 1007707) (lf 3375401)) (node (node (lf 837756402579759250) (lf 9371783751342576058408) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 516119) (lf 87970459942926) (lf 516119) (lf 516119)) (lf 16040943843) (lf 3195245)) (node (node (lf 88521223381137) (lf 846775145766289422) (lf 88521223381137) (lf 88521223381137)) (node (lf 139101174472891) (lf 87966299488288) (lf 139101174472891) (lf 139101174472891)) (lf 1007699) (lf 1035935126880305176)) (node (node (lf 101716705222821) (lf 1466438) (lf 101716705222821) (lf 101716705222821)) (node (lf 565315) (lf 129749620408388) (lf 565315) (lf 565315)) (lf 8523735103) (lf 1135014320159031342)))) (node (node (node (node (lf 1204359) (lf 1135014320964337722) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 16577839214) (lf 59926403915789) (lf 59926403915789)) (lf 1925327) (lf 3162371)) (node (node (lf 88520417992845) (lf 1135001673762045996) (lf 88520417992845) (lf 88520417992845)) (node (lf 106114751783081) (lf 15838576648) (lf 106114751783081) (lf 106114751783081)) (lf 15504007331) (lf 3473719)) (node (node (lf 87971467575436) (lf 98417028366344) (lf 87971467575436) (lf 87971467575436)) (node (lf 4362543129) (lf 9530114062) (lf 4362543129) (lf 4362543129)) (lf 8855504637150434525356) (lf 3506553)) (node (node (lf 1351717) (lf 1071944680231256096) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 103365099356196) (lf 1564735) (lf 1564735)) (lf 16980549861) (lf 1144021518205829148))) (node (node (node (lf 565253) (lf 1080981571400237142) (lf 565253) (lf 565253)) (node (lf 130304812916909) (lf 78070023307272) (lf 130304812916909) (lf 130304812916909)) (lf 16040714383) (lf 3244301)) (node (node (lf 5704491033) (lf 7084306414808068325404) (lf 5704491033) (lf 5704491033)) (node (lf 8855301943827497287824) (lf 738667309266403340) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 134706081079461) (lf 3293509)) (node (node (lf 88521357582479) (lf 129754385448968) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685107355) (lf 84667764604954) (lf 12685107355) (lf 12685107355)) (lf 140203907735727) (lf 107212988088350)) (node (node (lf 6641602578041397330052) (lf 135801497747504) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325087) (lf 846773491667009584) (lf 12819325087) (lf 12819325087)) (lf 206716307161144) (lf 878307491728326696))) (node (node (node (lf 9740061028098481635332) (lf 1135033563021803622) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12819243183) (lf 10737680392) (lf 12819243183) (lf 12819243183)) (lf 5839151175) (lf 3277083)) (node (node (lf 10330428900450345598984) (lf 7084333443002902364200) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 134702859460773) (lf 1071933684510654476) (lf 134702859460773) (lf 134702859460773)) (lf 1876137) (lf 3342673)) (node (node (lf 35736342732825) (lf 135799081844748) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311925) (lf 8707601881097975398432) (lf 68723839311925) (lf 68723839311925)) (lf 1657386792662171696) (lf 139647641436171)) (node (node (lf 8486285992611741450374) (lf 557107) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691323553) (lf 130853695766576) (lf 106115691323553) (lf 106115691323553)) (lf 14020088513050675347516) (lf 1026927928967725100))) (node (node (node (lf 918820095555379332) (lf 810733704497758236) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 62125695688749) (lf 1071953475719790600) (lf 62125695688749) (lf 62125695688749)) (lf 6510305367) (lf 3522857)) (node (node (lf 981886983952621714) (lf 9298167911833444024360) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515687) (lf 90169483231246) (lf 1515687) (lf 1515687)) (lf 1941613) (lf 3162479)) (node (node (lf 123708011454621) (lf 1062947927880466446) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399599773) (lf 10737991712) (lf 103916399599773) (lf 103916399599773)) (lf 2007219) (lf 1144021517937393688)) (node (node (lf 828759099802173604) (lf 130853897093190) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1459212463387459588) (lf 130849266335812) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 1148555360443678910) (lf 954870335466537012)))) (node (node (node (node (lf 1597587) (lf 1026927930309902400) (lf 1597587) (lf 1597587)) (node (lf 12685025453) (lf 738667307118723080) (lf 12685025453) (lf 12685025453)) (lf 1053962173398220994) (lf 3326211)) (node (node (lf 87970662170764) (lf 864790094165835828) (lf 87970662170764) (lf 87970662170764)) (node (lf 132503030849681) (lf 639588117464072204) (lf 132503030849681) (lf 132503030849681)) (lf 55531981545509) (lf 3522875)) (node (node (lf 1302559) (lf 96765009592328) (lf 1302559) (lf 1302559)) (node (lf 8120639513) (lf 6051252716781923729434) (lf 8120639513) (lf 8120639513)) (lf 1957999) (lf 3375485)) (node (node (lf 29140078370853) (lf 135800692441124) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523358271) (lf 11006410788) (lf 8523358271) (lf 8523358271)) (lf 16443547829) (lf 963877533244899358))) (node (node (node (lf 1006706695) (lf 1035951072684589152) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 1071934784021839880) (lf 130303739076749) (lf 130303739076749)) (lf 1513271053890756686) (lf 3162383)) (node (node (lf 10182981046451145162756) (lf 7084360458003596869660) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 483379) (lf 8707601870102859120652) (lf 483379) (lf 483379)) (lf 61029808136231) (lf 3227975)) (node (node (lf 720663361889681550) (lf 806222408020246540) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1548349) (lf 1062934181703106586) (lf 1548349) (lf 1548349)) (lf 140203773255855) (lf 107214464483380)) (node (node (lf 8412526040113556504708) (lf 11812134960) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 96762392510512) (lf 17114325151) (lf 17114325151)) (lf 8389615675) (lf 1080971124227833896))) (node (node (node (lf 1188972293469052932) (lf 1144046259834699888) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 105015240155279) (lf 846766893925957640) (lf 105015240155279) (lf 105015240155279)) (lf 1761493) (lf 3326241)) (node (node (lf 1269787) (lf 8264952085320225423400) (lf 1269787) (lf 1269787)) (node (lf 1098979476296319140) (lf 1062926485121794060) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 7449976939) (lf 3391845)) (node (node (lf 10625612834976808796184) (lf 9396215820) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570810909) (lf 792721500716531744) (lf 68723570810909) (lf 68723570810909)) (lf 132507192107185) (lf 878296495538143256)) (node (node (lf 26940786647049) (lf 129754385449028) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953559217) (lf 12617039932) (lf 12953559217) (lf 12953559217)) (lf 16980599021) (lf 1135014320024813612))) (node (node (node (lf 1171471) (lf 1144001176435408926) (lf 1171471) (lf 1171471)) (node (lf 35737416605737) (lf 1071960072789655560) (lf 35737416605737) (lf 35737416605737)) (lf 6510207007) (lf 3178801)) (node (node (lf 33537319477275) (lf 6641611587432091074604) (lf 33537319477275) (lf 33537319477275)) (node (lf 1466535) (lf 8707655914397899292686) (lf 1466535) (lf 1466535)) (lf 68727060930661) (lf 3441009)) (node (node (lf 8265006124671624773784) (lf 12013748250) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557138589) (lf 1062937480238071840) (lf 106115557138589) (lf 106115557138589)) (lf 1728691) (lf 878297595318222876)) (node (node (lf 128655344124076) (lf 974928) (lf 128655344124076) (lf 128655344124076)) (node (lf 12027736546106338197510) (lf 655430) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 17114734817) (lf 1080971125033140276))))))
set_option maxRecDepth 524288 in
private def p24215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19a638e866883171c0c0c546db8e061b82365c7230e0d186639186188d931c8c39046c78e461b7a33cc7230cf1198639486608d4b1b6c352461b8e16186a35fc70b0d7d199e38d86668c2f1c6c30b46c58e361bda2b9c7090ae5102636484088d871b1c20446978d8a1022349c6cb0811199e361840885e31a5c17846658d260bc20c5c66503151986330818a8cc7199c0c546198cc6062a006c6190019187e30f800c8c37186c00646178c2e0032619c42f00c630ca64ec3a91939317e18e8c5e8bef16b42fb444987e6112216ec2c505b907562d781d4899316bc264449987ea126222ec5b108b9343e21b8d0e98c708a463149078b4a241a694c09b04b204cc049841718c1320e03081010152320c0374d27843a3182692c6b30c51348e10e81ba9a4315a430946fd8db61bf268fc21d03713476066846a9a37087412c818f03f6318420b84f5067a024a659c4371965346605b80588107012c03183f10c52190435e805900b6020404183fd01860e9c0e2867a9a2f00cc10b84a50c391c4e2e3820082fb018c314864100b20204066811f02f91a560308d168d1f137c299467b9962016418d868e84a70bc434a87130cf6094a632cc6503c91bc637885069a2b00cc68a4d17804e3452318c6a70c61345621e86d10c6a01a2689c4f104b607f2688c045196130ee178857318761a4a0e0c1f3061906e60e080130371343e029826d012134362cb85e89a1704ec1864cdd8856337234cc2f10d5e1a62329c71d0ca534261138cbc89e70c9c1f5419589e60652683cacd16d203f459a4d058c5218d638e86349a07271c4e4830c9a03034402c4cff8406309e1638c268beb099c186426f8bea09bc2a3433d858e0edc19e4cfb99f6042c07f8aa499fb09ac6124cfb956204145914cf98f561f4413c87ca8ca30b1c19e40bf8ca202fc38d864a99ef0f241464ce38856338a67ac22719e7063c1004cf189e207fa677c10d15b91a1e3538686995f090c13584f1195d1c1e383857299db02e40af4ce1803206ea377c26b09e2338202fc6ef0e3a1b4202ec05f00020172326c70b0c9933ae328871b0d6133a60c781bc8cb7057c328871b0cb5339e1358cc499cb059436b865f8d4e197a671c42517fd058e1e4816299c3080c00c809499bf0c841f54cdd884a10c46014cdb815202f266cc01f083d335e1978200832b065410147798ef205b43c24cc78076331a66ac3f50b01334e2788cce99a30b441b34ccf844e3182664c10f199201da350c71d0d413336476834111c9332e19483ea9993103c0784cc1802203d2644c41d04051bee01d818f19811a8e37d86a28c7b1a9c31e4407880e100c6444cc7844e01f232ec6fb0cb933162788546998709ac0494cc1844e06da65fc0a7012532f613584f118c132ee27882029973009c0354cb78822098c0c981fc996b026c659c261012132c6013805a8caf1bec32b4caf831e080a2f0c5e10bca1602656c2251957063c0dd4ca985960b240114ca783be069a652c26b01211a1636d8684990300cc6404ca3884201f2650c061005e041c0344c9f826e04e41864c13838e304a379c6db0de532762dd85a70a5217c264dc2c5064a0b7264cc0590c7f18fc38d86268d9b1b342044c978d661b4264ac033192701ac648c43b18eb18f435386d68c571c2c315472798ea1c9a647c71d0ddd0cce15f8332991b1ca43934c8b88e204a40714c898152038a643cc7f00d5321632086b38e3a1aca641c0e3185a18ca640c06907ee31fe31e86a70d7131f635f870b0c8531ee2d48c128d5b1ab435787248d1b1c4c346469b8e521a6a63cc4ab0b01050e2d28313028530de1de85448d1f07941788c370cdd188e311868e8db31c8c36c4c77858a0e04190859b05b931d6394870c98df0c742d28c6e98e731b40f346758e0619d2638c6ab0e231c4c388471781ae1886310871685c30b141704c6f83ce16d4636c6750e061c52345c2c506420b72182c31d0b4a0af42c5819f028716d4169868b0e1d04fe09f830502851c1631186ac8dd31c0c37446258c4a1c142b9468b8e461a2a348c6250d220bc2339c7130ce51b9639486e48e031c0c380464f8b3e0b7a310c6210c9d31ae16385ad0b92160216dc2c505b50b7e16282de98d316fc198c2bf0661319e0d081e498cb1b94394866e98c713b4630c18f03f9075e0c681d685b30b1416c48b7916e23741a588e898bf0c6418988dc98bb16642f44c5b87a631661788c370d51315e1f283d90619315611f8421007601e2378c6f10d6b1c2c35a4c53846201e2628c031041201ac627c28b0c6a1c743404c4d84b6151230ec06b0c6e187435a83f898970fbc25283f898930fbc252803907f1311e1178516988b00e41f783f9035a1ade35b866d8db619b2621c24f187919ae018866b00d701840354c41807230fe0ef804500b530f6031808298771c8c38346bb8e361aea61cc5510a0d30de3948690986b09142a682b29867012c0414c318c6630be38d863e985b1c6c3284c2b8ca61c74320466b835218dc385866a85d30ba417783ce985316bc0e8830c984f0ee42e4833c984b10dc04a4c2386f60472610c39d02aa0f4a60fc5ad0a7a07560ea84c8983b149c0e682529837123c2534c19854601cc1214c1783ea07b418649078b5216ac4834c15861e0d041e64c13891e13022d9c5a50b65) (q (ReplayFast.packedGroup 6 0x398620e840f00fa004c1004c85990a30ca6fbc28d19c61a146fb4e5f88fa10ea72ecc2f186527ce4bb8c3313e5396e008800f01953966319806a9caf137c21386669cab08442a885089ca7012c1ff440781f6101a728c0fd042201b2727c25907ba0ad2726c04b07f9392e1178e4989da0802723c027007e320c0408cb100b20e9c0608275038a19ea722c411081e0cdc07a8e43803a0802720c04507f938fe64b83f69c7b00cc034451d8b0e16ca28ac5150822147271dc3a90be138e60078019037d18761f7861c9c6f13c46934e358b860cca719c3ad0ca138c62dd85f08c4318842da4e2f8b36171c32882f5076a318c16d4e2d873e0f3a715c39d079d38a62c48e0c9c4f03ac19e4e25863216d4711cc71079d3886246846a880b1014369843c9c3f15543834e1d885210f47008c3c9c27139c28c4c4b813a01ea33cc6370c6a1ad46258e1307f1086e0f2821b0cf219c270dc031042e01aa70cc55f086e151268dc26b01491c0e3818d1a9c2f37e43834e15877e17da629c03b18a5382670481ba9c27011431486bd00b2016c1ff831b1b71383e0f28e0f094d04de2b181369c23107428b4e0f8d8e19c2706c5b518e20f32680c0291a01382e6fe843a81b7036c06c830c9a8335043134e09830a0032703c61b0c6d38161f481829c070fa415c4e018c921b5a6ffc6670d9d37f631886d69bf701146d5c0271b5537e635f86d29bef1b5421e4df5891211aa6f9cc7500d5355e0548d568cff30bc33f46b78d6e0fe26f8c4e70a8d37be64283f89bb7167c6ed4d9189e236426f6c00900b5102620480e69bc300b46f04deb8b8e1942349c20b0d2535d62108d748d27137c3498dce9bd31adc0d44de5813237926f3c1d905653796110825900f202442088de3803207f26f0cc41094a3492349c6f30d25377e34c87189bbb012c21780809bb706d416d4dd9849e02126ebc41b19e9310e21a8c429bab0c4c2da46238c460b4a6e9c6c90bad374611c8078895b02642564407805200fc68086290c4e194c61784069b9f129461c4dcd893619aa61cc4df1871372e6cd806e9b9301a43198c2d1b8302a46e045f584c617d26e3c6290c6a34ba6e2c6371a5d370e12c82028d131a241694dc1824636fe23880e29b57041c6d54dbd88560ffa6ddc4c909b5342e09e8d0a9b5736ac0344db9838e319436f41619b66058432e86449b6f18cc6178db3886636ca203c121080e02026dacdad0c8130c6025842f024203f40408c3100d1348e0c78d229b6704940404db1807e01626d7cd9b00d136b631a8ca09b5718dc3158d009b5307f410081cf076a09c26d2c4211b49369e210823f007601f26d2c22f00f9368e210809d047201ea6d0c20900d536666cc8c329b3f09540fe4d9d8b8e0cf2652c437194932d621b8cb49b3731fc1fc4d998c8218d403544eb89d613a42c04d978b3e0b826cac1b7037612dc16e4d9387fe091425d85449b2309ac1014d8f89360fe26c6c1d900b5362e11185169b13126431f8056991710cc6454d878412077c6bccd791a2136161ff8c7d1865345e65c8d051961343e276822303f911ce2398580826f026c68b82611a1e04e409b8c9f182e0f8c15b4d8384d6318a6c0c045004e18cc31b86bb0c561ad41ff8d1107f20fdc6bfc48f038e13042c98d7d8dce1b1c2534d7b841231046bccd05197135de32086430c6a1acc3158d539aa632e268cc6b30c5634641fb4d75845e01e26b9c48d0c2935c6319806e9adf12346b6c6150c2617142fb4d6b877217242fb4c79896231e26b4c3f91ab715346ad4573894e1b6c2b94d678816105c28b42f18dd20bc26b2c5650a2d358e047805106193586273855f0a2d357e32885c70ace146224cc4350931357605486e18c82194c37044098cae10226adc49b0a2d35362738d4c9ab309646314d5788e21b3432c80e29aab0c8c16e4d53806634446a8c1a107f1353e2b384b30a2d35362ae85169a970ed43284d498c6a01a26a3c6bb0c4d351601d823100e9350e2e5833c9a8330bc0404d3f813a088469e801300e934f61108d129a7715842a24d39848a30f269bc1fd03fe0614197861b0caa039a692cd2507f1126601f8c428323064424c4d358d961b9a699c01303f934c609686989a5f009c0344d2d982e0ada695c259056d34a601f8080898b084465c44ad84c2024a24cc4ad098a126268bc09b04c210dc0494ce7807e322e0948080990700fc61e4c81882e07f260ac635182700bc035472980d6000461e4723849e30ca390c1290dc2001c040471d89be093c299471b807e18cc6178c3c8e1311c438446ef865e10dc377418b831615ca33dc0270cf51c2e0308c808c3b00cc30e4709805e320a34ac4230d291c1e211843c8287162c0a14703843a34a237bc3ef1a2d09be21b826e8dc3019464546df8b52304a261c5a9098513062d484c087ef0fbc1fb43f987de0fe22dbc5a50b6d16d62d285b48be3169c2f840e980ca03a2070c06501c1039e03280e681cb019407243fb87e20fea200c3f108010ffe1f883fe81c70194071408580c60212169c2bd05a50206031808087fb0fc41fe46af87323052034c06100d101b6030806c80df018403746a7886e339a331c6af0cc51a7e357869e8cfb1abc33e46778d5e19da30fc6a70c3d196635386588c931a9c32446978e3a1a5a006c71d0019) (ReplayFast.packedGroup 6 0x13b415d809b1e9e0efc4d88995139a042c75c43bf84b207f40c9801903fe10dc73386a7184a309c1df813b182e315c1584f4f942609642b38e1989da38642f383df0a2a1ade26682b083571adc0d54f0d8d8a1b3a760cec107f13c160198c970e0d3bf625989a89d9313b412c851903fe0dbc15a4eb9806601a431d86a5057e0af410981ad06ca126c2e785149bd300e46f44e29863238a275ac2851e191ca621487289d4f10cc75c46578202195a38ec5510e39329e0158ca69d0f00dc7434e538b0e16d25c3c211170d1c0e04d87029c33098470c4d4f8466353a331c2c10cc5198616086608c330b0430c4143857a050a090c097024138d604e8ec89c5f10bc7294da1844a3a9a61bc3751c5d27b61d28e34895b10dc25646f18de20fe2277c37f1df90e061c08f0485d713b475a419189de0642171c4170a31086e10d89bb1b4227b210dc273186e0cfc27b803307de018c16182c1125e00fc30b86330c4e1ac465c89ed00660b8c1758d530436016a615cc2b01d13d260198f489b4300cc1f7806305860b04025842f0c2e3d4431982451b423d3a7abcc9708793d5630b862700b53d4e16e81b8992f325c1fc4f5180c60b0c160861b0c8630f261bc9c507de018c497803f021a30da0d6c033042606b40354f4f98c626a27a6c107021a26227a5c3af04e13d266d08209035b18ec33681ac9c870cdc72180ee9c0f096c66c4c3785860b040198e071c790f5e61b8540826b04d41eb8180835b0b0415e803103593d1e1f7870a9e8b159428c4f43848a31827a0c42907de018c16182c1007e00b421e861f0dad329e16082bd194d39ee0228e7a9e7f108c7524dcf8416373a19ac21f066a095c0fd4f3d866a07fa79dc0ab06193ce627c86669e6f00840fe4f3581e210540474f33848a320a798cd0500b905f601f817c9e5f0e9c0e280c10cf53c7e2128f1e9e5b00fc6d94cd587e633526e0c0fb1b813cae04c8cb280bf017c3834f2983be3b3a793c6a30c4d3c9602b800903513c8e213854f0879379e1228de69e4313b40fe4d438d621ae435a8c2f0c621b4c61e805b04f610f2076c0ed1a8537a66f483f89e3f122c21d4d399a7207f22a4c20900dd058609281608a87152420b85429e3b027462a453f821a29ea29dc53b0a7e107a71bc25b1c6d3c6e2df85d89e2704045704d078b1a3c4a67dccfb1a0d3c660e6852718f53c5e2c38f15863a16d2789c5050b7e0d3c2eb4f11863e3a0a787c69b18d13c3618a8e0d8b163832785c5850b693c260e281e49e0f1c141e74f0586423c0e2cd82da9e0316d477fc5d91daf1b243874e25886a3b5a6e3c5851c493716013803f1b8e016a699c61b1b891a8e2178d328c731a8c31c4efd8b421a2a77dc5e70a313be631580568d871ad43614cc98e92008a090c133021e332403b80170816023a001c12101fa021432086350ca601a400180e09def0a2c18a828c97b72f6c1068ad49deb081c67b4ef380623682778c06b1ddf081465e4e9783be0824147404180823a5a776c2d503e606da775c2071d5d3ba61228cd29dcf12641278ee49abb3574673c43319cd3b9633f828a9dc708ac03e4ee19a8e340276fc6d30c563b760228d009db70cac0fb4ecf808a3b3c3834e9f81a23a7a6d6cdad0da13b66278854a9daf3b5c61e4dff8162003267ac32f19e910e66ff8438990308846404d419a820162670c00f19c13b5e32386fd0a653b562168ea49da704e460b4ed1885200fc21e8ecf9bfa016a766c7071bfa3442765c24f189e01b2764c115046a01d2055c0ab026203c2763c32305b13b161158ec3822a01d225bc23d09da3a9a257c4b7095e1602760c49b03713afe212843e9d7b109421e4e11881e38421d1c2bf07461a6275dc1c7091e130a75cc1251d013ade213854f087d336619b81fe867711d419d8cd89d6b08a46794de5884e10f22b9c4df09ca15ca6c9c4b3084208fc6a64d33809630bc35d8d931879320604c82591a6601e4007801319020242699c259081610446998de49d67088421084ed00f2004c6afc1fd0402095c6af4eb18842090403d4eaf87920a3a02fc05f0a0d3ab601683f69d5700cc1fb4ea9891e138469a8c7a9d4f063c19b82009d4b01141ff4ea3842201aa750c4b30a293a7e0ef805c9d3b179c28a4e6f9cde051274dc02f00d231d43834e998e4218ca68ec4551a3922ee16882071175382e70580589d2f010c3484e9583e206e2749c1e518da16d2674cce904853a460cf8ba09d1f0a740fe4c91992201a2746c6c70e1d0d9e0d081a306cd336666c80f49d17109c726c553087921ee1cc8dde90ef10bc726486790ce21dc05c887a9d1310a421d4e87821a01a2742c21300dd3a0e2c485b49d0300fc6a0805a8caf02a4017865701cd39fe5cc8ac89cfb00b46928e7a8cfb19f43754e7b805a016273cc03300d539de2148c3c9b5f10946d74e758852326601f8c99187939ce4b6803f123539c6132826906191c866168c2f08661c826d7c6350da210f2310c55d1c25035e31080d6977700cc6d746578cae18e40374b878432085c5c34b9997322eec1098b90973308341048b98957f081c55f4e6f87760edc65d407180e20282736c429087939ae64b843c9cd300dc1fb4dd58b16375237fc7110dfd1c7e34d871e990f00cc64383f69ccf16bc2d685409ccb00ac731c03f00b5))) (q (ReplayFast.packedGroup 6 0x251636886b316ee00b41fc849b0aaa2512511c90f17011b5e24d86d6921f1d5c4878a23049a28b470f8ba6945b1d5c4878a23049a3b7c5d34a278ac2136a511cf1f0da618ac74f8bb0944337b40d34a1d83be07745d48a1b8bda3cfa4b2ce7b00ba077c5d4495791362ea24a6c411199d251e7208d1d1cf5251636b8ece928301147b3490f9e3e1d5c01686d10d660fe424d86d30c56034436b805c9137108c0228ea500b607742f6475794ae1d5c54b824d14cd1d5e54b8f1f006e1b4436a86850d66194c1fc849b113615543ab8a7a9137044c6e08a4690ff126c32f4757841e3abc36bc1d90cbf00ec1138caa8beb02c430b45ef87fa0fec02785ed891e35f4260413d827a243c4a38965129a255c76f8e1e888712944bd413d827a28845548ac505ab01147b28f1e827b2b8409e8ebf027a2b841268a1f05aa09345608e8b0da618ac76e8ab8880b3c5c192c6e90e290b561268a1f0aaa029c21b826b01222ae401e8f66849b1554202413d9d5204f455a8a1d1d161b5437e8ae10aaa109c26f80a7049a091429885330da21acc01683f9093a2abc0168ab51d161b4435983f91d5a164c369862b0d9e1aec213894512823b3c7208e7b097e078c22180c30bda17bc61d424d8aaa109c74586cf0da2323c3598ead005a0fe42c9849d09361b4c31586bb155e3b3c7528e411cf612fc0f18443018609346308c57082e0242126c4df128a250410282250a122aac2e886cb0e1e19942da824d113504f65708ea9027a0b5474586d30c56034473d8ad885ab0b54369862b1dba2b6a16ace1f1d162b6a09ecea915c2155405383ef121a28b421384df1d161b4436a86cf0d661a1409e824519ee288c0c78263044a0c9432f808f00a20b542fa465f95c228b426f83ef05aa197a192c4171b420c9216ac1f305aa3bb40dc80251b1d197e4868d0b1436058e0328972827b28b474586d70cbe1b3c35d86d50d0a1b4435986a109be109c2aa80a707de289c0c78f49007a0ff41ff8455027a32fc20b8c61040608946b58a2302c614b467b41638eae21fc2418696827b014c0288e8b0dae197c36886b30d42323c36784df084e0fbc08f813d121a07040078555006e0fe424d8ce1040a058c284413d827a0c9649d8a1a82c700dc1fc849b1cd2112c0c7890d061a07047b581bd14460c941e48ced1bea058a7a4c18f0122023420b811f18c2080c1028225065e3d22754cae1014e3db450e826b005a25144a084370a3e15541f78091155e003c00c8e1f08463b3c36886cf03b2077464786b30d763ab41fc8ea51c82164c24d849d0dbe110c0dd86e71d52081436585090b7a1a5c2b0874e9edb09ac053843715c215540488cbf003200f465e8cbb040a0894671843d0da618ac68086d70cbe1b4435986a1065e047c7a4cf4914453d363158f4c9ed7063c11282d5037d3da612685ed0a653d9e3838f658da618ac6804ed9886e16b42d7826b1db13d8e26f85511eb93d861c381bc9ebf137c7ae4d5780ca355a1d8c3b107060faa75cc4a51d713d7601c84a504161bc27adc2c5059206f27acc5530ea13d46213842318113d3e63685b69e9b1b4c78f4f49879233b2792c03912f53bf6062830c99db39a40848ced06c1058e1a8816299ef083c67b4ed3806e0fe2764cd6b04053afe2aa8aa7080b312401c84a504161ad420286f09d73137c3784e618d9e0e02721c3bd075e18426c6c23b17c9362e336862b1e49358e6168dc08d270fbc3494d4b831e352a0e0c1eb0381352e19b822503f5336613681d7898e075a660c6531b8102fe0688dc101f602a405f411384560cdc0898e451cc2330403e493b80ca24ea653cb7d1b822d0a12fc25f01260ec415a4c978202041c5914c7f837231dc15c4c57807a3634670425d8466159c25981f1035606e4162825c93eb04345b449cd80de31fc1fb49c58136097c09c808c9363109c2118a9084bb026c6b389b104ba097c0d683e387c607d415c49b18136024404982b300a23b4a4d4c033132b37cc21e498989da362a171c40b05c526162168e4092f7325c78f4973884a24ee238866692170b34484c0d11a02001c05e48c38ace3a8245ec4ed04b207fa23ac4ed04b23362239c2cb058e03d209dc47302760814114803300d618ec33689a9194e24ba239c9bb044604ea10dc47508e504ee10d813b1376126c7a48efc877f08046a581fc8703122c75f436589da390a10dc565027614542e78e9d057e0af401989c513760834035863b0d4a04341b2413b8276086c4b9433d802a00840db42bb8b3e0b6a0d6cc9f1ac506ae2d784da827713b412c81fd003207fc6ac82bb057a159c1df851f0356023404882b3056a0ec42058ec90a3235ac2e383811c66389c099813b117a305c19e8908835735644d484ed04b207f400c8d590ace0efc04d88c303fe06ac158890b093606b44c481071775242e28f82bd0a2e145420585c7070202547138d6b1e9a22f219ec10b138906ae0ec8033067a126c0d5433d84b235642b3809b118613b40fe801903fe0aec28b85150816171c04a83b7067a04ec4858c16918713b466c8e9d09360f7c15881d9118626144bd80fd1775230e01981aa917b230c4608529117906ae16082bd03550efe2b384ed04b207f400c82c3058200cc1f78061077e32cc159893b13ea07640228d110c2e189a1dfc5671ab2) (q (ReplayFast.packedGroup 6 0x41c68a41c18d121bdc0e08eef14ba2d346fd8b8a8383147c01981c100d511062118678838318d43688033084a070433c8f1f16b9070678f8a4c81b3010401989470082110406c890f1ea21bc40e089a9126e08245d4490f8066147c4878a97127218ec31986370cda1aec31586b512ca3aac1fc859312ae28741048cb1128b002405c81a69273153421b806b04ee0a0c1408b9904d613c41f0854509a2235a487c1c1121e2ea41048bcc83832a3c534870718ea3bca06cc441008203645608f51006610f4368863500d601a410681c1126e2f8408080f3167d24de21e889b8da21acc75580330c6a01a436986938c56329a0e0ca7d02022924079c13301e50366220804117a6153406c8eef0a3e065c019806b190e18cc31b86bb0c561ad41fc85931136301206cc93712722a3c77784230a3e065c019806107de01ac6438c950c6618dc22586bb0d6a0fe42c985ef08aa11dc710866701b2137413780db0382014c66c44418082019c05389450d263d4422086f18aa62ed46048d7b153511062208ef30de22ea2349c693155e0814652826b09e2378a557c51f006601ac64386330c6e1aec31586b512ca0fe42c989571af603445bc4693951e296453484230d25110631d86370c6a1a1431586d10e0e11045478b79175225940ae8e96928b315c0cb8041155e154c5c28c091536122c4a24aaf9ea200cc21e86d10da618d4359862b00d23aac6328aaf16f2329e05b8e7a98cb328452c4c5780823bbc28f8197006601ac64386330c6e18d435d862b0d6a1b441fc859318ae226c78f8b7898af3c7c52c4bd39dde2f3621289a896af153c2138aaf9b5a10f2505c62d00d51a260198b63020e1a224a3c5551b5e3a8a378c0610e0e345436886351de6041c5ab46a780c2040468a469384121022344c0690c5b18d43688f1e8813122c64a426780761a9a090ca0b0241044626f80e7886224ea020c0410c5a025c07381110812099c007803b011e10dc34942678222102434482670d272eb46068f63179d099e34480410c5a039c0888409012e1a9c5f28c0d179e28044fe84df0aa2083c1138a9300f200b420586f10126023c24d826700a2070432f4689808218b404b80e7086e330a073c0410812039c0998b4281cf18b4073803b00ca044420489470d122eb460684710d251a261f78688928f003c02089470c59039e020811f022218b404b840901ce2aba344cb8d17a610c4344469388621a4a557c06507de2f3c606847109be15442188f5d0d9a2eb432c80a901c603e40818d8d00e9039e08880410c5a10241358097086e024400c8471015234247628cbb175a2f941978c49020633ac07341118812302a079cda1066e044420e80f28c5b102456e45378a6e14f426d447f89be14c2204c0410c5a11fc2044a178a9e3ae2344c06508e2137c344454b884e108c5e6447f8a9611fc50b8c570076282c55784df17ad2abe21283ef155e2e3c3588c4898af285c23f854b005a025c09084251d8a0fbc5eb8b3109be24ec3588c4907f22e3c24d8227031e197c03c81bf0646104416e8575077d285e23f854b07de15541268a170076282c212843d0d9e2ecc26f893b1655285e23f824d0aaa152c01683ef084a10f436886cf0da61acc31583f90936048404b8a1709be24ec595897f1302315a50bc0971766285c50a8c57844e197c03c8cb718ae07cc2058c9f011d11fe5ea854b08fe00ec5608425087a1b4c3158bb118823012505c00f0022025c099810f1e6911fe2a58ac10242283c5058b4900ca11c423f8c049583154c608490f805a3b3c38381df121d1026020862d14e6102454646a784763b0a204c423152e15542a5840900761a9a204c555012e0fbc0908ac100ea01e407c84110d4e33d454c8a4709be019423880a908112b0611386a795323d7c533454b812e10dc13584f1194a024c007801902663b1465d8c270d4e133c2a54947812e3292485cf0d0d1d1b0e13585448c5b18b456346898d86312232ac6ad079d18b62128a2900822b8456c8555087a1b443598ead08961b4c31586cf0d76390473d8455019a3882271c62b0d76251a248c4551c4111fe212802d07de10f476786d10d9e077c35986970d76243c75683f9092239042c984570ae50f2e2718572872b0e540fc839282cb167c16e413d894a2af2020c13d00822b0205fc0ff01a20b4466d4041979e2df45498c0b00822f941e480bf0c4e18b435d865d01a204240b2815f08fe11f47208bfe817f34040228bfe80832b1419f890b1346269c020811316510106068802d017e370407d844f0caa196c315864d07960f14680890900821a22485c90b02262d0a485c90b198218a2485c23b01be00b465380d101f6195402e864d0d6a07644858ec08cb7048c32d8dc098c321fc1fc4c3b89be10b43334adb89be10b434b4ac5805a3124252820b03be1ae46f486311bd91bbe08f86ee958304f456e4ab98382136a3abc4bb09e209ac69d413d8eae04f2511ce6b18911d5e3ab8b610eae29cc78f86d30c56288a557c93b16612aa601686d10d660fe4369862b0d9e1aec0228ea51cf6016c06ac6df038e03546324a2d848a150a511c0d11cf62f224a2c4230876243e0228423005a1b4436786d30d661aec3158ead07f23a946bf805a8eaf243c511824d16aa1d5c4878a23128a387c7458d0916f5) (ReplayFast.packedGroup 6 0x13f449b89968e37086410284290dee1004019856914260acc1ef81d9169e3714740814b029e3a220a5c4290da21b3c3698635185e18ac6978d29029636c233dc04900ce100404f8273006619ec487806b0c6a11043688f1f15d519ee102867b040a29b42b483df056919ee0f88569056501260338401013e0914024867b14722a2c52a842f009636d461e467b848a09cc01986890dee1c6c4928cb90c6630bc619825b0cf51c6e4fc868988022bb46fd8b10809309140338401013e00cc38d86f70d1215a40248a4d121e01ac3198c2f186638dc5484689946e1a242a7825b147d1a262118401145e0184344471b848a019c200809f04e600cc38d8a8f121e01ac220825b16292a3e2b486f7048a1c6c200820504322a3c55783df160637ec5734a8f840a29b457a825b07be2bec54782b893f327e41028219155e0f7c5f24049806610042b486f7149a09141028219155e0f7c12d8048949b292c526890f04b629aa526c2450432297c12d83df14d6153c4538e6d149a1b440a68d489467081410c8aaf07be28ca4fcc6f7007e10046d58b52818b031406e471b806610a44fc871b00d510062008a9b0ad2123453f83e90c2618542e2809b1ada35ac70a89c50126006420b820295830b1c1648202955f07c42b482b8951f153c5474a9b84b2100254ac31d1d252a3e0ec8ecc94ff32d400c82611db204dc1638cba94fb026c38183dd04b20aba12ac375040107a60f48255055d29de01f8d4094e316b42a140e1823e0382536c21704322bca534c6290c82391a31cc639174929762448e88949b10a47368e010109292610f82ae8cf308741594639806619e21b1c63906c519e62178678924b32e46828db084a3094465c49218b5a184a485c4291329094621a803f0c6618dc617862b010230f412880588b83060c06281808987137c2a78508888b137c2a785068803242c20086f714cd0706086806e809310a4019806107de24944908a7f09be153c21e8e1d0da21b54024804b0d661a5c37e83f707f211140e0868f0942127426185c11a6927ae71f843c9217242c0f884010ad20fa44f582050562091471b8a931532153c70e804b151927ae2008e37152600cc4878a98921728ec200c56907d210044f586f71216284c5d6490b8dee00fc01983ef1972187464386330c6e18d435d862b0da20164066890b0896388422a88771749242e61784291d12242c50ec479010127ae20086f715ed100671b8400921701842148f391cd910060f8856907d2242c200820514260ac4122848d0c2617ac606803f0066137c21a89eb1c491006485803f032e15a413980331972187464386370936112c31580590802016a485c1f10ad20fa450e82050562091458b848d0c2617ac4858b1c948b12d42cd81b8943b09cc0198a1d121e01ac2208b14943b07c42b4803300d61874319849b0d76136c25d8a1c942700fc102803313f2091415881d91da2016c2808d2493f300fc01984291c3a27ae64185011bdd242e79184270a9e242a4f3c11f02fd10060ec80cd007e18cc35d8e2109b6115425d8401007e18d436886370c5618cc617867b08523c8c0408c83142627e4797467b807e18dc3158633185e279c4f58c03086a0204641825181820e9c128867a888300cc2204a1d96323b54588496587d2255e3098615127717141de85f6926f169c2d4852e923f153c2138e6a921f153c213899481cf04040738d708b7b077c7988ef28317076416681b881b310ac33c404181b201045e740f3891a184a020c0d917fe03cc0208211121e187424e84a100663a8c31b862b1a2207746438de10c660fbc48f8ea30c6e18ac02286330d7618ec379806109be30ec72a8ed5088a16f42d485f50582062a48fc041190e00cc02286bb00c20fbc2fa86190dce13046de491d9bf62e92487c0d91525198623886568beb17d402c446f885624ea079c0d900822a546008d7b175e243c607891d08de08345f280f3168a0114019806107de04040548bbb00d21c2c2c986330d76185c76a81cb092615ce33086dd094d11be019842d1af6281c501806107de32e464386330c6e113422786bb0d6a3b541fc848f0ae6129c33386dd08de189248eca95008a36ac5bf490f980235ec5d780330a3e3bc42158d8089cb139423786668d4f165c25c44fb8e4e17c223fcc4f1d450706213847e81b3010406c8bd50382153c3538bd70dee00cc03083ef084a243c28084fb07f21ac435a89570d76199c3698e4108ee10ea487c03300d6153c33c8bc88d4f153c53b8937084a29c448f891d0a97153c019806107de18740358c87192a128424e84f90c66199c35d844508de11dc36583fd07f61b9c02784c08383010406c81c117aa1a9c4878bcd04321bdc2a5843d0da21b4c31a86b30c5634bc7558ca717162edc07981011659243e37b851f179a255c349c6951e0a1c1c48786d30d263aaa4abceef17151a9e06c804103822f545388947042e086452e8a6d01e6291421186a6928f00cc49ccdf30e0d24de1028217197a2972271c03300d6321c31986370896138a487c6b10d721aec3188f3f1a2239ec18d81a11b711bc625d8f3e83830364020803303822f54378854f16ca1094245897b0a023252378c04101b2070401986f10a9610f436886d30c6a1acc31580691d56329c6508b5c8de301844d88a4d0d13)))) (q (q (ReplayFast.packedGroup 6 0x2bc03586370d6a0fe4643804307de09cc05940d9962e02f6057804304e602f44d881c9151902f60578a3b017a12242128c94817b138c5894007834e001c02a80bc8167164c03586370c56070c31940af833a03640218273016602bc5f2810d09262a4a057c0b3033a03642b3827300862a4c2498101168603e44ff8205027600cc2768e451c0e145c606849b086a02bc1fc40b3833a0364102804300ce09cc0cc80b3013e1c2c2b9888b94f6084c5334573807e124c6d589f48167067401980b30a7e01a43198635185e1aec3688e890c722a32059c3e90165124e01983ef142506660ce80d9040a019c2b9809f092608142b985670852010c01983ef04e6222c1fc83f7093606644c480f91c8a325a2b9c20507ba02cc249c5670ae613b407c81011416291a059c2050ace00cc1f78061007e124c07c889d07ee02dc0598db11cea18a4122800d030a3c82385c56703e212cc63f88c281b32c5c1028a1d0e1628ec5778b0501b2084c57b470b943a08141f78a3b160a04341098e870e162eec57b86330896126c0f888c31c6e06e435d8a45163a326c2138e2108aa39045894a1d8ace28742b9c5731775287610280f902022b942b384ed1417391477d457389360a92249c4291b8a34bc0ec8633056230bc799419d80862a5c0ce8a0b008600fc6d58b80833b0674505804304e62a5c0e4c03300d6321c31b86b507f2164c315863307de070e0308925007e398c18d85f50336070a0ceca0b00862a5c605804300660fbc1398a13008606741ee810d17cd067607c842900660fbc030803f113a0fe41fb8593016e02cc6d88c990c520034249819d039215ca509cbbb0e16066603486370c5618cc2c98061007e37146d885f50342284a057c03f00660fbc03086b90d6618c45348db11cc60664057861e9427034c0e1489d807e1ac435c86b5185e18c4369889c9417010c58d49f98e260efa4cbc567132d279e2b382a489c7108c27142a5846e3a7214dc2a5053607f24d8c03300d618d436886330d7630bc31c8e88934f30bc35d86388387070c2498e0e934707c470149978936262248ec49b1a49053e0a7815914ed24662ef858091171ac435c8c2f0c62222a48ac1d907d20ac2484c1d91cc522be736854d111522766d884291d120204066848913cd222e7318de719051c6e01f8e63085239b461e81d918691a4e2b38d668d130764158467b985e320a33cc4bb145918e643b847d1bb9152e4b68c3313410f961f282b089fb0b1416481b6894313c4626449d8ac6096c15942af9866091415744419866149c71742cf982e0aca0ebce371705062e12d8cba82a701ac31a86d10c6630bc214892501cb34a40a98e8881c3096c66240d98066041c0688ca1177618dc24d862b0c9a01740c589088087010c0708a928093041c037404383ae110402181f1006601ac31b864d0c56039430e40438066110403586370c561bdc070804303b234445d240438dee0384019844100d609cc02180d91749010e0eb86f701c209cc019844100d618dc31589a3134e01245f2864d0c66187424e84a107de137c08580610862199c272846d0d9619c40688dab1212017402182cf03c901260248259043e0aba220c1d70dee038422081f11239110602480e104322f941028259055d100e35d8632855f15a415741d781c210045be40e1809200cc0708403141603840eb8e3708021bdc52541d781c210040eb8048880708142018441197a086410b820500c2297c53184f10846381c52180fd1776140468a4441880600cc4d88ca10c6e18d435a86d107f2140421e4403842e10045258e3703af296c2a78427080200cc37b890f087a292c10c86d1149e18d412c8d4b00d2040452040e181c200cc035862d03ad039624d80e483af00cc070806b04e6243c22086f708022d4471b8b7a80a7014c0eb40e5820e24241668d1e81c3012413982050432039427e825916ae100c65e8d27031e2f8c20b81fb1a960cbc5a08ca1020e36ac0548633007a30b4070809489fb0864102825909fa10041398cbd16d62dec6a58441164a040469744fd880213f45bb40e58092096410c86f7009209cc2a58b5708062eac0728b9488071bdc211804515521104349843b1a5e14040ac8e7c81cb081437b84f11a26381c0ff8019164e0cbc61280fd023e2eec69785010c6618d461686d101ca100c21e454b8432081437b840104e62d445a784fd08822d6469784f11c0e040458f44fd808a00cc2a78f230d2a1b4468c86d2855f0f7c15842518c5a3282024c2af04a21004033809f00921bdc53281f109f9094615780670802027c024868913f20944019803f197218dc315805b03b213f62b4867884a300cc65c86f704e6268c4d382510c710abe02480670802027c27e867b08520abc64a848b085200cc48589151232152c52942af8dee10041398033040a1c6c0f882b3055e153473686d10d660fe424d84a10a0a06e463b889d1116071463788ae8e3708641028a4b14be1c6c53584f11c0e298c6188a428e37153c6d68e6c8cf7100427e8067013e00cc5178a0b0dee28cc51844fd806601841f7867b085200fc27e861d1972242c64a86330c7a13e46178a1d0d9913f633d84290dee01240338401013e00cc102871b03e20acc2a685631cda3d0436886d50d9e1b4c0a586b30dfa30bc31583f91c8e) (q (ReplayFast.packedGroup 6 0x28c024804113be048c0aa82110596305436842cb8246155475e4155824609cc051804900820b2c4a840ef85920b1c6c840498596048c16482c700920914077893f049e32ec4b340ef8146048c0aa896b12ee08441c086d10c6a01b472880f901de25a21c0c123014605544bb8555070225aa0aac049048a048c16482c7049e32ec50a404981460b2c0918273115208140aa8963132627cc320863500910d9e70e8001121505564c7848b09c6048c13988a9040a15541b38155087e108c4b844e39b5a0d9a0aac42909c61ca4042863b0c6a1a14368828d02aa10fa271c6410c8e30bc31a86850d9e01b4146815b087d0d9e09185550596250c49f842910de22ba051c88f0145051601684e28147271c4c781090246263c1e4827305fa0bcc1f582cb0146029c45140a3828a048c4c783c9059213b41638203048a221c175827305fa0bcc1f588b10b9e144428780a304d60d9c036863b0d0a0a34143855311110d9e165812304e6259c2a980a7114d028e165812304e60b14051889f114a0d9c0368949127e068c619867f050d0d9e31d86330d0a1a94617828706ce152a0a2c123131e0f2416484ed058e080c122888705d609cc17e82f307d622c416582c512aa2684085806d0c761a1414682870aa607644fb826b0146228c0a28511114922c61028886911f08b4443c2c9058e3922442c5650c2910763ff834110250b2e165822b08390b2e165841d824609cc45888a88597048c20e897d111e09cc17e82f307d60bfc0fb8205045e245c16581df130e26744d783c9008215544b68e73114e38742b0824f13650b2e16382c5110a221c1a082ca922f270c4e5824d1331223e13982fd05e60fac17f81f70afa15dc16289171236248c10383c9111e051445188a50a2212e24bec97d045e048c13980a5131701044ec498386aa236a4bec12304e60294458c40705e60bfc0918273083a07dc18080411316277c4ce89290416077c06e80d11161107601d8983195225f4113841c92fb048c13982fd05e625f41f58c551462262c4ef89c30792083c5204a3198aa048c1398041142f089c4544983858e375a4bec03b05920b1411d81bf1227135c0db441d824609cc16482c7083923462aa8ece91530bfc17e82c9058e07ec10084f104e1228e16382c5113e228c1a688a8911324f40ef89b28c5b24ac0ef89a0883b07ec04380a4880f0b241638e4a85970b1c16288d1116e01cc44441459112068c44f4123937a048c4c7814512e9053e118803b142d05162038ca1028a101c07e8e988297019c2148027013e052c316843b029e34ba0a2c40700ce0bf41648301058e0b2c4bf80ef023a051407b841d043e0802203c97d0852101c489804b007e24aa489cc2f05920b1c1658081187a047c1228c8901ed101e203895d130625f4617842905920b1c489803f187a091408c823503f525f6313897c930703bc4bf497d926200fc6804407880e24c2481c6cf1d6d062e16482c7031522be0428873985e3982437c125127d03be17e8301058e0b2c0a280ee90d713dc2be8577058a065c1688215094a12e4481486985920b1c1118e488c5b009c21486330c6e18d4617862b0da222ba091c123131d12b631a86b30c62354a091c9bd05fa0c0443581410c5a026425688690246260c152897c90d321cc179830101ba0344434462d92fe18b443982c9058e21ba316c95d01fa18b46974873927a0a94495487184c210dc273855f0a8921be1308cba90db00bc648486b937a28c44ae80991262122c21282f306020b1c16280d101ba21c4435886d08ca21bc43980bb1baa1c6438286af19ca10ea518c93109161094164802708761b4431a8069021628c44e34a438b223c6a520c227111d28fe1208ca2801701cc08e4005800a002c72b4a39878235b2517c2a5145e2d5c56c4a378b3e1602517c2a517fd287e26186f30daa1c1a487c027121d13a66ac8a96831b12cc27481bb031a36ea02fc4df00bd287610b890e80bf153c02f4a1783e213f2204c70f0b650a96640840915ba10245498a1d054a102402280431ab2285a50ec409150637ec5b78409881228a416a8ab1081310241528a1d04a2010c6ac8a58943b01146d580431ab22e02204cad3081237ec542440994a20a94204802716e6153c48782190d2a2d9c08082591a962c82204cd59054b0a942048b5314ca37ec55d44098812287c16a8aa688132d546fd8a66854b287420482a511170b5451444e3808a1b4436786d30d661aec31583f91e7e016c24d84758976076426d440995620a9651784751bf6010c2048a970ace041c5dd849b054a222a204c42d081111d65178a57008600e42718213170201141f8820500c22da40d38475030a2c8c64b8a3689c710b464a848909c528de0548d32946700ac21683f100c201ac4ca86330c6a18f435d86d11e7e261421d852108ee1b32518c259043e0cdc0fd4a2f945e2b4c6fd8b70945f2a0c5288251144928766408a1c945b10846e84a1d95262df46fd8adc942f2dfc6d58ade94270c740f24a0b8b360b8248fc21d14f901260178048917b105407b489d844622f2385c0311d0915ce3e681a30fad124e0d181428393247c62441c38072285a0d3c2591a1d06760808b3483330964524413b85763c0c28a40d9843e07f205ec2330e1502ce211843a815f02f454980d90066) (ReplayFast.packedGroup 6 0xbf417983011a050e866288049022a25720a9c0ef0ac2153416482c70742054c26e84df139e08941018201136609141158c5112cd0e8616382c511ee22dc45c83a1069a0d4445943a1858e0b1446d835f1169054e16382c50d52054c47488db0c02181c47788eb11da16ec2c58eff1ba9054e35480ef0a9a1c7c3e087b302a60e841d282890d02323c28488cb11e2180447d47b38a9a173c30385f90a121ed43d9897311e9054e354871f0f82054c63488f282a718040a98c6911f91f0634e869f0e221c946ea88f10c0e07ac47c471f858a2374300860711ce238c38f88e48d5301240a482c7058a1aa446d839911c60c641e786ab0e2216da354c049029203bc2a6830f13060e641e786ab0d521c4434d8dd5140a173c2fc85090f821f0c47d89738dda25cc4f64a0598d223e24c1c3c10092052417f82fd05e60c0416382c513060e4c6814983861e17e447788eb140a38b247bc2c7058a23dc1a2898291ef0b1c16288b3068222d2465cdd50e1e1b240f5471f8b7e161438f85d891730cfc17e82f3058e0b1430086070c160fac47e88ed11ca23dc1a588b902d212044654b4f858e0b1446e834d11d11a0e1af8682969b0b1c1628ccd16830b1c162834706ae236a59fc03b1eb52cd66178e76965b0934593ce731c3a25b249cc92912a2274c4e8802712712906016803f0852140421e8e1d12c63b4436781c5063630bc52080810cde2c961d380c10d212c8601f8e7c963f0fcc2294b19881a146425c4b1593960c746394b118a063b5c2b54b038b1216ca2a5c4e70a952a9664b8aa501f62ac257dc42914ed04f6570813d15a52bd60838b708ae31c5438786db0db212a42b8845095e73c4c5a449638852258a576c0411785227e44f8ae104162af2575c5650a292b9e3a8873d04f61ce256fc7110b692aee1a88f1a956f1e340114aa98a5238ea553c27514f92a6e5b8848b17e52a46210851281ff2f9c5c080ff16912a3e0868bb8892f125c2644a6d8efe07143bd419d94da06745368acc94fb071454a4a6d821a040c55249c99426161463685b2821725844e4810b132129ae2e38e3294d329a45e2854f177d29a62aa855117ed29962a28d6a924b00a44924a6397b6083c1088aca8e3f1c7c0a94a5f8096296e6db8ca08cd710cc33545218a423a9252cc02d1b3632e24c7c04b085e263a52ac4290d621ad461786bb0da6294e6ee8e5f10ed293e12d8cf08bb706bc2ed4a4d867e175a525c1cf04e1292616082c30c3d28862c58dd51233374c387468380561a0434186690c562882275c4ed03fd12ae25584eb0bc612c428a44ab8a2e146425884ab1231291601580568af315d42bc84b88ab315642da4a438a3e0752181c30305ea07da481ce571205248e02589f690db011449146ff885200dc034886d134e18ca00ec01d01ed156637f8558866716fc2eb871f066529060e2827518cd176e1918f028ad7176c2b585dc87a316a418a81c718b50b961ea82e507a128c60bd83ea940b31c46ea48d587360e6446a49f79e3e38046d949f387e201147aa487390e636ca4f7c5531d9d08760158c3e83d70d34521405383d6014a0f4c21d03d111be1f8846e876305a41d84365845a0d9238ec4350e39028e08a80a282a70e940a9457f884215fa44bc4f1112d230e11988c293970c74785498d809226324e3c0ef1409020e21780829373019469b466b824a034453b400983be009c779866b0c6e002477c49af8be615024d0c3e91ae5264e32086bd0c7117d602d819b0be9263e2a38541048a12ec6c2498787e230ea4bec02b03be016a4bbc22f0a3525c604c804092d7077c732496983b21acc6304963887a37f46d849558b9e242e1f485691ae50b3e10885551215097e659805104c2158c12f82ce9297010c0204943805a18ac35a8d511cc524ae4fc851a91a3077c46849238846382a48ec18513f1246e26f8e54922f368c0878eb291c310d46ec4897843e381a112c22519e52246449889709fe2242457cc7d10ed22967b081ba91472e1c5cc489f841208445d8486f90de2fe2447c3b5040122261cf8e2890df085c1088b888e532fe4561820b156d1bc67728c3c8d4b00a42fa467f8a9e3872323c041014118b604d82a48c43190435e86d1088239b22bfc2410bce188221fc553084e10fa2bec02700dd152e171854682a7170c198414b804e052c10281528703385c79f42cb848a055616482c7043a07ea077c0ef141a0554203895082ab28344588a0d01de05544ce8c130c6e18ac49489d11a22077c43489b481df283443482c7141a03bc1758931005a0bcc17f81f70a9a15f42a584c90afe136c24d83f90d7218f41c082ca8aff15f417f84c9005a15342a989b313ee310448e84da8a9724c42bb857f08a6012424682f305fe07dc2bf830108ba11ac06689ef008a39ec73e862709361aec3788a2689c71b546f24381916201aa077c037141a0b1c07782eb080e221c1c08205132a24e421389f6871f045475841239d16380424c40ef806e2834091838f080e03bc4a582c7127e0bac76881df12910e3e203890c870324344a589551e522522091c2c705d600cc458855b132a108c17982ff03ee0b1449589b91342048c4708c87017216f2051c2c7058a08d405142cb880e252a0aac2c705d5048e31689b881470f741c740078012001a024c12304e6))) (q (q (ReplayFast.packedGroup 6 0x12cc0de45118a2212c420d83f500420fcc4f6cc6b0401278e07789d293b3006c209809102da02524e8c5ad0b8a33524e7c86106b220924e1c7bf03461ffa264c5531329110661786bb088107460e884c8937b1d342928758927f166c0de437b86f608022edc28304fe135c3df434b900e1e1449f834b0bb61fd24d9c59f0e7d26be3fa834d100d26ae4d58343068e1f7a4d5c7d1069e209a1a4c9990fa20d243fa499986860d043e6498d881a005403c838300ed101620286de9317134c28d49838e2633524bcc2810fa125d639f83410e8125ce3a1875506ae1cfa125c1dd03c600b443e83f9009610a42aa8e1f1e820e0470e86cf0b521b7c1258c2f0dd634c469448b7845e22da337cb250cde07924b7c42f00660fdc64389eb0d6209dc72e496d8b26077435d86d10d51259e0ef89f292bb209c4018341102d24fe3c2880706a2209a49ec48d02f211aa23fc93f021224f20a9c5510422054c127800108fd0a26195828892a31c3c36487150db6153427f86150bba1754190833f0ada129c0cb82d8929f31c447e494b875e0a744a4c179199524fe4fa8ab08e2f171c2f442ef8b0a371c2da82ef0e2d24f649e8107159924f64fa8aaa90d30dfc3454297852e21a2356c285079915ae281828307aa1ab42b549399e1e1c32498c5111a190ede18c85b681d703ac1db821892530e242ed491182e2332a150c32705420faa486c1a5028523f61cd83cc91f70c841be83ea91f30c641e98c711ca523de13a8f0891eb08ac05043678b7e0d9a479c31f1ca523c63ad878101721e1a477c0bb016e1d8a476c77b0f02068c3c648eb8b52073459248e98e2237521d1c0c10745239e018821300d52396273855b0a81238e31f8e628513073c14442cf845a1462064c0c908b904060808a47059e04045a142cf859e019c0ce810702022c8c59c88dd167a237e44d870691bb153446dc3e10bce35ca167c10100ce00bc5798b391296010c57282cf166123662aa80ee8013082400448d784ee39d246ac55f1c25234e2f38aea8f67089c0c787b30cbd23361d683af1975232e1b982009193106c1fa83f3082612d426589af0b0122e62ef85e319a913ce18184f2916f21f46b48ed081db08bc276843704d63c840ff801900420254076841e8f8308bc21084ed0a3600ec6d382eb031e197c1bd87c0916b025c1c748b3838a09ec50948a9839a14b463d41fb8db21b240fd84508e371ad436986b90c621ac4617871a8ddb088424e463d842230e437686f5185e18f462180011d45220e1058bb88bb3082c0ef85d890fb00fc214802d1a8521ae4fc8518883f13b4210841e90d30c9c0e781f689eb04a4673847118550ce610888691701089627a8339044921a6104886909662d52434c20515d608342f38b688f8721f414188788f8306fc19187b58b360b723d9cd55037d1c7e27682eb18c610846d384b3076a086428d468d80661a32378c02d1a4a398a366c2450d8b08bc79046a99d16286a346c6a31cb117662a88ee684bf10dc12f457b83e2197a271c0451e4e016a1ddce3717090d9e18f82cb8b0a3c020a6c319029a38aa164c31902b6388c741428987763bf209fc175001502260758089027d08661bd8dea83f715bc2ec41c393b2028e05189bd10d228320c5c4df086a1b32051c9fd137a012420081c306ce01244de814f0146062c11089b310d6273a0e1c9bd03f60a2464081fb137a0124200803d059225240e182051c9e0862164c9bd02aa07ee2a789bd009210040fd893f121a00fc0e48e1d059625220fdc54f137a0b24163814f044207ec12281c9164d0e96232861487430fa469543678316259a0aac25902a90b4e01f8b34807b15a41d082d3007a08141b389b4874300f41028887074215a401e8205138e082c454804113390e8601e8205110e00f41d0821114190e8601e820505920b141d084d5037e00ec4ae43a18ad200f410282c9058a06dc01d895106cf010445442d3916200f210cc2d3042e08644cc42d3929208544a7416982d2130a144c099013628bc4c641698de6138a01ec5690079054e12784350de100f626c803c810b00a476840719b9e001621386ed0d8a001202fc427000b30bc127871d188602142428004807b15844fe89bd007a153402f8071127a244412780ef06ce243450b8b2d125101c60ef8071136625e421489e31352285c4b3407183be03bc4878f230da21b3c6478c2f088a126424d893f167e25b202fc56113fa26f401e854d00be24c40ef89aa80bf03bc27b804113c601c459f849b00be2742038c0ef09ee010449c403d937a15842a6857b0aee0b144fe804901de13dc0a982d3067e00f42f48b4d00e22d3c300860b02d20b4447388df09022322038cb4d117223ca01eca1501f203bc27b82ff05fa109c26f83a50d1a0a244a883a100821bc41388883007a23343d6807119510a2619f84f70af615dc2f48b4d05121a0464785071356126c59f468d89ee0b241638245049e07ec1d0822713550e96077806d0c761bcc342850916820a3a1d0c93f00822542169c2d3142a093c4ba80ef09ee262a169c0f901de13dc17f82fd05a6273c4e1804104e225bc4668ecb110601cc4a742d3874203bc27b804902920bfc17e83e105a6262c13842d3858e0b1446b88cd11aa234c187838d079e236435585910d1a0b4a1d0c3a105fe) (ReplayFast.packedGroup 6 0x1cfc0cf82bd0e660a4c5dc8021002a006c00f84690c2a33241ed83e101890af600187390eaa272c3868c8d05da2c5438c87050e2a1c0439d831d0526132c15e8bb90ae603441ea8742857b1d3439f82bd0eaa0fd41f9833f142e0d343a088eb09ee12c42ab8c6b137923ae2bc8e2703f21cdc475873c949b000c39c87550ea61cfc6ea870d191a0bb44e44a37838e284a19dc41b083210341fa83f30826007c07a833b06d60b9c2c04a198066372a50bc7550e7e0d7c39a495d90ba1ffc1ab88228d5b1ab44ae48f38006008400a81bd08361034289829311e60cdc5c849af8f8e13fc3df48f3800615ae39c873f03461d2a19bcbe10ea906c639c8751050a1d0a001c4d90eaa000c19b81b10ad51a7e34f84ff109a050c3fd469f8ffe050c42d456b80061d5426c8332836306c45f04337866e0a5c5e94337866e1d5400184f716f20a2219bcbd309b21d5400181f906671d44281873a859f008400a801b003e2adc27f879083670fd4575400389b2106c20680030a26146416781b30646376a0d9cbd3081a136420d80030a3207e43aa859103660a22167c4d908361034167800286570fd41f982c5146d023e1cc833280070cac19f84d90eaa06cc5e982450526106c2068021002a023c03c87510e861cec1418201066e2f2c5e18ac917a22ccc197804108462bfc3a98003063215aa047c32b067e06cc047875517a607e43a187410b7e0cc434f872516f2175a195c32b17ce06cc047875517a60a4c206801506461ab40fc8079018e228e3e883570f991ab635689ae86572f4c0e78293011e07da144cba50e8506ce5e9808f052d031e5f388a3157e39fa047c755032e023c0d881b30ea61cec39f835d0285023e3aa8bd309b20fd404780c70512307c30742e78b5a183a144c1970e661d0c3a5874d062e163460d86c70e1e394c3a940c788361364206851317a6073c14980c71e9601045e18bfd1eb22fd2063cbd3075e0c9c04781970eaa136414983f50e661d2c2c682e7183e18343a987590b7623cc246870f07d61b24526408f883613642068513138e065c3aa8bd3039e0a4c1fa801b08260cac50b8289011e3d2c7338e710e961cdc063874705ce307c243875885cf163428f874d18361d4c2f686c705ce1c3c2db4289938e106c20982890b5e16b47338a19137a1d4250bc41b09b2103428989c717a6006c209860f0b5a0a2404784d90eaa183c2d6841b081a144c4e383f507e60a4c5e983bd149617cc2c08583183e065c50b874303f22e925f0c74b09fe1d425edc5c309f713ec6ea4bd389b21d5439e87510ea62f6c20d841317a52f6e2c281d10e9a16cc38686e51e32135c3a541d187ea07425e9c4d10a892f361fa83f30b62160422f85a2976f0c7c2da45918b2216144004bab876a0baa5d4c52d1c750cc62df8399068e0cc25d2c7530e820c642da8399068e24e25ccc8611ca6213a5cacbbf094a2f425c5c31907a61aac38885b50b0a161c4274b87839e0c0c1384b85977a12945e54aab87e6032250bc7550e9a1d4c3a587430e76161418c8505091e16d474684a693670a6c3ef8aab0fb50a6e50b85030a02213a149c2930eaa1d4c2c285b30e1e1b2438a87010e1a1b9414d875104e6135c268874b0e9a13fc78c85570e7a147c4de82910e76341c6b587408537106c010829a85db0fd417681c5038e2dec39e874d0eb2075428f8e3085271d5439c827307ea15a43a8875313961c3438a8c8d0e0226cc5c2860f0eb2327439e82930e76140c2ab851f03aa26f25c2c7390ad21d443a989cb0e321c141fa83f30c061d0c15b8b5d183e1d0426d8c6b08d211942cf87330e8a02e439f49b38eaa1ce42b487510ea6272c2c282730c1a2dec54a89b309961d2c0d189510e7d26ce3aa85690c2a18343a9858504e61ce45bd8a9513661cf4209819707b21d444e587150e02106c3a684db0a8a149c2ab84f70af217da4d9c1970ad21ce420d840d07ea0a4c60f873b0a32136c0cf89b309712dee1fa81c5038e1cf460f874c818b118c3a3847d018a1cda5bcc3f50b0616342c284b9109920f623e883c96d7149c42c4b678a4a1fa2356c357068e1fca339c3150ce61aac5ae86ad102a079c63689ca96bb0c545ae46ad862a0bb40e386ad16cb0d1c40846738e2219cc4e581e7038e21525aec399068e1ab25acc399068e0f32579c19715e5052e0a4814a943b018450e408982ce022238fc2270e3d125e01983f883a7074c24b405384da014a4dac0a313692d5e0098d748107009c04140078002001a073c02f01cd052e03f814a943b108c68a465b80622872272c43109c902fe01580be81f703ec32d4adb87e22b6a5a7c04101492d3620d802116830a9c0fe45738e7e1cec1c180b50e6906962b987bb0f5e06943d54b3f839a1cf20bbcb3f02ee05ec39a4b3f8042005400d801f0f1605cc66448ef87e61684229476991de1fdc05a8768966b03e420680151dc62852596c27914f92c9e28281a30fa20e1c3fa4b25871a00841bd4af387ea067c0d08803109e2bae2cf84b8959b1dc441680b90ffd24fe01080150b2e24fa555c4ff0fad28be206801500ee0a9c03e4a0588363cda437c40d002a2812394c86f0e51286e0ce8734942f212c282885c942b04045694a0d86d20802502c07d02e601e24fac59908a515ce2b9819f03421fea4f9c021002a)) (q (ReplayFast.packedGroup 6 0x24642da439d8b0a0c644a785b48597167458f42918aca15e2141c319059509f62cb89d083cf375438c870506821abc5f38be5049a050a03bc077000506c614e8b4080ef0a745a6800380ee079c001841b07ea0fcc20986050bf611cc0d884bb0a821d4c18c827d058a166c14187510eb226f41cf8291079a0cfc1ce88b90b0216e42e385f10e821cac1a187110e76394c2ab439d85f6270478181f1155e06d426d42918d561c4423983b70ea50a0e13e8473000601dc30281e70a5109f603b80030bf61d643a981b1097611cc03b80030bf618141cf8291050609f42e187510e7e26f427d42918ea60a4439f839d11d21caa1cec473073e1d4c18c81b1097601dc00185fb0c0a1d444de87410be23754706856d0e1a0d4c372873b098207e459f429188e60e7c3a9873f06320d0470641b183621d4a0e8c2c50b3616020d8c1b1000601dc302875083631d342d7839d036211cc03b80030bf60fd41f987590e7e1ce41cf8dd51d6a1c541a989750cea1cec16385c703f2160439e85970ad622ca0d8c39d036216bc2398077000617ec302841b07ea0fcc20981d1099a151c0e185e105221cfc3a5873b06a62432148c47303f20a444ba8bb8836311cc03b80030bf618140f381b10506074413e87590e7e147c1cc8bda8a5306c44948282873b01dc00185fb08e616bc2cd83f507e60b142c085c70bca16e41ce870d191a1d6455485f114861cf21cec3b708e5031e1a987ce80ef031c2b98021003e005400d8cc903ce000c49080770e7e0b1419bc59b13a2184a03bc1e70e861d4419b8003002a103403c8077071a09f41a0839d17c9031e29480c68aaf0ccc3a545298042007c00a801b1992079c1398003066e1cfc162859b13a2348219bc1e70e861d4c18c80031baa1c643828c210d5e1cdc3a080eb0e6a056c1aa82e4818f079c063874285931c5c10040c783ce15cc49082c90006031c1c6833717722f943a8839d8aaa2f9c07788b8866f0b2406385730a52052419b827d00060e343a085c701d624c439b874b073a23e43a9427d8e821d440fc827d0e7914360fc8812866f079c2b9892100060d04286833711720b1439f433780060b24063838d0bd2171419b40c783ce15cc490800307ea0fcc14189b50bc222e4063859b0e2e155a063c5730a520524164828307e6079c490800307ea26d42f08bb9133222e401080150c2627442cb81bf0e02031c3eb8725073a23e2063c353018e1ffc399c5010ff51c963e780eb0f311c0640083530fb917961cf8399103115ce00185f9066d0a0e39d82830ea1155e5dc873b06861d02294c2c90006047420d8b2486f70e341bd450d8006166c39f4337866e1d221bfc3f507e617841bf858088e7079c3a142c98a1a000c20c87350bce0b2401e89b508e61d444e3855502022b72164c021003e005400d8cc90a52079c3a18735067e000c4e887590ea60e7c1648b1f0e8914a62f280028a1b000c20c8a1b08e61cd4294873f0a1a166405d87448a1b008400f80150036332428680028a53008400f801500363324001859b0a1b274419b43db833a1e1a1d8c2fb060e0faa1bfc419003e171c07a8cfa85db16644e842bd8b322c7a144c1d9004200540db83f5034a165c25c850d0ffe067c3ed41a39002068c42641e78006008400a801b003e17f430482bc818b03145b5885e818b14a429688528007000c39c81e7018a1d541bf873d05da1d0c13f873b03f21d4c2c2828885db031401080150036007c176437f8042005400d801f04f21d0c176c6010c160af63ac82bd19910a4e0fc83310f6107ae240847b0f4e2aac41d41e78eaa000c39c80c50042005400d801f0aca1d4c18e85b70e1a1c5438c86e5191a19d438282ed03ce27240f58cc90526180419bc759057b120439b847b15561d1a149c021003e005400d8cc9032e000c39c8753063a1d5414987430c22308439b8b590e820cdc4b98359057a1cea19bcbb905ca23f40ad873d0e6a07e41b9873b033e1cfa15ec40d002a17241b88e2700ee090a0f5c1970eaa03142a682930c1617fc3a18759073e0f344b98359068e06cc39d87410e962e545c281f90e7a22a41c040c580060fd41f980c503d60af439c87550ea21d0c18a860f0ea616dc38a87190e021c145ae874118d635ac2cf851f066e155a199c1b503650b3e1678794857b103420d80c5057a0df428c8369003e10641bf80f5131a07ac14983e10eaa0ccc39a8b63159203f459942bd818a0ec419081eb05b20b7415e81970b061cf453e8752876303141908293075e0ec41f543d5883610342898ddb0a310ec60f580c500060fd439c8755091a18343a98b7b183e272426d819705750e8e27f82cf06a2203a15ec0030e7107ae00187390eaa031400181b106420a4c20d840d0ea22b9c14083af0e760df46ed851317c21d2c0fc8be70b1a1d041a885bf0e6a0ec448887370e660c6c54b85d5141e07741d18724818b03143aa8591000606c439c87510ea61cfc78a82810e1e1cec36482bd06d607ac3a042bd80061ce43a980c50eaa1cfc15e875105021cec57381f90e8216fc51083ad8aaa2f9215ec0c500061ce43a882810e762b9c39f8755069a07e43a040c580060a4c4798a4d032e1ce43aa87510ea61cfc0cf82bd0e66031419f8a1712e60d3448883ad0e8103164798a4d032e1d443a980030e72) (ReplayFast.packedGroup 6 0xdec3ca87930f222c0c38789510d921e342cf8c6b0d160cfc380437b816e1dcc3b88b030eea1c3c36483f507e6163c4a8876d1576167c635876486eb0d4c180821886a701dc06382d9000605cc20d840d068a0ca628c82fe8603000c03b817b07662524194817905b216b420683f301ba0bfc18080a7048212aa17ec0c705b210340bd841b07ea00841f982fd0a2612c46358202868b0e0c00543078ee213fc3b642fd883205ec001841b0042007c17e817302da0f840788cfe85fb01dc17f42f380423a3a16cc60102f50676001841b081a0ab4153851882f70674001817b05b201dc5a742df936615ac26582df05e61fac28187ca85e70bf428187e10fa61d7c2dd82f315510bf642f882d0ee2214c2dd8ba905e71c9c78842df8f8e20c43f787df15e6162455342d9833a000c063841b081a182c28c82a702f608bc053419d818e000c0ce81790af218320cec0c70c1a13640ce83e107ce159426982bb05be197c16c42df800606740b98218833b000c063860d055a15ca0bbc40d002a170a085c821068a2042063c19d018e05dc309810b083600841bd810b0006106c010856505760b7c039810f13f105de0858385000605cc179827307620c1c17e817711710c1e001810b02e60bcc1398b4e85e7042c1c2800302e6028c03b83b111722d3a0b5c7ff0e661f32085c19d018e000c20d802105e6184c0d8810b02d60bfe5a7800285e7042c0b582df800615a45a742db8f161dac0ab881c821715940b5819d018e184c2f382fd02ee22e42d883b1145e042c3cb878b08f61e220bbc2f3014609cc1f5416b82d6118c22f819d018e2aac0bf83c102ee31dc3b4424b84963b3a164c0cd1cf505ae00180c7033a1abc0b583f313ea388215dc0030ad2191a0cec48d05760bfc0ce83890b360b842068cc70832007c15d82ff033a0e242cd846505ba0bec0e885c701ea24a430282e1058a065c304800306fe029c1ed87930ef60c1c14a858914da2a5215dc2ff033a000c0ba807305760bec1a981d08577000c17f819d00e60e240ba89290b36005416d8ddb1a46029a0cec0c705fe0aec1648605003e00542328c77081a01f42cd841905be0b7417d832303a2171c07a83db033a1e5c3be83070f261e0c1a1888885bf0bfc00f82bb002a0b7c206807d058a10641fa83f306ea178407a838b093612345528bbb12c10e2e0018021002a06ec24681f1014d0b7e2cd82c507ea0fcc17082df05f61782164c2ff057611a42328c770ece1e1405b881a8577181417f859b0716106c01082c9058a106c20688b90a2e0bec25982ba875b209413f87c485ff000c17f83ad027f0e3409f43ad8c12181417f800302ea106c2068021075a135c28b8529169d17166058a970876051460243ad87ea0cf41d6849b0b2e12e42ef888719aa26b401c899112f628021d6c003083610341fa84db0a2e2d3c1a4c2b104b6075217fc46908ca08663b488f0829b1e043c887930ef623b43bf8dd518da22ca063c5f9029a0bfc2d685c503a2000c2068021002a17a426b81bf0d4e0d2413980410c8e0294181807d021e05bc437821918ba2b3406383ad17cd0d263538015029a16b42e281d1004217a426b81bf00060bfc206834900822ee432380a5060601f4087886f0432031a1a4c0030836008429440c78692201c06387f28d4f053417f85ad07ea0fcc353827301461782353c003081a00540208647014a045403e45e9829a16b42e281d105fe0cf428885f908360fd4010855709b514461fa86a6829b17e40a6450f8fea1ebc13c87e28903000c00a838d00e633a20a6c2ff0b5a1714001841b0042006c209814d00e6191c13982a3052a028c66a827d127e136c25d820301d6025405784810d621aec56c8e2f1541120601b813d07f1053628785fd0bf60bfc2d685c503a214442c185990b2e000c0a68355169e026413982a3052a11fc476877b0efe29f43c943558006120405241e783ce1e041a287f283cf0d541a08782829b007c00184190192118c0b580f1184e17a40a687351001053658187190e0a1cfc0f387810fea1e6c1a2814c83cf079c39b473f8f3a203423e880a8bd31fdc417880903ce206a064c3f308d603240bf451185fe17142f4450f85fe16b41fa83f30bc2028c139804104e623d400144818442027a17fc40d05fe09cc2b380a304fa262217fc5ad0836103424084d709b2145c45c820503b213dc17982ff01de27a449681f7047e35e44ac44818b5a17140e889f309ee12042d685c503a20fd428881a50a1e136c60f88b908362b02239c7d308e61f3239ec9c31095120645c80ef134905de001877902ee12043cb41478612051a39dc41b004227b239cc85d104e0a143e343538006106c01085c7014e0a5410142cd86a6209c16687f486a71ce440183530fbd1ce61ac88a28b870dac2e1473781761e1239ac0bb0f251cae1428978860f1dec3c282850f210bf618382fd11711c96307860d064e28c2388c27b050a1f922b5c56b10c11c063c18f1b0f2915e62b485788927218c428880509261f22357c487108e20f43d44487890e1e8423d879e890f120424388348d571d843f180b50efd170e1b6807c8af3000c2b9c0a7014a15944b841d187ea0fcc0e8456b90b6140c3ee42cd859a0d744514557983e07f2294c29903f913ee4a5847381721d7a1dbc5850632))))) (q (q (q (ReplayFast.packedGroup 6 0xc1442d808903b20b3419e82fd0976015420d8021082609f42a088630a4a2794389832a860b081404481d9059a0cf40cb81c7063a3d3c10284d300aa079447b82730bb60a0453187eb104621bc1d78cde859b08142698089038e0154001841b07ea008428884b90366160c1a78f150e2a19d418282cd03fa0a741968207041e2e82196c055142608545e14305869e0c14196434f840a01542b58e9110010c161828f151622200a196c85b060a1ffa17ec3f5002a15dc27e84b88113081420d83f5002a022419684d305fa15dc58c84d709f90bf626b8089065a0fd43df87c70f8a140c17e8be7069e12e40d9859d0f5e1ee451080b9017616fc3ae877b0f6211a41b68614869f1efc19687c70a060bf45f3805513c20814112833c85fb01543df832d0f8e140c4f083f507e60d741a787af0f62167c0d98c6b11920bf43e4432d840a12ec02a841b0042005420984d30a22165c26b84fd0f7e09f42a087c90a4a27944c1408989a6135c20d840d040a146445887bf0976015420d841304fa22e42a080890f910ca602a8ad2863f09e44124225844a0caa188c4df000a141a187c0550ac22f120bdc055083610341f98b6f16b615542a98b7316ea22e4289817b18f10afe38882bf10450c1e02a8bc0860305dc10142ff818a1fac0628b670fe10bf62928bfc859f01545f642bb868a185205ac7ff016a1e420bdc41b082617cc266854082a301545f9414d861e0c443db4147837a1cf45cd40c7860e1dd2044c52513c901de02a89d311b2070a02ac147018e01dc30a805509a2103420d8089018e051c2898003082612240a682a3053226cc2a28cdd0b8901560a38089018e01dc1fa86150c1e136c2348c1f00aa207c427884d0eda1eec3f3839b04f216141ce81c5171631bc19f835b068e054416782bb101e05ec3d1405587ea051c06380770c1e022426d8c1f00aa163417e89af094a13fc41187eb165a216a17ec1470112031c206841b0a260b3c54b42d9884602cc6fc83fe859f051c0638089081a106c2898c05028e031c03b86150912103420d80890a26302c2118145087501561fa8147018e01dc307808909b6307c25d861508c211a4206841b0a260fb439888270f8e218439c877510761fbc18a85a51ca6161c061839b038a1c3454a8c6f0d2200e4252805513e229243608dbc857f09e43f542bb828e022406382ce82ff05640ae878482f7172471341478ad215940a3814d891a0bfa0a3c0c700ee158466e817b0ad21594020854d0c2217ac6b582ff0576053421e86d50da61bf43158147019a05fc5898e7b147505fe0bf802d12c505fe54c8a970e3a29ca0a6c077029a03240bf8b16829b000c0398115029a2f920bfc4190006007c066816f01ea2a4c5a1802d025229da0bdc0c700ee15a42b280410ac2119c17f84650c220aec0a3c00308361064010801f1ad608041018073077a09c40bf80f5028d02262698089018e01dc1d24089818e01dc17383f507e6135c26586150c1e11a423089070112167c1958c6b0b7205ec16c82fd104a1f1442d87731072205442a831501860afc5ae8399038e316217ec33309ee135c03b82fd0f6e1ec41a383b685fb161419984f7036a167c78a870f0d92175c19f82e085b3241c0638077104e20c43ba87c710c220ec42b8817063216245db80c3038e0afc43d42cb8f7e28dc429417b87ea031c03b860f07e602242cf873a829b01dc06389ab100e205c1ac87ce8113031c03b86150c1e11a426584d7065a0534165808903f20b340bd8be48597106c2098a6481130ee42e480c708c201dc17380030836104c2fb8545059602241ca42cb858e11a400d801f019639c20a6c0c700ee1854001841b004205340bd8be507220e4c0398175014e0a5406c417b818e01dc30a8489093605ec212843a82f71b443598ed2829b01dc06386ac81ff067c3fe407780ee03fc0018601055a05ec2b2845f05fe05b435740ff82f601dc063800308361034010860d076603fc0b984ef029a144c16c8e8f05fd053603b800301fe13bc0b980c7029a0a9c03981eb814e000a0a6c59d08360fd4010801512262c6207fc077059605ec063840d00ee119c22f81eb0c1a106c28982fd01fe0f841ef82fe81ff2f9c07f814d184e1e0c1a688ef0f0105361d9800308320fd41f9801f01ea03c4635816d0b421e041ae877d03f20a840a640ff97ce000c20c83f507e6007c1af80ff01ea03c4635816d0b421fe43b18159170103fe5f383510006309c07f880b101a05b423e879c85fb01dc0bd846708be031c0f5860d0006106400f830705fa05b41f080f1184e0c0427f8841106e11f43d243019096213440783a306cd0bf600180c713660a9c206841b0a260bfa16cc00302e60054153838300e60a8467441eb818e2184063817b108a0b6430081eb10c90b6603b80c708ce1dd418f85b7018e01dc38a82d911de200a16cc675018e01dc2338775063e000c05a879502e60b641a280c70f8e000c20d840d0a321f7c57988f705fe0a743f742d98006031c0bd807708ce1dd405a879502e618341d9841b081a0aac19383eb07060ca20bdc46500ef05ec301807702f60ecc2d680c708320bf41a98375058a0c8416c8831105e1e1c2c285b30e1e1b2455d88090b920da46b5865107d602ac73842d982f60b64063830106a60dd41fa83f3089e) (q (ReplayFast.packedGroup 6 0x136c001814d09ee106c010801507e6104c2a085f30a8a0f5c2fd82ed0bfa07440e7829902ae05ec06d846b0192117417c81f7037e07e40398caf0141055e00181491a3503d601384e2812b079c1a5406d87ea0fcc036807d012a03d40a680770bc1053602a841b0826399c4f240f587ea0fcc2a8854f01ea070c2f040f580aa275204ac0550112106400f87db071a0de43c880f5166901f602a83f507e600f44ee85e080db12ec0368197012a13640a6807d0ad20c3c06b817702ba13640cb84f701120c640ab870d0dca1a6c0bf87c70f560a4c3d6417f8dbe213c3f387d7066207e44074177897601b40cb809500fa1364044884d0f8a21843ee84a30dbe068c373838706e21b243c98abb1029035e06b831f0f89035e06b815d903e10143db40d7839a09e418c87bb1ca60c9463d407d829a12ec0368197012a136419f808900fa091406b87dd0fa21f7c67c839c81af054432d822b065101f625d806d032e02540bf84df029a13642a6833f011201f42f580d70a66119c0bb815c82ff0154213842d17d505de02a86f90dfa18d436a8e1b1e4608ac568415d832e13dc02a87ab0fba1f5c3ef87d3063a055c25181fb0e1d035e2ff84d9032e0cfc27b80d70f561f743e887df0faa1d7c18e815702ba1c64177870503be0b9206bc5ff09b2000c15480d706e20ddc0fc86aa81af0cfc001841b004205dc1c38073040605fc06b87bb0f8a1f1c3db82930946317c56f869c81af0cfc27b81a301ae209c593881e82ff05240f5417784160a0c0bb82db02fe056c3ad42838f8a1f1c3d883670eb9082e4138825100e0d9c3b3417789ee0c5406b884d10c21e4c40a84a30732195455d40d7862a065c0ab87190e0a0f3c17282e90732077c40b876516f2035a0abcb9916f216d203ec14d097601b40cb809509b20cfc044861108d201f43f087c9092620a443188510eee0c541c383710bca3c5c3cb871902ae3c1a03ec14d097601b40cb809509b21534044841b081a008400a820b02ee0a0c11581a5119601f2141c0550a9a2b4462881df150505de28f833f011201540a0865b0da21b54647868509860a2c0bb81df04562892105c23b0cb6082a11dc0550ad22efa105c51f0a9a0cfc02a800302821b4464784c302ee0aa41158ac282ef16ec3ee82830fa1053625d806d032e025426c80030a9a022402a841b00420ab43008561041605341878bbf0cb605dc561414d8782015411d8bf702821b4436a86350d0a386c0a6828c84770f0402a841b004214b414686810d0a18d436a8e1b1e462b440bbc22b02ee0802105c33f0fc20df4249414d848a015420d802106022b5a0a0c0551e4610f42118bf0812b26cc1fa83f3012a05041b586150c1e31ac23285a2828326cc04a800309b60a8c20d802102820a5c1014141800618541c9807302ea029a04ac00309b60a8c18184190036104c00f837d06460e1c1b881f701ea0c240e78d73014a050404a406d867e12ec001841b004201b44d9820b09b60a8c0a6832306e207dc0e78202841701b44d9833f0976136c0d7814d8d3e21840a1880280db15a426c854d067e022402a841b004201b41058b9b173a2e242b08423087a2e8c36884bd191e111426181fd040616341b583710952143c371814d0c45082e26c8015195901b626c80890832008400a801f048a082c0dd81bd114a08ec16b837101ea01b42b0854d00aa2fc456b8bf702023a6a036c54d09be0a6c213806d1bc90a6e02a83ed15a2039c59b406d807a153402a841b08321b4436a86350dfa1a3c2f585cd142a33540368952841715342d480551736266c5ce8b890ac2108c5d1843d097a12fc36886d50d9e323c34286fd0d761114261828d1dee1a3c2c6839f09521b74348804d08b20ff2044c0550006106c2068021002a0814044819f0416089414d84d9037607f4100829f0e5201f41638373034a2e7a163c055058e2e241078b92858f0854441422580aa2fe2105c089040a067c25d805508360fd4010801507e6089426d820b13be27842f08be7058e2e8419e81be858f081402a80030836008410385291785082e102841b0042082c1a7832d058e0802196c003040a106c010852906590d3e105820500aa106c0108015037e07c44db833d8e260742105c20500420054107820b060a06fc0f9859b04aa0b72182c05507ea0fcc4ce8b93133e1782112c089040a067c02a8021002a00f426c8bf90bf2181c2b481bb044a0cb41d6827f060a207a196c05507ea0fcc4db8b890bc208545dc430580aa161c0d082899e2e123c74684a8844b022402a87bb0f8a1f243db8587091e0c641cf85b50e2a1c6436d87050952085410583cc833f106c2068d64811308940448305096601542f385df09a6081420d83f3082622c463c827d05f6399c4f2899f1e06067c144852510090c16102841b081a0b362698518844b02240ec820509a60b3419e832d060a095411282050836008450682e684ab081420d802104a90cb619682050112076416684b505fa134c25d805508360fd41f9841310b60a041a7827d0a82218c29289e50bc22f721a7c85b00aa0fd41f9856b10c22f9c5e183df0c2a183c4128469091a31ac3b98b7301a219ca196c2cd040a02240ec82fd09a60154001833f060a216c140832d139e15ac4f08bc311920a745fe85270fd90cb610284d3067e) (ReplayFast.packedGroup 6 0x1545f582050006013c568809d012e2a0c5df8b09008a38bc360863100ed013e02a804f15050006000805517d6081400f8a83008a013c568805f1d4a1b043188095011e12346808b6e812b000c039805517d601145178bbf00ef25f41138b9c80bf01542158bea809f01545f58cb90c661aec00dc42b1d490006102801f00aa000c027801b054e023c2448001159e109403b400180aa108c21d86cf0d763cfc1ff8a250002324a00dc04f0666000c1fa801b0142029c246808f07c205b44ec824304c606bc67e8dba809f017c199801f00aa013c04a8bbd0aaa214c26887bf1502077c1138b9a812b0154001809d01322a045b68b07007e27da027c01f00aa000c211804f060e0a9c04c808f091210ec36786bb1e7e38bc51a408f858a0cdc30a404f8846007c02a800304e6155442d884b10a60e0421e85a50a3a134449386cf0e1a1efc35d831d1c5e0ffc51a804f009a025c3488a51072e0f1447d882280ef12240178c9280bf01545fa805517de081400f8a871e7e1af436086350c6232e456a82271742017c2cd838905c1017e02a8bef150e01144be8bc3134234045b9401f8176023c20d840d00ee159400f840d0836023c28981b51b2e007c206841b011e144c0da8095065616e42cf82c500aa005419f837d070e28fc19d8a15011e017c3c98785076e1e5204ac40d0836144c17d864e811f007c16284bb0176179c45c82fb1e061594259819f1252136a044c05513c501de166819e803f02ec2b280bb012a017c001841b081a007c28c8073001618540ce80c48017119423480550016200c40087630fee1644788870f0db21b242ea856f08a1002e005882f1062162c6ea870f0d9217742ea83570b76206c3018832801711a42ca80b90eea000c0ba846900e6002c1a28117067e0ddc3b380df011e1d9200fc0950112000c15e801f08d204fc239401f812a0af405d85e70bc6177c02f80890006007c03987cd0fa602e403b875e803f000c20c83f507e6007c08e811b02e6059c3098c6b01ed03160b981ea8177017c112409580be01545fc806d87e61594036821908a6106c20685990b3a144a036c56507e601b42ef85e308a601de001846900aa278c4e88cd508c6184c18582fb127a0372036c00308d2159420d840d0a321854306819d02f20ecc05382411291017e02f84d300be13dc044800307ea01b43ed83330ffe01dc28884b90b3a20b405c80bb0ee21e44234816f057501de25d84f700be01b442d80890fb60ccc26b87bf038e1ffc6ea87150cea1c3464686e50936065c0a182cb04e601dc2e7850b0dea1a1c04a8823057e0d04286409589760f042fe828d10be03145d4856d098101de3ff800310ba25741af879102e601cc053406d80be135c02f84bb00aa106c209806d012a031c03b827c818f1504534409580be13dc0368511032e02240018273012a0a7414a87dd0f560bf40e3827d1426184c33b846508d21c643e98f110ebd025602f84f700da144420d8d2680db01b4001841b004202540d88614812b01b4139805f09ee022425d800308d2119404a82950fba1f7c3d5875f0fa6071c4e48197017206cc3e6409588ca11a427b841b0826151404a82df0c060ac204ac003083600841538ec90c1d01b602a8bc100aa15545f9405f897601b404a805f0a9a136c063854d1366000c15180550836104c534854504d60a5c6b980a4818f15344d980030546015420d801b0826007c0d7807714d2399c2a083d70be62ae466a8bcd0b460e9423382a102da032a02fc05500be216c4258587091e031c25486c70811031e02f84bb09b6017c0018095136601b427b8197019209cc12180730f222174044805503b20c0c39280c70c2a0f045ec8a850d060a3a063c4690c06031c1d280b71059032602a80d71781017e064856101ae136403684f7011205440a086d10c6a386c183805f032e01541218a2503be1eaa064c055019212342b080d709b20254036808902ba055c2e985d102a205040bb86d10d9e2ef418786bb084605a20bbc06d19c6025426c815d0112035c02a85610192055c2e885d3091a050436886cf0c6a1aec02f81691512131456b4169991e02242d4805507da137c222848f09521b7436386e50e1e16cc39787c510861a5c75d846d08ee18944c2892680bf01542b081410daa1bf436780030192025c5fd805f1615055e02a800317722f945ee8a790282243c36a86cf15961bf404b805f160103262b080d709b2055c064415d80aa218442787c70b0e0a220abc003014e01545f98a8502821b4c315865f173e08745f640c980aa2ef411d8a6f12822d6a04ac0c9012a035e04484bb000615a40ae87da812b01b402a8bd902ae03242e7806d09ee022425d8169012a13642fc8607061e035c6718df7087a0f1c1e186d10daa323c34285090a160a2c27086df0dca1ba4386872d1ca617c4431409581120154001885b10961f6c24785870b661c3438a86e50db61b7c63d84a90f7e07340cb89290fd6306414b81f9012905a602a841b082627545fb85610a8217cc2a287db0bfa07e40e8841d1045055e06485cf011205a40a840c980aa1534064851f0a4e29a425d800302ae057615184da82af022425d80030f960a6426d40c98976153404480550006136c0648a6905460a643ee87d70f9614741928f188193153425d806d00ee))) (q (ReplayFast.packedGroup 6 0x2bd469740f78056011428a80f70882189c02d81d905660ae412285fd1cee190c35f8f3f0a4a22640d088ac81ef00ac7678893034222aa06fcab5015e2dd206eca9d015e2ba2064c06f007b00f45c140c780561b4436786d30d6618ac1fc85f507ed01f60cd86a480ef11f4720405f96ee01bc010807d170200ac02f406d8002011436786d30d4601dc31584150a7601b402d405f847210846b0849b00922dc44c883f900be2954577407d96ee01bc01080c70a9a00ac5b88b81170610841528aef00fa2622063c02b08462dc45c08f57016310844cb408f990201ba03bc045185e1aec73b86791e7d013e1c081cd1d9e258c18d866e80432dc4027808f00de09cc5bb84230042031c15280af153a2acc031854f13d6258c0588076818f013c5aa802100de0eec0218e37156900865aa804f00de2ddc0108b83054a02f604f80bc804308cc25986930ace07c42738021013e02bc1598a9d0a6e263a010c021118501de02283f10e0e0e0476789630da2071c18d800d03ca125430c8670809f03240378b7716aa013c03b8b730a9e031a03bc02d16ee01bc064804f0a9a2d5401d823101ba147c152854f15e201f403b40dd80de075c5aa407783e201da027cb5503e22dc4211802d009d01de03b81ba81af108c7ab89eb0e0e0e04767848f0b261b4c0e3862b1c1e0c6c73d40c980de03145aa40c79c6e2dd2062c03b084208e42b38d4f03e2364c0c640bb81f2357205cc04508460fc43838ecf1eae1b440ec849b1c1102d67ab89eb0b2617b2037cb7700de02d45b08b811c3e1b4431a84c5156102d65bb806f0169015602a8ece816b108c5c08b7116c21554016824d1d9e3d5c36b8b5480df01bc27b8b77008a2dc45588b61002a0ce452c8d870c6618d468b896d190d023e013802d155902260ee86a880df01bc5bb808909ce156c04740958ab6139c21b88e50a8a09b429b8edb08d5023e015819708462dc45b08c410c52189c31586b30d761b4c1fc83f71e7e3904059849b0896269c25d845509122bbc21b8a2708d615140e78eda8113364c5aa407d89360fe422086b080df2ddc037802b17062d840ef89ee80ef074c26d406f809a2d52036c5fd0d11017e04c825e80ab0764027c87f1ead013625987c0807b0a945bb4021886e156c2738261046607c42a385fd0561007e276820280370b041618616802b0ce473c400b855613ca001c02f020201ba000c41b081a00040058003002a132c28940158aca0002001c00b0006000444280010aca007c42a800310420c6400588570b0a000427b841b081a144c173860f0b6a1c3c3648015065616e42e48b650bad005600f84690ede1ff405c84651055002e000805509ee278c4ee88b88007000427b800b000616bc00d4003801617f4000860709ee000c00a829d05fe02240a688b8802b002c2fe801f10b200042f3860909ee005400dc0891171005600185b1076205b4243400b8002106c206800b0c02144c00a800109ee007c1fa83f30962132c635885510ae1ff440885bf069a2882005c00109ee106c20685650a32183400a800b00d90056190841b081a14641be83d48003000426780550002000c2a6801f002a1f64154801b177a2efc1c08a6e8037007c42a801b10ae1614000801509b21ef418e85a500aa153401083c10c0221645f68bf313ae108c21e86d50d9e1a1435d828d07fe16d40e283a9009a377a010c01f10aa006c42b8585000200543ec84d90f7a208413c87e903f220441a3839912723c5200dc0030002007c00a87d90552215426c87bd063a015426985f90c0e18144248859107e161c78b807d0e321c1400d878f00e61204121859b032e2c7c2b8882a803720841cf815b1c5a0f4c085827903f21fa200ac4d90f7a01545fc803d0006106c1fa8021002a0fcc10284d3037621240d0850503fa267c42b829f0bc20b1a000c01f0002006c26b84d110a61f6442485010449006e000801f00aa000c20d84130036132c17e88530f7a1f64027850310ae09f42a08a0500be0a74534405f8002006c17e801f09961f6442987bd009e140c42b8021002a14440db825504fa21642cb828110aa20840478465105622241a187171021013e26588530fb20a0402a8003083600844f08bef1786013c4648bfd085a18b4586804b1c5e1b043248d38809f01540d980ff1741006e000805508360fd420984db003626cc5f7804f140a07544c7826b1619013e20d83f50042155a00dc001002a00840dd81ab00aa106c00d8ba1067a069200dc0010356008420d833d000206ac00a80210376015420d81a5133a260c0008015004206ec0d28305067e05ac26d83f50b32006c1a480010006106c179401b80aa000c5c482c70fb61eac3e9827b0e5613ec3e54001840a007c02a80030002006c0278bef150e3cfc02286bd0d8218d4318864919722b5403980291a02016c02c8b73013a025c05a8bc3161a09ec619404f8036013c102801f059e017c02a8a8480bf3cfc2018cb8809f006c000801f00aa000c02f8acf00ee15540278bbc80ef0154010801510a61344265814680bf006c000801f00aa000c010801500be1b3c35d8f3f1c5e289451a809914de155442984d1099606f439e8a6080bf006c211843d0aaa0ca41838003009f027404c83548037007c02a804f16de2fac54180451dc2015400d8bea809f) (q (ReplayFast.packedGroup 6 0x18e425d845509120254572408f81c6023c0adc04101ba2c6a047c0e301ba02a40328045005a07ac57b8097116a1084037822f02b6023a0f5c3f100ca011406387070a9a10840f58afd012e22d40eb41eb87e2019402280c70e0e153401681e783ce31020b9c02d02e50376054802d01ba29540948ead016e2bea071c0e3148e02a454b8da301f203746408a3a81bb012c06e40e394e6038c0208421116a025c5338a7b040e13b4037822f16ae059c44989f91315038e51d8087148e012c0948c8b08e219043298a97153202a42bf80e3020629ea0f3c6290d6605ca0f2c22f09da2d5c49541d7845e13b45ab886a82eb05d405941d59c6e2fea0e9c25b149e309c2a141d1808229cc51d8a97010e06cc54c41cf95fe28f410e8af88367147c27b81c502f615540d941c5849a051c542417b82f62e7a0dec0670092153c4aa8a1e809f00b40228423009e10f20dac94d198d05e65eb8b1d02f22fea0c6cf230d9e30bc24c81a51781013674586cf185e1c8c58d404980da01340c68021124601220d9c04b1dd23872024c0491c6e01546848b0a80ab13dc211804114762bf4016855500a905be5728041167101260108923009205bc6c98b1a82df364c5fc8a11017a25c4118825e817b01045fc404d809a02f40108923163a3c8c369862b02dd02f6036804d03662b84036804d03662b8c5508087017a2b1a0d9c0210366248c58d41b398aa029606280a4809b01b4026818d9116008209ec23d11a503562b28ea0809b013427b802101aa0a9409e81b3150903560cb8bfb091601040598a9904e61b4436780d50da50136026818d17f1035635986bb0c5603520d9c4f7008229a44a041b188422fe20d7cbfb0aa62f020c6c07f031a01020d2c08709be108c2a78f230daa1bf449b81c9005a3d040cf41478056234209ec2a5008101b6010806d028e2af4569813d1e49068e2118a22828f051c01082d5150906760898a7a81ab0114016886d1e7e016c06a83f8828f00840a389230339067e0258f230a9e013e3678e1d185e013c6ee419d804205fc01c8c8108862c6a0c6cc11054a2c6a0bfcc8115ed051e0a3851f02f6248c07b417582ea08720bdc04114ce2e3c57b8bb102f300b40abc5550495051e020815701ee051c38380b302ce3b740bac9a70c4d051e3688edf0d66312454b40f780822c6c1268afc80db051c010806d157a28a402280f702ea27dc550417590e212ec24582d881ef28a457182a5013e2a845698ae30056159c76f870708821ac41fc849b044603da036c021009208e421081751ac2126c00781790092003c210823911aa157c273848b173e2a14585802b00da3a220bcc923147605de016897a801f08e40074175804205d40bb8a85161601144fb4177854a2fea0bac021190209cc2b38f1f02ea051451d417589ee1b4436786b302ea2ecc5338441005a035a0bac03902e70fe424d816c82df3b7451d416d884213b4623415797662e3c0438af6828f051c0ab802115a6156c2738a8517822e7c10e862f0c4e1a1435d8f3f097605b42bf8bd882db00ac0ef83c9040e0a1c1228545086e3a9c5854157828e2b4c010842117822e7c5fd8a850aa608740ef862f0d0a13b41178eeb17b205462f38f44828f051c01081511e9a05320a8c02102a2055c01c842314e6011476e80d10c52189c4368e7d0d6630bc35d848909360fdc31c8f3f1c82112c57e84bb02d3115404a41579e3e00e42ad842109ce1b4436986a10d6618ac1fc849b1a9a2a4410282410b9e05a40ab41519e9a05420a3c0370042051c0ae81671dba18a4359816b87f2126c000c22f0a9a38446b3800082d30f240848cd082cf2a642a98a7282bb2b1c2a98ae282b72ecc2a98b8e828f108c3838f570da6126c315814d028e09044694147828e1c1c369862b029a1b5434286d10d4205440ab8edd14e60f2477a810905a209141b0832f045e13aa0abcbb9188229ea0a3c4231eae126c10288d3028d054653380d11cf505365638abd188228a20a3c7070da618ac2118f57028e3b74533414783423b3c53d820714e50006000841e828715544ca4141847a12cc469413f893608b446941178d66125a085c4ed1abd022e2a9808a81bf012c05480dd8dc2322a04cce3716a9021e2148086811f13b421183f10e0e3d5c368849b001a247428d408b849e3872043c7231c023932010c02114ad008e000803b18c60bac0c787c10116021c20f80230b96111c257406f84d62d5c362405f89da21aa010c05f00de00840474077985e1aec03b8ddc811f2ac40218b70804301bc06e805f00422ddc0478099046a2bbc06f8b7081332da469e818516e2085425282d1188901e62d78a70801f3cac00784370132158c12f80790822399a07fca551891037602f8b77011e037206fcc49094a1bc435881d9185e0aba06ec42317063c8c36886cf185e1aec7208aef00c637742418ada81931af425686c080bf2e04037805f00422ddc06480dd040a037c55880af16e1037e43884bb1e7e1af431a8cb91561037601580ff013e037438d80df09ce159c01580450d261a8c4c7862700b6076429b82b281ff159c0228261086e21c46f884bb1e7e1af436086b30c62016c0ec82b10bfa145406fc49b07f22dc2064c05f004201bc5bb80c9013e037406f82230ace00ac38d80f709360fe455686210c6a) (ReplayFast.packedGroup 6 0x9340008a2b016a05140ba40f78102025400080f70e0d03fe0008081012a108c72680f78da618ac0a640b580822a8a04ac08101fe025407b80b5136103de04080ff012a108c0198025022203dc106820515ee2ecc08584370ac2139c13584cb0a8903de53380899cf218d436886370c5618cc35d8c870c3a164c2118033004a022468840958102108c1048c95012a020410489b101fe108c01980251de618dc31580f7041226542a68c87089618cc35d8d8701de2a6451d84e704de10dc49a84230d8604ae25d84c707f6036c248411180822be205ac20d040a108c0198025000202d413b8c330c821acc24b849b113e042e4698b96816b108c38386cf185e1aec6198e2f048e02d207fc423010200cc72684c90412226c53340f78082073a071c1070041037e0008ac681bb199c35d852081a711c432b86ef0e110336211821d1a8e390205cc08f150902562458020811f108c0138024810f00045704081950a01345e08d87173d01d636886d30c6a18ac65c82811961015601384231d9a1c1c4ca86cf04ea3972026c00115a500de0008a28804b08440a1400d817a2c6a000c03701de0004012803b032e019c024810f0242013c6d38b1b17aa284454b802917f2013443e8c1107f200340c78cc7036a126c0df840f04d209940dd83231e7500de0128067000200dc024804f813a043c6a2403780ea009402a8075004a00dc211804b00c613dc020819707e207440c68179036626ec4df804f0a9a051421d8a5507f213e44c9869708f211dc457808080eb019c024800102422c2c5428bc1031a06cc5fd406f949609c437d865f05ee0592012c06f004a000403380490242043c03a8da316162c6c0e48d3f163901d60008067009204840128a3b004a0004033804902422bf40378035028e087458d86290c561acc3698b0b02d61c1a037c0250002019c57b81210091009603380490002043c0128da3013a01d40378c1117f22ec454b804b00c6108c1f880c7087a10ec220848907d2189c164818280eb01bc03a8a8514ce072454c4075804a0004014804b0846043c04e8221189601d420784110022004c07881fd023e09147408e1d03b20252037c001021e34fc012c06f004a03fc5e0406f80de012c012808b17f609345d9406f83660096047802517aa00040878bc1171e00b4025806308460fc4063843d0a9a01ba012c08f004a01fc043804d176a017c5fe4087810e023c0128001021e369400986c5048a30cc321862b12d62eca047ca73004a012c0458a98804b023c28f8001021e02e4012817b00be2fe2012cda5004a004c36282451866190c315896b0ab601bc5cf40b997aa023c5e0855b14aa05ca02fc04b00c60fc402f408f8002043c5428037152e156c037cda502da004c24d86c507f20914642406595da2bfa02fc0c702e90036117822717610006033804900022a14037800d013a0114640822100be2c2c0328e35022a004c6258d3f08222fec07180d880cb2e7c1108bd905a2085444681bd1d8e1bb45fd400d80022a1401480451672019405483f11782071470f85550da21b3c1c0800d092a072c1f886630dd60444260406f80022fe40d8806f013a0e3c51680130472042a037c00116720194054806f0e3e2e7a037cbc10052259c0ef821d030a18bc31386c50d0a30bc1228c331616025c45a806f17b206bc103828a80bf0274629841104ce08c401d818f077e15d43d981f10df60b7426983e28003019c024800100be0334047817f07e2034c032814f046200ec01b80a901ba02e409340dd813a08c406e408f80be033404e8d450002023c06f8e371695023e025809d18a61044118854f011d037e07c80de81bb15344d140cd80be000427b80cd166205bc2aa8087009638747748b4a819b015406680dd14e50336025815a80bf000402f897f1656260412681c918922cc45a5813714aa2b9202fc00107e2017c06680d389be3c8c0b186ce819b03dc13981c3013a049c0668af7176626b409b40cd808a108c01b80a900ca0fc42528c490d621ae435a8c2d0d7618c436980b3091239f47208f3f00b6006c30b80cd01a6033c2d581c7031213043758699025636fc07c8e04824f24d454c81371475017e000805f034a0724533405f81ba000402f81a314cd017e00080f7006e02a41398a67009601941f88c490d6230bc35d86171bba30cc7178189030e049c02f40f789ee01040f580f715ed07ae02580ff02b7155438386cf185e322a07fc0ff171d038e122867e812b1534701408f9e86387202fcc1d0cfa1302000c00100be3c745a48a9701ba07aa02fc08f00be056c5a4405f8002023c6d38c55022a025c02f8b3115ca021c6c98b4a80bf08fc210802d0076019405480b90a9a017a047ca970002369c62a80f9012e28ec06f8a4680bf063c02f400181c6023c04e8095169200040bfcc8115c90006595806300010256047809d01c6019404a80a902fe07ae6408b1a82ff0fc40228bb1018e02cc383802d04421c6c1fc8993001a06140cd805b1a7a189c2208c10812b023c07180dd02fe011403283f1018e1c1c2a68421047202741c78a2d0026017a000c239005a1c6c1fc849b008a0fc406380010e0d023e071802d008a108c0478b3116922cac62081df0c52189c3158ecf0d6630bc35d86d30aa63ab41fc83ff07fa02cc5a5844b0936)))) (q (q (ReplayFast.packedGroup 6 0xdc54280af006e1bfc019801b084629cc0128a9718c609146cc820d011629ea000c01b00020034585806d001a2c2c000801b054a0752006c00104e600dc00d81970066010c00680d70a9a013405780e30136032473c81f1040a380a026c0370036065c0648e3c801b000401b8043003613a451d4001806e006c211805900022f045858bd9150a02e405e820d004e13246c18bfa800300dc2118033009a014c0008059001a00dc05a8a8f006e006c0cb80890aa608345f48d831609014e00080590a7e00da000c0370066108c000804d89ee0132000c0371c7a016400d8197001a000402f8076800303bc01b8e3d0c661aec50e854d17763d1c2c9844b0036065c000842314e628ec49a8a7b02ce154c10684e700a609bc04380db1c4211542f740878042029c08e83c910ea21e447d8ccb10cd016601b808700b202e605c8bc080b30164043c0870116003205ac8df006d022e00d8037096e0402043c087006e2fe454286951bf6153446d8020810f006c01b8a1d1776126c2a6800d047a3a7203bc0890191017e01b8e3d0c6e18ac50e801b032e011465882810191016627b8037084600cc026c041004a2bf2024c4b3003500de01b8149009100e611e8038806f00dc00d8e37009900de026851f0002016401b8ac715a621f401683f90936055c016801b00022b84273855b0452318c6b386a3131e189c484853680b30004550805909ee00dc0268001086e010456185550eae0e0202cc0011542013400d80011b0602d456a404d80022b8c010804d00be01dc02c8001006e2a840d28ad280b30004551800100b228aa03bc01b00db07c448f405f809a000402f806d158e3c8c3678c2f00021c8c550406d80022a8c0258ac901162a8a02fc00100822b4a026c00115c600dc02f804d00d3159c00d81f10966108c63182451866136c32184bb0d7e3a92026c04d0185017e0268037008a000427b80c30116017c561404d80022b8c00d802104ba00dc27b804d00bf00040ae802d0036065c00084230e0e0e0406b8ecf13d63d5c36a86cf12b6257c25e84bf03c6164c37e86bb094e390436e845908ae189434883cb1ed1016e21186410d7a1b4452940398aba3a7200dc00100be2af4034803900da018c015804508460fc452a83f9010e30bc35d801b00ee30cc6ee8ea51c8202cc097812d0b52073424186d10da61a5c315852b00b631ec0f082f0810f00ac52a83f91d5a018c02283f10c4e1b3c73d805b0166066c6ff899280db017c026405980b200042a78ae080b3018c21183f107021c1c3678c2f0d7630cc6ee8e410a5611f424184388073017c03680390002016406180cd01220724043405980be01b401c805901be000407b80dc819b09cc0e18961019903762b380dc81ef147c000809b0ace0fa424689a101e6030446d8d6b1276271409c80170302024c45e811a81bf000454f405980be0004570803900be01b402c85690186000406ec3e904e6070c2468921019b04dc57140c380022a8202cc0690056011402f806d029200e4139800108460fc42a78f2307023b3c36a86cf0da6076437e86bb0c56390402c80c30ad20fa454f809b0e9e0adc453801b048a0f441cf868e8123159c03ec223012101a60008a2900bf01f46fd803900be02bc0108273008601a403e80c91cf2081401980d70a9a024401c805f00d2010c5d840c9884618cc31b86bb0c561ad47528d111cf63aac24b81c70636123c2c98e0e80fb299c034c25100be0084066807d11ce00e402f80af1cf208140348e79040a010c064407d808a01841f886330c6e18ac35a8d111d5601f424b40cd8072017c0578043019a38f407c810102662a5c1b2853e819b017c01c80af013601fc0218273014601841f886330c6e18d435a86d11d56125c383844f089a127c2a68a97024e24bc49984e511b626843128a7b0bc61c3416882e11606228202fc05f173d01a62b3809080bf01a401c8273150a017c1098217029600845fc8bd90ace236a064c09b17ce0f7412c8199056a07642a68ecc81830fa46b740819db204da034c0310072108c040814901822a140228b0b054a2fec43884bb1d4a1af436086bf0c6a18c4369806900b2056421d40c18062108c5fc82170916324a040c039004203240408213040a159c0608091813622740d3825900320ad4048808d07ba0b8c0998d9c8183159c46d8b0081032a14211803100d618cc35d8ea50976159c0608021150a011468b81d90ace28cc04040c98192085c5fc40c9950a0114018842300d618cc31a86bb0da2345c752843d03b212ec5fc854d0cb60204060c4a1086e2c2a040cb0f01360e8202fc04b0062018421183f100d626544928d170c6611040f081db185e1aec00d8c331bba38bc1d380c10b52094a01cc03900be037a032c3f101b9017e02f8039171d017e02f8039004237ec539405f810200e402f80c904262ee446e806481930194211854d14e6025673c86370d6a125c24d86330d7635e423a8ea480cb251c78281a11d9a29ca02fc0810dee00e403289b114ea03246bb894310ee3774369847d016500e60008095157a020404a80ff01ee1534085806d000200e402f8a288073044401c814307f2126c1fb844b091a139c12680ef0002108c0a68961154228a4313826f019a1aec09581688287000435c8631029904460008ae28217) (q (ReplayFast.packedGroup 6 0x30406380cd018a27dc5aa40cd807e031c2b3842100c600b41f7898901ba126c1fc86b10d6a30bc3698d291cee10ec29184790ccd031e4fb8b80818300fc06680c0818727dc5c140c18392153c06140bb813a035c0608f1d009e351405d8b488183027401b809d007e018c1f78c11176208840638de50a9a0fa406040d7813a035c06d40dd807e018c1f780c70879036e06c8001180e2c4c0668ba681b310a42138b1c81af00b40e48c49163a088438d40cd8a9e028205cc08f0172020c000800f0086301205cc0b9019a023c041805301ae000460340d78122000406b8d59174d035e0108427000200b44bd848b093632544f3821317bd02e604780af019a2a84570803f017227dc55840cd811e010c041402380463152006c09b001a1c0a065c001151902e62b380b8819315a407940c390e62d52059c54d0165030606082570569005e0468093002e22f201bc037122d02f60878d3e81730fa448580f3127635ac11184ea816f091427682230ace0fa40ff8d6b01e5029e2b080b280d70844035863b014e18ca018c0310a9102d601f8a5a81670134056cbcf015700045e440a78d0a1bf46178046809711c4094804a809b013404fcc0b00a70004602404d80a6023c04f804100a601340008b13084a15540008a8d014300b401286d71da1027e029824d012b00045d3405397e60104549804d012a2c5c0298245049e334c606409595262b145d6404987de012424c4053807e00b42198c3d00a625a4320404d809a023c026800115b2155421282111351023e0008bec809b2b745f9804104222a4c58b804d17fd022638e848511c1021e17b82708107000456c407b81a203ea036c2d1175900260688008808f08442a884df049e10d431e815318861c7439188e11dee14c40e38ebb008e0eac178404d885e0252025c8e10093192402d4025805a3d5a008cbab1495003e0368025001e012400884f7011206442ad84b309ce021c041818f05d601340258229119a171c7338e110bfa178c472858100f607cc61483eb026202ac4348171037e116c72d407b84521a2c0dc404d89da0132011c407004501de21384c880370e3c00d404b8816012a02fc56511b5016e031818a80732cf43908b12802300941758087007200946c980490142016c0f987b509ee003c044802503e6318c2ad84e7096608a46b38e671ce206442f185df0b0238440c789f91b26017c71c801108b611242338bc9019603ac098847f00f5016e04385df0bc600e401281910966364c2ad84f7001e02240d584db0b0201dc61b80ad031e08a46318f530a7a0be40798c231cde016a01cc025096600e2045c10115b1022607789e8810f156c01282291d41020e1b782ea80f71f0c43a407999de2f9203bc229037101d646388c506822302036cd83004901a601989cc80bf063c11481be80b7086c07840598916295a024ce37004b00940244053807e10cc731863f1879009602980250afe003c5468059004a003c273805b17922c4c5f681df0056108445b405b801e01640158025084208e46b0849b16262fb40bb83f90042027438d405981da0096007802517fd015665c8d17132a18cc13d82d2804b0094029c00f174d00960078053004a00c454680551792077c77982090c7618dc33686b517da0fdc2de89451a2d01565f6855f09ee03bc273842500b2015464a4059842601645ef4055891601540104053801e014c56c8ef30c6e18ac546896b1625014e0078ad900a6003c0578bc880a7003c5f64049801e2ffa012c00f15b1006e210822f0032043c03d40198842075a007c025003609cc0e18019001e000458b4025803215fc000802517e60004024802d0cd62df2024c0011525009600c801b1b46043c0294019803638dc012801b0032225c00c80490036000402d80598abe098411b8e18809301640008b7d175a01245a140598036157c46d8019803200960008adc803300040128059003609cc0e1805b0abe096c1118d0f00f200640c98cfd1a1607d41f2405b815e2c22012c001004a006c03f8be504e6157c28f825b0446027c24e82b5064e04ec02d82131759016e449888d112a162c1898558804b00045f2810d00fe006c0008025015e2e72012c01b00022f942af84e704261c2c319802508161a8a012c22304b6157c273891500490166029801a80ab10dc733813680a7157c12d822303a6293c61380e10a961a4c53586b6809b063c11489f90a29012e273822918c614e428b4035805e070200dc00117e600045e7803500ce156c273804b162e2a4c0508d7b175a12cc11482eb1d42359c34680f5041a006c13f8be506de229a025c03500022f3c5498d7b1b062eb201ac55b00022f3c56e8d93175a00d45f981e7152501260188c30806f04546d1402583fa145c0c28dcc80370a0413b8d110c7e30ca006c3dd031e096419a891f03d203640f784170359000601b801b032e00040068027004a275c4ed804917f2023c05c819f03a90126000800d00d200040068025009600dc2118bc100aa01d42a6843b00b62a6c31a88db197208345ec4025809200dc03f8025015e006c0cb89bf17aa26ec4d880831482045a024c04b006e015403a89b101660a044d386271a21009603f8037015e00dc05a80490dfe006c012810d027a2ee2012c0370dfe009c4b789b1016e235a006c00100fe) (ReplayFast.packedGroup 6 0x1ec044400b8792013c0ef820702920cfc16880130016233a00ac04f009601dc00a80be803708bc0008c810046008419f801f012e006c041804f09aa00e405681df040e220200fc021067e0004640802301422c8c02381030232007a011c00102420254010804f004a02b41e48025000204840108095015a0344011402599020002010c4ed01ba09042108150802b358c3254001800200ca002c21f01da01741864001817603d402780bb005200fc00a8087015211c40948001005a02ac26f8005004202b4219806307de355c02d822101f2196430f8c4b01d206142088cd680430054000802d0156013c0438471009202ea00ac0bb000a043c00a8005000200b403f80ad0156013c2ec8039198e06d4089818f044e1044447806e802b1234087802d04e602741f480a30b8204d406f83e900a615a4696401382120b4445f8073120100060008005802a0312000c005013e000404a80250c82194c009811301e1004e01286450cba190c3158001012a004c027803f047200b406e80d1021229140ec8567024a05840af8489004228e2012c001012a3cb40274013815a013c01680ab000203ac04a4001805613b4117802d0156065c03f80ad049e013c0ef8025010e02a4009811501ba0044000820711fe2e1c4674013805a02ac056804f00da004c100832f01790096056804f03be01fc11784ed005a02ac0cb810f022601b406e80110026000410380248023365c5058098800b00e404f8015018a00b403f800500220372002cc55007600b403f833f00b20274002405998aa01fc0524053891a15a44b2403787d20322015c09d006d007e6d38421045e13b445d8a0b1b2e146a008c23f18aa369c01d84ed199e0bac008837305321bea00ac02b00a6007c320863500b2005405c40599b6a007e029801f00d61c8c02c405380a600ac04a4053815e297c02940af80fe02bc05d406b805602d404a405d84ae3cf2015c01f005e00ac05d806b0802027a015c01f009e00ac05d86410c6a3a1c02f80dc805710d40168499190602dc056401f805a02aa00ec01d003d008e21080df09da008c1178039040e077c02e86290c5e19a4342802b050e0614366402b8056077c0d48d5b051d02f604384f5009d00b600780bb013e00b407a8401014d00b607a804f014e00b401f80bd07de031404380a908e213c412d82211a7e03e44dc40bd817a031207ac04f005a19ac04a40f19b82021a008c2eb18c6063c008800589da08a41758c63031e36a41da800481df13b41178b57077d00360aa800c81db064c6cf409988420262035c0d901b602b4035809e81d70344015803f03be3622036c5d91b4a027a000c00100d901e6000807881cb000450340e38002303a070c0011411037e0008a0081bb00045f240db800227fa06cc00113f5035e0008a02819b00045d740cb80023002063c00116fd03160008adc818700044fe40c180022fd205dc00117e502e60008b6e816300044ea40ab80023032050c00116bd02560008b7c811f00045a2408b80022d1a044c0011651021e0008b42810b000459d407780022cba038c001180501660008a8a80ab00045ff405380022f1a027c001152501360008b9c809700045c6404780022d4a01cc001175900ce0008b16804b36a4467401186e600440db402187b2095c15840018002023a002c0871b2900060658039006600fc2148021004a10f43678c2f1cee091404281df009600040028ad9008e10a4045404b807e10a4016809500a9011e6698ba6806700e40108273008200140538b1c804b09cc2a6804c800b011c031804f000a014c01983ef00b210fc03b8902800b011c0278053004209cc0208033004a012c087807114ce06742a982730a3e083c00283110986126c2e7848d036a197c7218a4a80ef1b5436786fd185e0222025c04f008e014c01983ef0096291a023c04f04e60084020804680a700840198a96808f28ec019c021007209cc02080aa804b00840278025145200840278273004a01042a98427006628ec127804700422a5a023cea30c7618cc34286fd185e014c4978046804b09cc020802d02463a2c368863515423a8c58d4021819600e403b80a10002003c60384270aa6009424d87c11d161b4c315802100023a7c5d340a1814200040078c06814300e403b80a1015700040918b128143000400788b50242025c60384270aa6009424d80838842079203bc077010502662768976811702845d940778072022c000800f00ee02545894077800200b403b8c06811700e4000800f180e019c000802d1d1601dc368820d041218d469780f917be022c1b284b70266041c5a84095805a10a404a8e6d010a1b3c13a867a812b09dc14088e31905014e2d385a90a69013e0658039815602e4640804f0172023c01c8001162500e601f80990072003c0294039813a00fc0168039012a08c4133871b07f2126c2b181f107c63a5415987b5048a22442808e1c807302740008c490d6202c407c810f0071026605d89f7013102ee007803f018e008421484a518922c8435886b5185e1b4c07240b1885200b435a86b30da629740be404f8172023c05d8b1d01822c6c0278aef016205da060cb1d009e2bbc0bb849b039215ec57b404f813a013c01b8b1a809f0fbc0e484df1e462bdc367804f02c62b9205dc08f007e02e405d80c301b2))) (q (q (ReplayFast.packedGroup 4 0x360998000800b18ec6c586368007000400d8a7f0002006c00a807d00020014001800d0035005600080050006006c2b3800d81c2003406640058002000c00d80050122038a002c0010006006c00a80050122023a002c00100323374001802107e2013c238800501ba084c0828061003e035c07280c100d209643858a190c66164c24f86bb08de13940328ea51c8214ac22b86cb0e1e15a42d98904800b000400d80910002006c1ee809b04e6070c0708259033207b40fa8c9f0126023420b805100090086000800300360244065400380060fc402a40038006000400d801908020134058800c8007006400a82170006021403884df01cd000e00c8217002a000c26f80e7010d000e0008019002a000c31b8633009e01140138061011602a4330846f0c360cbc26e81851b85007e00080910037000400d801f018e003c01e401f8002006c01e80010032005400d8b231c6e011c10b80d28037006c00a80868037013c00c80fd004e372200cc0250189005e00580c4802b0064007801700290066012809f018a010c05d4017800209cc0e1809b026600dc04080531ad6005a00ac00101560a9402a401384920774145400989360022008c56501e5002e0118021067e00041178c810e3e004400d801500160064041829101dd002e1e4804f0016) (ReplayFast.packedGroup 3 0x25400a8003041a084406e805f013d000e0018015009e123403383c1001a32e431b862b001e017c2b280111ada18544ab8d6b05ea178c3da805500260a14688401380f2037406f80c300ea046c0ca821b0039003e0278015197218dc315863b0dfa1a143798633015610c401780db01b201841e08019013e004c26f8c39123616342e786110bd614cc29782790736123c02a83f1130e0114272846d00ae1b2c18b80cf0cc9003608f800d0e12021a003c10d0afa18dc326862b0c7619b4168800712f9000600080ba8007003c0014005804e082400280308007000c0534019800602ca000c0010006010200ac0030159)) (q (ReplayFast.packedGroup 2 0x400580c5000600e41048005000e0372002c00b018a000c01c8565002a179c116805f0a2a002404a40038006002c00a81410452035417580dd00f2173c197820d06c600d2001c00100160314000800b001a000c00a83c901ba013c06881410072077c09f8004801b000c08380c48007000c00b80008007) (ReplayFast.packedGroup 0 0x4f002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24215 : (runProg 6 (evenMask 217) (s24215,get4 s24215 0) p24215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3962 := (m.poolC true [59] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h38 h46 h47 h74 h85 h100 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s24215 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4460 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R (R Z6608 u46 46) u104 104) u110 110),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R Z1789 u36 36),(R (R Z7773 u99 99) u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u128 Z3299 128)⟩,⟨⟨(R Z322 u8 8),(R Z4784 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1214,(R (R (R Z6839 u68 68) u98 98) u99 99),Z1214,Z1214⟩,(R u47 Z2392 47),Z3546⟩,⟨⟨(R u10 Z676 10),Z5432,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1385 91),(R Z7118 u98 98),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2766,Z3829⟩,⟨⟨Z827,(R (R Z6272 u46 46) u110 110),Z827,Z827⟩,⟨Z1539,(R (R Z7476 u46 46) u110 110),Z1539,Z1539⟩,(R u121 Z2945 121),Z4140⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4536,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1124 85),(R Z6719 u68 68),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u101 Z1941 101),Z3337⟩,⟨⟨(R (R Z402 u68 68) u104 104),(R (R Z4835 u8 8) u124 124),(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨Z1238,(R (R Z6895 u46 46) u110 110),Z1238,Z1238⟩,Z2558,Z3599⟩,⟨⟨Z726,(R Z5985 u68 68),Z726,Z726⟩,⟨(R u91 Z1421 91),(R Z7297 u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2807,Z3874⟩,⟨⟨Z896,(R Z6366 u99 99),Z896,Z896⟩,⟨(R u27 Z1564 27),(R Z7528 u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u121 Z2982 121),Z4228⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4660,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1141,(R Z6764 u68 68),Z1141,Z1141⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),Z3384⟩,⟨⟨(R u27 Z518 27),Z5123,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6957,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R Z2616 u52 52),Z3651⟩,⟨⟨(R Z773 u111 111),Z6041,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1501,(R Z7368 u99 99),Z1501,Z1501⟩,Z2853,(R Z4004 u8 8)⟩,⟨⟨Z935,Z6488,Z935,Z935⟩,⟨Z1606,(R (R (R Z7646 u46 46) u98 98) u110 110),Z1606,Z1606⟩,(R u57 Z3117 57),(R Z4301 u124 124)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4724 u124 124),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1184,(R (R Z6796 u68 68) u98 98),Z1184,Z1184⟩,(R u108 (R u100 Z2254 100) 108),Z3477⟩,⟨⟨Z639,Z5348,Z639,Z639⟩,⟨(R Z1358 u74 74),(R (R Z7024 u46 46) u110 110),(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R u37 Z2708 37),Z3780⟩,⟨⟨(R Z799 u8 8),(R (R Z6080 u46 46) u110 110),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1521,(R (R Z7428 u46 46) u110 110),Z1521,Z1521⟩,(R u128 (R u116 Z2890 116) 128),Z4068⟩,⟨⟨Z1003,(R Z6560 u98 98),Z1003,Z1003⟩,⟨(R u128 Z1648 128),(R Z7702 u99 99),(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u128 Z3188 128),Z4368⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4480,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1107,(R Z6620 u104 104),Z1107,Z1107⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7794 u99 99),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u128 Z3306 128)⟩,⟨⟨Z334,(R Z4788 u8 8),Z334,Z334⟩,⟨Z1223,(R (R Z6846 u68 68) u98 98),Z1223,Z1223⟩,Z2435,Z3563⟩,⟨⟨(R u10 Z683 10),Z5894,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1390 91),(R (R Z7129 u98 98) u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2777 u38 38),Z3839⟩,⟨⟨(R u1 Z840 1),Z6305,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1544,(R Z7502 u98 98),Z1544,Z1544⟩,(R u57 Z2949 57),Z4160⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4552,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u85 Z1128 85),(R (R (R Z6725 u46 46) u68 68) u110 110),(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R u37 Z1962 37),Z3352⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4857 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1243,Z6934,Z1243,Z1243⟩,(R Z2565 u52 52),Z3614⟩,⟨⟨(R u47 Z739 47),(R (R Z5990 u68 68) u98 98),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u91 Z1426 91),(R Z7312 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2815,Z3881⟩,⟨⟨Z906,(R (R Z6377 u46 46) u110 110),Z906,Z906⟩,⟨(R u27 Z1571 27),(R Z7536 u99 99),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u57 (R u27 Z3014 27) 57),Z4252⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4676,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1155,(R Z6776 u68 68),Z1155,Z1155⟩,Z2112,Z3390⟩,⟨⟨(R u91 Z557 91),Z5195,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6979,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R Z2646 u99 99),Z3666⟩,⟨⟨Z777,Z6046,Z777,Z777⟩,⟨Z1505,(R (R Z7385 u46 46) u110 110),Z1505,Z1505⟩,Z2857,(R Z4024 u8 8)⟩,⟨⟨(R u27 Z947 27),(R (R Z6512 u46 46) u110 110),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1620,(R (R (R Z7654 u46 46) u99 99) u110 110),Z1620,Z1620⟩,(R u121 Z3144 121),Z4312⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4734 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1189 85),(R Z6803 u68 68),(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u108 (R u100 Z2267 100) 108),Z3489⟩,⟨⟨Z644,Z5352,Z644,Z644⟩,⟨(R u27 Z1365 27),(R Z7072 u98 98),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u101 Z2732 101),Z3789⟩,⟨⟨Z806,Z6106,Z806,Z806⟩,⟨Z1527,(R (R Z7438 u46 46) u110 110),Z1527,Z1527⟩,(R u128 (R u116 Z2903 116) 128),Z4088⟩,⟨⟨Z1016,(R (R Z6570 u99 99) u104 104),Z1016,Z1016⟩,⟨(R u128 Z1652 128),(R (R Z7721 u46 46) u110 110),(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R Z3209 u110 110),Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4496,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1111,(R (R Z6664 u46 46) u110 110),Z1111,Z1111⟩,⟨(R u101 Z1892 101),(R (R Z7840 u46 46) u110 110),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R Z349 u69 69),(R Z4807 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1228,(R (R Z6854 u68 68) u99 99),Z1228,Z1228⟩,(R u57 Z2493 57),Z3572⟩,⟨⟨Z700,(R Z5958 u68 68),Z700,Z700⟩,⟨(R u27 Z1396 27),(R (R Z7137 u99 99) u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2797,Z3860⟩,⟨⟨(R u65 Z866 65),(R (R Z6328 u46 46) u110 110),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1548,Z7509,Z1548,Z1548⟩,(R u57 Z2953 57),Z4176⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4616,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1133,(R Z6734 u68 68),Z1133,Z1133⟩,(R u47 (R u37 Z1972 37) 47),Z3359⟩,⟨⟨(R u10 Z463 10),Z4937,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1249,(R (R Z6940 u46 46) u110 110),Z1249,Z1249⟩,(R u116 Z2578 116),Z3632⟩,⟨⟨Z751,(R (R (R Z6006 u46 46) u68 68) u110 110),Z751,Z751⟩,⟨(R Z1469 u21 21),(R (R Z7337 u46 46) u110 110),(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2829,Z3966⟩,⟨⟨Z922,Z6393,Z922,Z922⟩,⟨(R u91 Z1585 91),(R (R Z7554 u46 46) u110 110),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 (R u91 Z3041 91) 121),Z4268⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4692,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,(R (R Z6783 u68 68) u98 98),Z1167,Z1167⟩,(R (R Z2138 u44 44) u46 46),Z3441⟩,⟨⟨(R u10 Z576 10),Z5316,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u10 Z1324 10),(R (R Z6993 u98 98) u104 104),(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R u116 (R u100 Z2683 100) 116),Z3690⟩,⟨⟨Z783,(R Z6062 u98 98),Z783,Z783⟩,⟨Z1510,(R Z7402 u99 99),Z1510,Z1510⟩,Z2863,(R Z4036 u8 8)⟩,⟨⟨(R u91 Z971 91),(R (R Z6534 u98 98) u99 99),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1630 u64 64),(R Z7664 u104 104),(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z3167,Z4328⟩⟩,⟨⟨⟨Z285,(R Z4744 u8 8),Z285,Z285⟩,⟨Z1199,(R (R Z6820 u68 68) u99 99),Z1199,Z1199⟩,(R u47 (R u37 Z2291 37) 47),Z3509⟩,⟨⟨(R Z666 u69 69),(R Z5370 u124 124),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1377 27),Z7079,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u101 (R u85 Z2742 85) 101),Z3813⟩,⟨⟨Z815,(R Z6134 u99 99),Z815,Z815⟩,⟨Z1531,(R (R (R Z7447 u46 46) u98 98) u110 110),Z1531,Z1531⟩,(R u57 Z2926 57),Z4108⟩,⟨⟨(R u116 Z1028 116),(R Z6589 u99 99),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7739 u98 98) u99 99),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z3233 u64 64),Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4512,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1115,Z6704,Z1115,Z1115⟩,(R u101 Z1898 101),Z3319⟩,⟨⟨Z382,(R Z4812 u8 8),Z382,Z382⟩,⟨Z1233,(R (R (R Z6872 u46 46) u68 68) u110 110),Z1233,Z1233⟩,Z2537,Z3579⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z5971 u68 68),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u27 Z1401 27),(R Z7150 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2803,Z3864⟩,⟨⟨Z884,Z6358,Z884,Z884⟩,⟨(R u27 Z1554 27),Z7519,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2978 121),Z4196⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4640 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1137,(R (R Z6740 u68 68) u104 104),Z1137,Z1137⟩,(R (R Z2032 u36 36) u38 38),Z3376⟩,⟨⟨(R u10 Z475 10),Z5086,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1253,(R Z6950 u99 99),Z1253,Z1253⟩,(R Z2592 u98 98),Z3641⟩,⟨⟨Z758,(R Z6020 u68 68),Z758,Z758⟩,⟨(R u85 Z1482 85),(R (R (R Z7356 u46 46) u98 98) u110 110),(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2842,(R Z3988 u8 8)⟩,⟨⟨Z931,(R Z6458 u99 99),Z931,Z931⟩,⟨(R u91 Z1592 91),(R (R Z7637 u46 46) u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z3105,Z4280⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4708,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1177 85),(R Z6790 u68 68),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u47 Z2188 47),Z3449⟩,⟨⟨(R u108 Z598 108),Z5338,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1354 u74 74),(R (R (R Z7003 u46 46) u99 99) u110 110),(R Z1354 u74 74),(R Z1354 u74 74)⟩,(R u116 (R u100 Z2692 100) 116),Z3708⟩,⟨⟨Z790,(R Z6070 u104 104),Z790,Z790⟩,⟨Z1515,Z7409,Z1515,Z1515⟩,(R (R Z2884 u52 52) u64 64),(R Z4048 u8 8)⟩,⟨⟨Z989,(R (R (R Z6546 u46 46) u98 98) u110 110),Z989,Z989⟩,⟨(R u128 Z1641 128),(R (R (R Z7691 u46 46) u98 98) u110 110),(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R (R Z3181 u46 46) u64 64),Z4352⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4757 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1206,(R (R Z6829 u68 68) u98 98),Z1206,Z1206⟩,(R u47 Z2386 47),Z3528⟩,⟨⟨Z671,(R Z5415 u124 124),Z671,Z671⟩,⟨(R u91 Z1381 91),Z7092,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2754,Z3820⟩,⟨⟨Z820,Z6162,Z820,Z820⟩,⟨Z1535,(R Z7458 u99 99),Z1535,Z1535⟩,(R u121 Z2939 121),Z4124⟩,⟨⟨(R u85 Z1070 85),(R Z6595 u99 99),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z7756 u46 46) u98 98) u110 110),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u128 Z3292 128),Z4444⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4464,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z6617 u104 104),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1879 37),(R (R Z7774 u99 99) u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u128 Z3300 128)⟩,⟨⟨(R Z323 u8 8),(R Z4785 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1216,(R (R (R Z6840 u68 68) u98 98) u104 104),Z1216,Z1216⟩,(R u47 Z2395 47),Z3547⟩,⟨⟨(R u10 Z677 10),Z5437,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1387 91),(R Z7119 u99 99),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2768,Z3830⟩,⟨⟨Z829,Z6286,Z829,Z829⟩,⟨Z1540,(R (R Z7477 u46 46) u110 110),Z1540,Z1540⟩,Z2946,Z4144⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4540,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1125 85),(R Z6720 u68 68),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u37 Z1959 37),Z3339⟩,⟨⟨(R Z403 u104 104),(R Z4838 u8 8),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1239,Z6898,Z1239,Z1239⟩,Z2559,Z3602⟩,⟨⟨(R u47 Z728 47),(R Z5986 u68 68),(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u91 Z1422 91),(R (R Z7301 u46 46) u110 110),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2810,Z3875⟩,⟨⟨Z898,(R Z6369 u104 104),Z898,Z898⟩,⟨(R u27 Z1565 27),(R Z7529 u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2998 u124 124),Z4232⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4664 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1147,(R Z6765 u68 68),Z1147,Z1147⟩,(R u57 Z2067 57),Z3385⟩,⟨⟨(R u27 Z522 27),Z5126,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6972 u98 98),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R Z2618 u52 52),Z3661⟩,⟨⟨(R Z774 u111 111),Z6042,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1502,(R (R (R Z7371 u46 46) u104 104) u110 110),Z1502,Z1502⟩,Z2854,(R Z4008 u8 8)⟩,⟨⟨(R u27 Z938 27),(R Z6494 u98 98),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1608,(R Z7649 u98 98),Z1608,Z1608⟩,(R u57 Z3118 57),(R Z4303 u124 124)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4728 u124 124),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1186 85),(R (R Z6797 u68 68) u99 99),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u108 (R u100 Z2258 100) 108),Z3479⟩,⟨⟨Z640,(R Z5349 u124 124),Z640,Z640⟩,⟨(R u27 Z1362 27),(R (R Z7025 u46 46) u110 110),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u37 Z2712 37),Z3783⟩,⟨⟨(R Z801 u8 8),Z6090,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1524,Z7431,Z1524,Z1524⟩,(R u116 Z2892 116),Z4072⟩,⟨⟨Z1006,(R Z6562 u98 98),Z1006,Z1006⟩,⟨Z1649,(R Z7703 u99 99),Z1649,Z1649⟩,(R u128 Z3195 128),Z4372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4484,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1108,(R (R Z6661 u46 46) u110 110),Z1108,Z1108⟩,⟨(R u101 Z1889 101),(R (R (R Z7805 u46 46) u104 104) u110 110),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u128 Z3310 128)⟩,⟨⟨Z336,(R Z4797 u8 8),Z336,Z336⟩,⟨(R Z1224 u8 8),(R (R (R Z6848 u68 68) u99 99) u104 104),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u47 Z2444 47),Z3564⟩,⟨⟨Z685,(R (R Z5930 u46 46) u110 110),Z685,Z685⟩,⟨(R u91 Z1392 91),(R (R (R Z7131 u46 46) u98 98) u110 110),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R Z2779 u38 38),Z3854⟩,⟨⟨(R Z852 u21 21),(R Z6310 u98 98),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1545,(R Z7503 u99 99),Z1545,Z1545⟩,(R u57 Z2950 57),Z4164⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4604,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1129 85),(R Z6728 u68 68),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u47 (R u37 Z1969 37) 47),Z3353⟩,⟨⟨(R u65 Z443 65),(R Z4890 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1244,Z6935,Z1244,Z1244⟩,(R u116 Z2568 116),Z3616⟩,⟨⟨(R u47 Z740 47),(R (R Z5994 u68 68) u99 99),(R u47 Z740 47),(R u47 Z740 47)⟩,⟨(R u91 Z1428 91),(R (R Z7314 u46 46) u110 110),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2819,Z3883⟩,⟨⟨Z907,(R (R Z6378 u46 46) u110 110),Z907,Z907⟩,⟨(R u27 Z1572 27),(R Z7537 u99 99),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u57 (R u27 Z3015 27) 57),Z4256⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4680,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1156,(R Z6779 u68 68),Z1156,Z1156⟩,Z2117,Z3412⟩,⟨⟨Z560,Z5206,Z560,Z560⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6982 u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u116 (R u100 Z2676 100) 116),Z3668⟩,⟨⟨Z778,Z6054,Z778,Z778⟩,⟨Z1506,(R (R Z7386 u46 46) u110 110),Z1506,Z1506⟩,Z2858,(R Z4028 u8 8)⟩,⟨⟨(R u27 Z951 27),Z6522,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1623,(R Z7657 u99 99),Z1623,Z1623⟩,(R u121 Z3150 121),Z4316⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4738 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1190 85),(R Z6804 u68 68),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R (R u108 Z2272 108) u124 124),Z3491⟩,⟨⟨Z647,(R Z5360 u124 124),Z647,Z647⟩,⟨(R u27 Z1368 27),(R Z7073 u99 99),(R u27 Z1368 27),(R u27 Z1368 27)⟩,(R u101 Z2734 101),Z3792⟩,⟨⟨Z808,Z6110,Z808,Z808⟩,⟨Z1528,Z7442,Z1528,Z1528⟩,(R u57 Z2915 57),Z4096⟩,⟨⟨(R u116 Z1019 116),(R (R Z6571 u99 99) u104 104),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1653,(R (R (R Z7733 u98 98) u99 99) u104 104),Z1653,Z1653⟩,Z3211,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4500,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1112,(R (R Z6665 u46 46) u110 110),Z1112,Z1112⟩,(R u101 Z1894 101),(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨(R Z350 u69 69),(R Z4809 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1229,(R (R (R (R Z6857 u46 46) u68 68) u104 104) u110 110),Z1229,Z1229⟩,(R u57 Z2497 57),Z3574⟩,⟨⟨Z705,(R Z5966 u68 68),Z705,Z705⟩,⟨(R u27 Z1398 27),(R (R (R Z7139 u46 46) u99 99) u110 110),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2800,Z3861⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6338,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1549,(R Z7512 u98 98),Z1549,Z1549⟩,(R u57 Z2954 57),(R Z4180 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4620,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1134,(R Z6737 u68 68),Z1134,Z1134⟩,(R u47 (R u37 Z1973 37) 47),Z3372⟩,⟨⟨(R u10 Z466 10),Z5075,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1250,Z6943,Z1250,Z1250⟩,(R u116 Z2580 116),Z3633⟩,⟨⟨Z752,(R (R (R Z6007 u46 46) u68 68) u110 110),Z752,Z752⟩,⟨Z1470,Z7340,Z1470,Z1470⟩,Z2830,(R Z3976 u8 8)⟩,⟨⟨Z924,Z6394,Z924,Z924⟩,⟨(R u91 Z1586 91),(R (R Z7555 u46 46) u110 110),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64),Z4269⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4696,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1170 u21 21),(R (R Z6784 u68 68) u99 99),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R (R (R Z2168 u74 74) u98 98) u110 110),Z3443⟩,⟨⟨(R u10 Z579 10),Z5327,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1329,(R (R (R Z6995 u46 46) u98 98) u110 110),Z1329,Z1329⟩,(R u116 (R u100 Z2685 100) 116),Z3691⟩,⟨⟨Z784,(R Z6064 u98 98),Z784,Z784⟩,⟨Z1511,(R Z7403 u104 104),Z1511,Z1511⟩,Z2869,(R (R Z4040 u8 8) u124 124)⟩,⟨⟨(R u91 Z977 91),(R (R Z6538 u98 98) u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1631 u64 64),(R Z7665 u104 104),(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z3176,Z4336⟩⟩,⟨⟨⟨Z287,(R (R Z4748 u8 8) u124 124),Z287,Z287⟩,⟨Z1201,(R (R (R Z6823 u46 46) u68 68) u110 110),Z1201,Z1201⟩,(R u101 Z2320 101),Z3510⟩,⟨⟨(R Z668 u69 69),Z5371,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1378 91),Z7084,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u101 (R u85 Z2745 85) 101),Z3816⟩,⟨⟨Z817,(R (R Z6145 u46 46) u110 110),Z817,Z817⟩,⟨Z1532,(R Z7450 u98 98),Z1532,Z1532⟩,(R u57 Z2929 57),(R Z4112 u124 124)⟩,⟨⟨(R u116 Z1030 116),(R Z6590 u99 99),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R (R Z7742 u46 46) u98 98) u104 104) u110 110),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u128 Z3239 128),Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4520,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1117 u21 21),(R Z6715 u68 68),(R Z1117 u21 21),(R Z1117 u21 21)⟩,(R u101 Z1899 101),Z3321⟩,⟨⟨Z387,(R (R Z4823 u8 8) u124 124),Z387,Z387⟩,⟨Z1234,(R Z6881 u68 68),Z1234,Z1234⟩,Z2541,Z3589⟩,⟨⟨(R (R Z722 u74 74) u110 110),(R Z5974 u68 68),(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,⟨(R u27 Z1402 27),(R (R Z7160 u46 46) u110 110),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2804,Z3866⟩,⟨⟨Z887,(R Z6361 u98 98),Z887,Z887⟩,⟨(R u27 Z1558 27),(R (R Z7522 u98 98) u99 99),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u121 Z2979 121),Z4204⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4644,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,(R (R (R Z6742 u46 46) u68 68) u110 110),Z1138,Z1138⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3378⟩,⟨⟨(R u10 Z478 10),Z5089,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1254,(R Z6951 u104 104),Z1254,Z1254⟩,Z2594,Z3642⟩,⟨⟨Z761,(R Z6021 u68 68),Z761,Z761⟩,⟨Z1483,(R (R Z7362 u99 99) u104 104),Z1483,Z1483⟩,Z2847,(R Z3992 u8 8)⟩,⟨⟨Z932,(R (R Z6469 u46 46) u110 110),Z932,Z932⟩,⟨(R u91 Z1596 91),Z7640,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u57 Z3106 57),Z4292⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4712 u124 124),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1178 85),(R Z6791 u68 68),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u108 Z2200 108),Z3469⟩,⟨⟨(R u108 Z610 108),Z5340,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1355,(R Z7007 u99 99),Z1355,Z1355⟩,(R (R u116 Z2695 116) u124 124),Z3756⟩,⟨⟨Z793,(R (R Z6077 u46 46) u110 110),Z793,Z793⟩,⟨Z1516,(R Z7424 u98 98),Z1516,Z1516⟩,(R u116 Z2886 116),Z4052⟩,⟨⟨Z992,(R (R (R Z6547 u46 46) u98 98) u110 110),Z992,Z992⟩,⟨(R u128 Z1645 128),(R Z7694 u98 98),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R (R Z3182 u46 46) u64 64),Z4356⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4759 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1208,(R (R (R Z6833 u46 46) u68 68) u110 110),Z1208,Z1208⟩,(R u47 Z2388 47),Z3539⟩,⟨⟨(R u10 Z672 10),(R Z5416 u124 124),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1382 91),Z7093,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2757,Z3823⟩,⟨⟨Z823,Z6237,Z823,Z823⟩,⟨Z1536,(R Z7459 u99 99),Z1536,Z1536⟩,(R u121 Z2941 121),Z4128⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R (R (R Z6605 u46 46) u104 104) u110 110),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1786 u36 36),(R (R (R Z7757 u46 46) u98 98) u110 110),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u128 Z3293 128),Z4448⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4468,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1095,(R Z6618 u104 104),Z1095,Z1095⟩,⟨(R u37 Z1880 37),(R (R (R Z7784 u46 46) u99 99) u110 110),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u128 Z3304 128)⟩,⟨⟨(R Z324 u8 8),(R Z4786 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1219,(R (R (R (R Z6842 u46 46) u68 68) u98 98) u110 110),Z1219,Z1219⟩,(R u47 Z2398 47),Z3550⟩,⟨⟨Z679,(R Z5581 u124 124),Z679,Z679⟩,⟨(R u91 Z1388 91),(R (R Z7122 u46 46) u110 110),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2771,Z3833⟩,⟨⟨Z830,Z6293,Z830,Z830⟩,⟨Z1542,Z7486,Z1542,Z1542⟩,(R u57 Z2947 57),Z4148⟩⟩,⟨⟨⟨Z35,(R Z4544 u124 124),Z35,Z35⟩,⟨(R u85 Z1126 85),(R (R Z6721 u68 68) u98 98),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u47 (R u37 Z1960 37) 47),Z3341⟩,⟨⟨(R (R Z404 u68 68) u104 104),(R Z4853 u8 8),(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨Z1240,(R (R Z6926 u46 46) u110 110),Z1240,Z1240⟩,Z2560,Z3603⟩,⟨⟨(R u47 Z733 47),(R Z5987 u68 68),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u91 Z1423 91),Z7305,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2811,Z3879⟩,⟨⟨Z901,(R Z6370 u104 104),Z901,Z901⟩,⟨(R u27 Z1566 27),(R (R Z7531 u99 99) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u57 (R u27 Z3003 27) 57),Z4240⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4668,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,(R Z6767 u68 68),Z1148,Z1148⟩,(R u57 Z2070 57),Z3386⟩,⟨⟨(R u91 Z544 91),Z5134,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6973 u99 99),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u116 Z2621 116),Z3663⟩,⟨⟨(R Z775 u111 111),Z6043,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1503,(R Z7374 u104 104),Z1503,Z1503⟩,Z2855,(R Z4016 u8 8)⟩,⟨⟨(R u27 Z941 27),(R (R Z6509 u46 46) u110 110),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1614,(R Z7650 u98 98),Z1614,Z1614⟩,(R u121 Z3132 121),(R Z4304 u124 124)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4732,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1187 85),(R (R Z6798 u68 68) u104 104),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u108 (R u100 Z2260 100) 108),Z3483⟩,⟨⟨Z642,Z5350,Z642,Z642⟩,⟨(R u27 Z1363 27),(R (R Z7062 u46 46) u110 110),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u37 Z2714 37),Z3784⟩,⟨⟨(R Z803 u8 8),Z6092,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1525,Z7432,Z1525,Z1525⟩,(R u128 (R u116 Z2896 116) 128),Z4076⟩,⟨⟨(R Z1011 u52 52),(R Z6564 u98 98),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u128 Z1650 128),(R (R (R Z7706 u46 46) u104 104) u110 110),(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u128 Z3197 128),Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4488,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1109,(R (R Z6662 u46 46) u110 110),Z1109,Z1109⟩,⟨(R u101 Z1890 101),(R (R (R Z7806 u46 46) u104 104) u110 110),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨(R Z347 u69 69),(R Z4800 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1225 u8 8),(R (R (R (R Z6850 u46 46) u68 68) u99 99) u110 110),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u128 (R u108 Z2480 108) 128),Z3566⟩,⟨⟨(R u10 Z688 10),(R Z5954 u68 68),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1393 91),(R Z7134 u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2790,Z3858⟩,⟨⟨(R u65 Z859 65),(R Z6318 u104 104),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1546,(R Z7504 u104 104),Z1546,Z1546⟩,(R u57 Z2951 57),Z4168⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4608,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1130 85),(R Z6729 u68 68),(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R u37 Z1970 37),Z3355⟩,⟨⟨(R u65 Z450 65),(R Z4893 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1247,(R Z6936 u98 98),Z1247,Z1247⟩,(R u116 Z2571 116),Z3619⟩,⟨⟨(R u47 Z742 47),(R (R Z5998 u68 68) u104 104),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R Z1446 u124 124),(R Z7334 u99 99),(R Z1446 u124 124),(R Z1446 u124 124)⟩,Z2824,Z3884⟩,⟨⟨Z908,(R (R Z6380 u46 46) u110 110),Z908,Z908⟩,⟨(R u91 Z1580 91),(R (R (R Z7540 u46 46) u104 104) u110 110),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 (R u91 Z3038 91) 121),Z4260⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4684 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1157,(R Z6781 u68 68),Z1157,Z1157⟩,(R u10 Z2126 10),Z3415⟩,⟨⟨Z565,Z5313,Z565,Z565⟩,⟨Z1307,(R (R Z6986 u46 46) u110 110),Z1307,Z1307⟩,(R u116 Z2677 116),Z3670⟩,⟨⟨Z780,Z6056,Z780,Z780⟩,⟨Z1507,Z7399,Z1507,Z1507⟩,Z2859,(R Z4032 u8 8)⟩,⟨⟨(R u27 Z954 27),Z6525,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1628 u64 64),(R Z7658 u99 99),(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z3155,Z4320⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z4739 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1193,(R Z6818 u68 68),Z1193,Z1193⟩,(R u47 (R u37 Z2287 37) 47),Z3495⟩,⟨⟨Z660,Z5361,Z660,Z660⟩,⟨(R u27 Z1371 27),(R Z7074 u104 104),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u101 (R u85 Z2736 85) 101),Z3810⟩,⟨⟨Z811,Z6114,Z811,Z811⟩,⟨Z1529,(R (R Z7444 u98 98) u99 99),Z1529,Z1529⟩,(R u57 Z2923 57),Z4100⟩,⟨⟨(R u116 Z1022 116),(R (R (R Z6577 u46 46) u99 99) u110 110),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1659,(R (R (R (R Z7735 u46 46) u98 98) u99 99) u110 110),Z1659,Z1659⟩,(R u47 Z3225 47),(R Z4412 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4504 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1113,(R (R Z6666 u46 46) u110 110),Z1113,Z1113⟩,(R u101 Z1895 101),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R Z352 u69 69),(R (R Z4810 u8 8) u124 124),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1230,(R (R Z6860 u68 68) u104 104),Z1230,Z1230⟩,(R u57 Z2503 57),Z3575⟩,⟨⟨Z711,(R Z5969 u68 68),Z711,Z711⟩,⟨(R u27 Z1399 27),(R Z7143 u99 99),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2801,Z3862⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6341,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1552,(R Z7513 u99 99),Z1552,Z1552⟩,(R u57 Z2956 57),Z4184⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4624,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1135,(R (R Z6738 u68 68) u98 98),Z1135,Z1135⟩,(R u37 Z1974 37),Z3373⟩,⟨⟨(R u10 Z471 10),Z5076,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1251,Z6944,Z1251,Z1251⟩,(R u116 Z2582 116),Z3635⟩,⟨⟨Z753,(R (R (R Z6008 u46 46) u68 68) u110 110),Z753,Z753⟩,⟨(R u85 Z1475 85),(R (R Z7347 u46 46) u110 110),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2831,(R Z3980 u8 8)⟩,⟨⟨Z927,(R Z6454 u98 98),Z927,Z927⟩,⟨(R u91 Z1590 91),Z7564,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z3076 u44 44) u52 52),Z4271⟩⟩,⟨⟨⟨Z149,(R Z4700 u124 124),Z149,Z149⟩,⟨(R u85 Z1175 85),(R (R Z6785 u68 68) u104 104),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2170,Z3445⟩,⟨⟨Z582,Z5328,Z582,Z582⟩,⟨Z1344,(R Z6998 u98 98),Z1344,Z1344⟩,(R u116 Z2686 116),Z3694⟩,⟨⟨Z787,(R Z6066 u99 99),Z787,Z787⟩,⟨Z1512,(R (R Z7405 u46 46) u110 110),Z1512,Z1512⟩,Z2875,(R Z4044 u8 8)⟩,⟨⟨(R u91 Z980 91),(R (R Z6540 u98 98) u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1632 u64 64),(R (R Z7675 u46 46) u110 110),(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R (R Z3179 u46 46) u64 64),Z4344⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4753 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1202,(R Z6826 u68 68),Z1202,Z1202⟩,(R u101 Z2322 101),Z3512⟩,⟨⟨(R Z669 u69 69),Z5372,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1379 91),(R Z7086 u99 99),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u101 (R u85 Z2746 85) 101),Z3817⟩,⟨⟨Z818,(R (R Z6146 u46 46) u110 110),Z818,Z818⟩,⟨Z1533,(R Z7451 u98 98),Z1533,Z1533⟩,(R u121 Z2931 121),Z4116⟩,⟨⟨(R u116 Z1033 116),(R Z6593 u99 99),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7745 u98 98) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u128 Z3246 128),Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4528,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1122 85),(R Z6716 u68 68),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u101 Z1901 101),Z3322⟩,⟨⟨Z393,(R Z4824 u8 8),Z393,Z393⟩,⟨Z1235,Z6886,Z1235,Z1235⟩,Z2547,Z3593⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R Z5981 u68 68),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u27 Z1403 27),(R (R Z7161 u46 46) u110 110),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2805,Z3868⟩,⟨⟨Z890,(R Z6362 u98 98),Z890,Z890⟩,⟨(R u27 Z1559 27),(R (R Z7523 u98 98) u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u121 Z2980 121),Z4208⟩⟩,⟨⟨⟨Z88,Z4648,Z88,Z88⟩,⟨Z1139,(R Z6745 u68 68),Z1139,Z1139⟩,(R (R (R Z2034 u8 8) u36 36) u38 38),Z3380⟩,⟨⟨(R u10 Z480 10),Z5102,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6953 u46 46) u110 110),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2606,Z3644⟩,⟨⟨Z764,(R Z6022 u68 68),Z764,Z764⟩,⟨Z1496,(R (R (R Z7364 u46 46) u99 99) u110 110),Z1496,Z1496⟩,Z2850,(R Z3996 u8 8)⟩,⟨⟨Z933,(R (R Z6470 u46 46) u110 110),Z933,Z933⟩,⟨(R u91 Z1597 91),(R (R Z7643 u98 98) u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u57 Z3111 57),Z4296⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4716,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1180,(R Z6794 u68 68),Z1180,Z1180⟩,(R (R Z2222 u99 99) u111 111),Z3472⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z5341,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R Z1356 u74 74),(R (R (R Z7010 u46 46) u104 104) u110 110),(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2700,Z3775⟩,⟨⟨Z796,(R (R Z6078 u46 46) u110 110),Z796,Z796⟩,⟨Z1518,(R Z7425 u99 99),Z1518,Z1518⟩,(R u128 Z2887 128),Z4060⟩,⟨⟨Z995,(R (R (R Z6548 u46 46) u98 98) u110 110),Z995,Z995⟩,⟨Z1646,(R Z7695 u98 98),Z1646,Z1646⟩,(R (R Z3184 u46 46) u64 64),(R Z4360 u124 124)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4764 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1210,(R Z6836 u68 68),Z1210,Z1210⟩,(R u47 Z2389 47),Z3543⟩,⟨⟨Z673,Z5417,Z673,Z673⟩,⟨(R u91 Z1383 91),(R (R Z7112 u46 46) u110 110),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2760,Z3824⟩,⟨⟨Z825,(R Z6258 u99 99),Z825,Z825⟩,⟨Z1537,(R (R (R Z7462 u46 46) u104 104) u110 110),Z1537,Z1537⟩,(R u121 Z2943 121),Z4132⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R (R (R Z6606 u46 46) u104 104) u110 110),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z1787 u36 36),(R Z7766 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u128 Z3294 128),Z4452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4472,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1106,(R Z6619 u104 104),Z1106,Z1106⟩,⟨(R u37 Z1881 37),(R (R (R Z7785 u46 46) u99 99) u110 110),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u128 Z3305 128)⟩,⟨⟨Z332,(R Z4787 u8 8),Z332,Z332⟩,⟨(R Z1222 u8 8),(R (R Z6845 u68 68) u98 98),(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u47 Z2401 47),Z3551⟩,⟨⟨(R u10 Z682 10),(R Z5829 u124 124),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1389 91),(R (R Z7128 u98 98) u99 99),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2776 u38 38),Z3835⟩,⟨⟨(R u1 Z833 1),Z6294,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1543,Z7501,Z1543,Z1543⟩,(R u57 Z2948 57),Z4156⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4548,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1127 85),(R (R Z6722 u68 68) u99 99),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u37 Z1961 37),Z3351⟩,⟨⟨(R (R Z405 u68 68) u104 104),(R Z4855 u8 8),(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨Z1241,Z6932,Z1241,Z1241⟩,(R Z2563 u52 52),Z3613⟩,⟨⟨Z738,(R (R Z5989 u68 68) u98 98),Z738,Z738⟩,⟨(R u91 Z1425 91),(R Z7311 u99 99),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2813,Z3880⟩,⟨⟨Z904,(R Z6371 u104 104),Z904,Z904⟩,⟨(R u27 Z1570 27),(R (R (R Z7533 u46 46) u99 99) u110 110),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u57 (R u27 Z3012 27) 57),Z4248⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4672,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1154,(R (R (R Z6773 u46 46) u68 68) u110 110),Z1154,Z1154⟩,(R u121 Z2109 121),Z3388⟩,⟨⟨(R u91 Z548 91),Z5144,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6976 u46 46) u110 110),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u116 Z2627 116),Z3665⟩,⟨⟨(R Z776 u111 111),Z6044,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1504,(R Z7375 u104 104),Z1504,Z1504⟩,Z2856,(R Z4020 u8 8)⟩,⟨⟨(R u27 Z945 27),(R (R Z6510 u46 46) u110 110),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1617,(R (R Z7652 u99 99) u104 104),Z1617,Z1617⟩,(R u121 Z3138 121),Z4308⟩⟩,⟨⟨⟨Z247,(R Z4733 u8 8),Z247,Z247⟩,⟨(R u85 Z1188 85),(R (R (R Z6800 u46 46) u68 68) u110 110),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u108 (R u100 Z2264 100) 108),Z3486⟩,⟨⟨Z643,Z5351,Z643,Z643⟩,⟨(R u27 Z1364 27),Z7071,(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u101 Z2729 101),Z3786⟩,⟨⟨Z805,Z6094,Z805,Z805⟩,⟨Z1526,(R Z7434 u98 98),Z1526,Z1526⟩,(R u116 Z2898 116),Z4080⟩,⟨⟨(R Z1014 u52 52),(R (R Z6569 u99 99) u104 104),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u128 Z1651 128),(R (R Z7720 u46 46) u110 110),(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u128 Z3199 128),Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4492,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1110,(R (R Z6663 u46 46) u110 110),Z1110,Z1110⟩,⟨(R u101 Z1891 101),(R Z7815 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨(R Z348 u69 69),(R Z4802 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1227 u8 8),(R (R Z6853 u68 68) u99 99),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u57 Z2490 57),Z3570⟩,⟨⟨Z699,(R Z5956 u68 68),Z699,Z699⟩,⟨(R u27 Z1395 27),(R Z7135 u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2794,Z3859⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z6326 u46 46) u110 110),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1547,(R (R Z7506 u46 46) u110 110),Z1547,Z1547⟩,(R u57 Z2952 57),Z4172⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z4612 u124 124),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u85 Z1131 85),(R Z6733 u68 68),(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u37 Z1971 37),Z3357⟩,⟨⟨(R u10 Z460 10),(R (R Z4901 u8 8) u124 124),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1248,(R Z6937 u99 99),Z1248,Z1248⟩,Z2574,Z3620⟩,⟨⟨(R u47 Z744 47),(R (R (R Z6005 u46 46) u68 68) u110 110),(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1447,(R Z7335 u104 104),Z1447,Z1447⟩,Z2827,(R Z3962 u124 124)⟩,⟨⟨Z920,Z6390,Z920,Z920⟩,⟨(R u91 Z1584 91),(R Z7543 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 (R u91 Z3040 91) 121),Z4264⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4688,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1158,(R Z6782 u68 68),Z1158,Z1158⟩,(R u10 Z2137 10),Z3437⟩,⟨⟨(R u10 Z567 10),Z5314,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u10 Z1319 10),(R (R Z6992 u98 98) u99 99),(R u10 Z1319 10),(R u10 Z1319 10)⟩,(R u116 (R u100 Z2679 100) 116),Z3689⟩,⟨⟨Z781,Z6058,Z781,Z781⟩,⟨Z1509,Z7400,Z1509,Z1509⟩,Z2862,(R Z4033 u8 8)⟩,⟨⟨(R u91 Z967 91),Z6526,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1629 u64 64),(R (R (R Z7661 u46 46) u104 104) u110 110),(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z3158,Z4324⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4742 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1194,(R (R Z6819 u68 68) u98 98),Z1194,Z1194⟩,(R u47 (R u37 Z2290 37) 47),Z3508⟩,⟨⟨(R Z665 u69 69),Z5362,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1372 27),(R (R Z7076 u46 46) u110 110),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u101 Z2738 101),Z3811⟩,⟨⟨Z814,Z6126,Z814,Z814⟩,⟨Z1530,(R (R Z7445 u98 98) u104 104),Z1530,Z1530⟩,(R u57 Z2924 57),Z4104⟩,⟨⟨Z1026,(R (R (R Z6578 u46 46) u99 99) u110 110),Z1026,Z1026⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7738 u98 98) u99 99),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u47 Z3231 47),Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4508,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,(R (R Z6668 u46 46) u110 110),Z1114,Z1114⟩,(R u101 Z1896 101),Z3317⟩,⟨⟨Z381,(R Z4811 u8 8),Z381,Z381⟩,⟨Z1232,(R (R (R Z6871 u46 46) u68 68) u110 110),Z1232,Z1232⟩,(R u121 Z2529 121),Z3577⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z5970 u68 68),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u27 Z1400 27),(R (R (R Z7146 u46 46) u104 104) u110 110),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2802,Z3863⟩,⟨⟨Z883,Z6343,Z883,Z883⟩,⟨Z1553,(R (R Z7516 u46 46) u110 110),Z1553,Z1553⟩,(R u121 Z2977 121),Z4188⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4636,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1136,(R (R Z6739 u68 68) u99 99),Z1136,Z1136⟩,(R u101 Z2000 101),Z3375⟩,⟨⟨(R u10 Z472 10),Z5077,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1252,(R Z6949 u98 98),Z1252,Z1252⟩,Z2585,Z3639⟩,⟨⟨Z755,(R Z6018 u68 68),Z755,Z755⟩,⟨(R u85 Z1481 85),(R (R Z7354 u98 98) u104 104),(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2841,(R Z3984 u8 8)⟩,⟨⟨Z930,(R Z6456 u98 98),Z930,Z930⟩,⟨(R u91 Z1591 91),(R Z7634 u99 99),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64),Z4272⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4704,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1176 85),(R (R (R Z6787 u46 46) u68 68) u110 110),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u47 Z2181 47),Z3446⟩,⟨⟨(R Z590 u44 44),Z5329,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1351,(R Z6999 u98 98),Z1351,Z1351⟩,(R u116 (R u100 Z2689 100) 116),Z3696⟩,⟨⟨Z789,(R Z6068 u99 99),Z789,Z789⟩,⟨Z1513,Z7408,Z1513,Z1513⟩,(R (R Z2881 u52 52) u64 64),(R Z4045 u8 8)⟩,⟨⟨Z985,(R (R (R Z6545 u46 46) u98 98) u110 110),Z985,Z985⟩,⟨Z1640,(R (R Z7676 u46 46) u110 110),Z1640,Z1640⟩,(R Z3180 u64 64),Z4348⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4755 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1205,(R Z6827 u68 68),Z1205,Z1205⟩,(R u47 Z2383 47),Z3515⟩,⟨⟨(R Z670 u69 69),Z5401,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1380 91),(R (R Z7089 u46 46) u110 110),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2753,Z3818⟩,⟨⟨Z819,Z6158,Z819,Z819⟩,⟨Z1534,(R (R (R Z7455 u46 46) u99 99) u110 110),Z1534,Z1534⟩,(R u121 Z2934 121),Z4120⟩,⟨⟨(R Z1036 u68 68),(R Z6594 u99 99),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7746 u98 98) u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R Z3263 u111 111),Z4436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4532,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1123 85),(R Z6717 u68 68),(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u101 (R Z1904 u69 69) 101),Z3327⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4827 u8 8),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1237,(R Z6891 u98 98),Z1237,Z1237⟩,Z2551,Z3596⟩,⟨⟨Z724,(R Z5983 u68 68),Z724,Z724⟩,⟨(R u27 Z1404 27),Z7293,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2806,Z3873⟩,⟨⟨Z894,(R Z6364 u98 98),Z894,Z894⟩,⟨(R u27 Z1560 27),(R (R (R Z7525 u46 46) u98 98) u110 110),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2981 121),Z4224⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4656,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,(R Z6746 u68 68),Z1140,Z1140⟩,(R (R Z2035 u8 8) u38 38),Z3382⟩,⟨⟨(R u10 Z481 10),Z5116,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6956,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2613,Z3645⟩,⟨⟨(R Z772 u111 111),Z6030,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1500,(R Z7367 u99 99),Z1500,Z1500⟩,Z2852,(R Z4000 u8 8)⟩,⟨⟨Z934,(R (R Z6471 u46 46) u110 110),Z934,Z934⟩,⟨(R u91 Z1598 91),(R (R Z7644 u98 98) u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u57 Z3112 57),Z4300⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4720,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1182,(R Z6795 u68 68),Z1182,Z1182⟩,(R u108 (R u100 Z2251 100) 108),Z3475⟩,⟨⟨Z618,Z5345,Z618,Z618⟩,⟨(R Z1357 u74 74),(R Z7013 u104 104),(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R u37 Z2703 37),Z3776⟩,⟨⟨(R Z798 u8 8),(R (R Z6079 u46 46) u110 110),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1519,(R Z7426 u104 104),Z1519,Z1519⟩,Z2889,Z4064⟩,⟨⟨Z1001,(R Z6558 u98 98),Z1001,Z1001⟩,⟨(R u128 Z1647 128),(R (R (R Z7699 u46 46) u99 99) u110 110),(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u128 Z3186 128),Z4364⟩⟩,⟨⟨⟨Z300,(R Z4783 u8 8),Z300,Z300⟩,⟨Z1212,(R Z6837 u68 68),Z1212,Z1212⟩,(R u47 Z2391 47),Z3545⟩,⟨⟨Z674,Z5418,Z674,Z674⟩,⟨(R u91 Z1384 91),Z7115,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2764,Z3828⟩,⟨⟨Z826,(R (R Z6270 u46 46) u110 110),Z826,Z826⟩,⟨Z1538,(R Z7465 u104 104),Z1538,Z1538⟩,(R u121 Z2944 121),Z4136⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R (R (R Z6607 u46 46) u104 104) u110 110),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1788 u36 36),(R (R (R (R Z7770 u46 46) u99 99) u104 104) u110 110),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u128 Z3298 128),Z4456⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24215 ok24215)
