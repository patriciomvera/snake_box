import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s29952 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 57349) (lf 57349)) (node (lf 31339370061861) (lf 864783493874843688) (lf 31339370061861) (lf 31339370061861)) (node (lf 1859779) (lf 1112518862949941308) (lf 1859779) (lf 1859779)) (node (lf 9298240007368015970476) (lf 738675009874329626) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 92368171745412) (lf 13087014936) (lf 92368171745412) (lf 92368171745412)) (node (lf 12819243183) (lf 1135023662652096584) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 630578723212591112) (lf 16040714439) (lf 16040714439)) (node (lf 8121131061) (lf 8781650068370359042084) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838675991) (lf 125357412614216) (lf 5838675991) (lf 5838675991)) (node (lf 319511) (lf 1071955126732570632) (lf 319511) (lf 319511)) (node (lf 16846151899) (lf 1071931486695702536) (lf 16846151899) (lf 16846151899)) (node (lf 70927023726687) (lf 8781650085962545086532) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 14966579351) (lf 1116998270368809024) (lf 14966579351) (lf 14966579351)) (node (lf 95507501207548606221221916) (lf 846761396367941658) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15906676901) (lf 1062926486464200716) (lf 15906676901) (lf 15906676901)) (lf 3244315))) (node (node (node (lf 1335431) (lf 3277151) (lf 1335431) (lf 1335431)) (node (lf 101716705222793) (lf 6862999537914772619308) (lf 101716705222793) (lf 101716705222793)) (node (lf 98531217821732469624815622) (lf 1071964470836232243) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203907735787) (lf 8117450182627737239578) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 918828892453732493) (lf 1135014319085289502) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 62125695688745) (lf 1144040757645852768) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134419) (lf 7305604282303086018568) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040562678857908) (lf 8781532981377116962864) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 32437673631771) (lf 1144031966183538774) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361316282518) (lf 1112497969007476748) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441861204) (lf 8117261023746805940236) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70927023808577) (lf 8781650099156684619868) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 12886196368) (lf 1144039659342381156) (lf 12886196368) (lf 12886196368)) (node (lf 106115557138605) (lf 891811143516471332) (lf 106115557138605) (lf 106115557138605)) (node (lf 15503777959) (lf 8117306060842591354894) (lf 15503777959) (lf 15503777959)) (lf 3309863))) (node (node (node (lf 13221568645) (lf 3309933) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350157) (lf 95663954657326) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679555) (lf 1112518865097424988) (lf 1679555) (lf 1679555)) (node (lf 70926084186161) (lf 999883788262293530) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 927837191354310790) (lf 1080971124496269356) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 132504104607917) (lf 806222407751811080) (lf 132504104607917) (lf 132504104607917)) (node (lf 1745093) (lf 8117360100739585015816) (lf 1745093) (lf 1745093)) (node (lf 8389615675) (lf 1071953476928258096) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569869) (lf 1135043458626453624) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622825) (lf 806234502782550030) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418591) (lf 7305703363693911605260) (lf 69825364418591) (lf 69825364418591)) (lf 116061638510497148122693696)) (node (node (lf 88255274414894044227608610) (lf 6346436651858344083484) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592303) (lf 882803945067020336) (lf 4362592303) (lf 4362592303)) (node (lf 136355549855912) (lf 8191201123528620867598) (lf 136355549855912) (lf 136355549855912)) (lf 3408183))) (node (node (node (lf 10134610055) (lf 3424633) (lf 10134610055) (lf 10134610055)) (node (lf 15906349229) (lf 1135009369001033786) (lf 15906349229) (lf 15906349229)) (node (lf 13758931085) (lf 1071986461673111660) (lf 13758931085) (lf 13758931085)) (node (lf 111830139851395718072385586) (lf 8707709969688055742500) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 107214866743354) (lf 1204243) (lf 1204243)) (node (lf 11363464596172608782372) (lf 891787497708085256) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 2031830) (lf 8781532959386884407304) (lf 2031830) (lf 2031830)) (node (lf 70926889492541) (lf 8707863105269526151228) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12684861581) (lf 1116987275252531244) (lf 12684861581) (lf 12684861581)) (node (lf 35738222026797) (lf 999897533097164814) (lf 35738222026797) (lf 35738222026797)) (node (lf 15504023779) (lf 8707745985290935238668) (lf 15504023779) (lf 15504023779)) (lf 3244301)) (node (node (lf 8412526040113556504708) (lf 963856088607408156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 1071955129416925232) (lf 1581121) (lf 1581121)) (node (lf 1941613) (lf 8707854072781503954958) (lf 1941613) (lf 1941613)) (lf 3178821)))) (node (node (node (node (lf 155655) (lf 3391829) (lf 155655) (lf 155655)) (node (lf 10920724715757726105608) (lf 1026913080728879144) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 11953940559313576148996) (lf 103366106546236) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 69826572574827) (lf 8117360110635189665818) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 122891) (lf 878296495806578716) (lf 122891) (lf 122891)) (node (lf 11745419407) (lf 138546787385416) (lf 11745419407) (lf 11745419407)) (node (lf 16040714383) (lf 6936615357632695353352) (lf 16040714383) (lf 16040714383)) (node (lf 7852564533) (lf 1071946879858491428) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671546503) (lf 138546787188747) (lf 10671546503) (lf 10671546503)) (node (lf 1515687) (lf 98415418540040) (lf 1515687) (lf 1515687)) (node (lf 9224371956933029675162) (lf 6936615359831718608908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140203773386943) (lf 1071964472044535876) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122606218076303) (lf 138548129792072) (lf 122606218076303) (lf 122606218076303)) (node (lf 95509714816837451367415836) (lf 990876586591281178) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 134706081079461) (lf 6936669404126758780942) (lf 134706081079461) (lf 134706081079461)) (lf 3490077))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 6789194545579406164104) (lf 9297996777246626889772) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1035941177349128326) (lf 107764153057348) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203907735727) (lf 882790197950447642) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9961593097067773902854) (lf 107213658587176) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 62126769446953) (lf 1135043453861691488) (lf 62126769446953) (lf 62126769446953)) (node (lf 51132995625029) (lf 693629117995892744) (lf 51132995625029) (lf 51132995625029)) (node (lf 974935) (lf 8707755012281399296048) (lf 974935) (lf 974935))) (node (node (lf 85232590957988797898440714) (lf 136352529055840) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639541) (lf 1112511163147206668) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441811996) (lf 693631317019148300) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889590897) (lf 1071977666184069212) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 10699552943005363372067) (lf 1135043455203901560) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 139101174472877) (lf 1112510065246175268) (lf 139101174472877) (lf 139101174472877)) (node (lf 16711999717) (lf 738668412804562958) (lf 16711999717) (lf 16711999717)) (lf 3522857))) (node (node (node (lf 1351813) (lf 3260783) (lf 1351813) (lf 1351813)) (node (lf 59927477723173) (lf 7084387492795500675124) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794255) (lf 120958292590684) (lf 1794255) (lf 1794255)) (node (lf 16175194289) (lf 6936768495413189017636) (lf 16175194289) (lf 16175194289))) (node (node (lf 9731956873) (lf 107214061240366) (lf 9731956873) (lf 9731956873)) (node (lf 8855301943827497320592) (lf 1112473779482869768) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641470535) (lf 792708309798223880) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114833147) (lf 8707746011679214305340) (lf 17114833147) (lf 17114833147))) (node (node (lf 12684861595) (lf 85771571232796) (lf 12684861595) (lf 12684861595)) (node (lf 94905178124558541550665754) (lf 846754799298174990) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612319) (lf 8781442889593360089100) (lf 140202699612319) (lf 140202699612319)) (lf 3227907)) (node (node (lf 88255274414894044227608580) (lf 774704904257503260) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228243487) (lf 990890336124108848) (lf 4228243487) (lf 4228243487)) (node (lf 7315742819) (lf 7305793436785970806798) (lf 7315742819) (lf 7315742819)) (lf 3522871))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 1035933474257371200) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 130853897240686) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 8117450188125295378468) (lf 2007251) (lf 2007251))) (node (node (lf 1728659) (lf 954870336271843392) (lf 1728659) (lf 1728659)) (node (lf 103916265447589) (lf 990866690986631176) (lf 103916265447589) (lf 103916265447589)) (node (lf 6241869907) (lf 8707754990291166740488) (lf 6241869907) (lf 6241869907)) (node (lf 139105067180253) (lf 1062952874743267388) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 17044242358287) (lf 95667176079406) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860085) (lf 1062927585371848718) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930162520101) (lf 8191246158425383026700) (lf 59930162520101) (lf 59930162520101)) (lf 3162383)) (node (node (lf 6912532515) (lf 1144000075715575836) (lf 6912532515) (lf 6912532515)) (node (lf 12953575613) (lf 96765614153776) (lf 12953575613) (lf 12953575613)) (node (lf 13429788193594314408036) (lf 8781650056275731136526) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293509)))) (node (node (node (node (lf 548883) (lf 3178845) (lf 548883) (lf 548883)) (node (lf 97318121824393) (lf 1144006672785342504) (lf 97318121824393) (lf 97318121824393)) (node (lf 954875284410613892) (lf 990899676335603763) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826438324271) (lf 792718205402873882) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1206988890263601156) (lf 1080971123422527516) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16040452239) (lf 1144046255204073544) (lf 16040452239) (lf 16040452239)) (node (lf 13826097296) (lf 8190993954647226564616) (lf 13826097296) (lf 13826097296)) (node (lf 16712114389) (lf 8191201142220318539824) (lf 16712114389) (lf 16712114389))) (node (node (lf 1261038683667218440) (lf 116561319559252) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1466535) (lf 738667308125552652) (lf 1466535) (lf 1466535)) (node (lf 53332555816989) (lf 8190993956846249820172) (lf 53332555816989) (lf 53332555816989)) (node (lf 1148553160883421374) (lf 990900778263347270) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10671595665) (lf 1144031962760986710) (lf 10671595665) (lf 10671595665)) (node (lf 106115557187741) (lf 1071941381696372762) (lf 106115557187741) (lf 106115557187741)) (node (lf 13208400242012121219110) (lf 8191048001141289992206) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490079))) (node (node (node (lf 2483101701) (lf 3408231) (lf 2483101701) (lf 2483101701)) (node (lf 128654538801314) (lf 1144008871808401452) (lf 128654538801314) (lf 128654538801314)) (node (lf 180324806475844) (lf 1062958375723958342) (lf 180324806475844) (lf 180324806475844)) (node (lf 8855513644349823500462) (lf 8781541976481743814682) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 96216999387271) (lf 1135014319756378152) (lf 96216999387271) (lf 96216999387271)) (node (lf 11216124835161333678120) (lf 9372081032898448162936) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14295916741) (lf 8117306057544056471560) (lf 14295916741) (lf 14295916741)) (node (lf 2023639) (lf 8707854091473201627184) (lf 2023639) (lf 2023639))) (node (node (lf 981871590655615122) (lf 1080989267981631588) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825541145) (lf 1071955127001006092) (lf 3825541145) (lf 3825541145)) (node (lf 1135028616763637916) (lf 7305649320498383061004) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 70926889525313)) (node (node (lf 1368227) (lf 95663954444312) (lf 1368227) (lf 1368227)) (node (lf 139100905906333) (lf 1071955128611618852) (lf 139100905906333) (lf 139100905906333)) (node (lf 16711999657) (lf 8117360104038119899150) (lf 16711999657) (lf 16711999657)) (lf 3309873))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 11879686309) (lf 9298023803242437673012) (lf 11879686309) (lf 11879686309)) (node (lf 1925339) (lf 1071978765091717214) (lf 1925339) (lf 1925339)) (node (lf 16175177905) (lf 8191147092427720228900) (lf 16175177905) (lf 16175177905))) (node (node (lf 9731940489) (lf 107214464090164) (lf 9731940489) (lf 9731940489)) (node (lf 483379) (lf 806241099449761800) (lf 483379) (lf 483379)) (node (lf 14967038151) (lf 8191201120230085984264) (lf 14967038151) (lf 14967038151)) (node (lf 17114816747) (lf 8191246184813662093372) (lf 17114816747) (lf 17114816747))) (node (node (lf 14832345243) (lf 774711504548495400) (lf 14832345243) (lf 14832345243)) (node (lf 12685107355) (lf 882803942785318926) (lf 12685107355) (lf 12685107355)) (node (lf 1144036915530088606) (lf 8117414146134136815628) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3547567)) (node (node (lf 95119098552453) (lf 9297933718055750565916) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575583) (lf 999897535378866224) (lf 12953575583) (lf 12953575583)) (node (lf 13355992209000642732130) (lf 8781532962685419290638) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3506491))) (node (node (node (lf 9740061028098481635332) (lf 3277185) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1433647) (lf 1144019866924875840) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 6493884492663606050824) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 8191246171619522560036) (lf 2023603) (lf 2023603))) (node (node (lf 14295670941) (lf 1035935129564659776) (lf 14295670941) (lf 14295670941)) (node (lf 12685058213) (lf 999873890375589896) (lf 12685058213) (lf 12685058213)) (node (lf 6376087579) (lf 8707854069482969071624) (lf 6376087579) (lf 6376087579)) (node (lf 139104664395965) (lf 8707755023276515573828) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 52231030431759) (lf 1026919680751468596) (lf 52231030431759) (lf 52231030431759)) (node (lf 35738221977645) (lf 98415821193230) (lf 35738221977645) (lf 35738221977645)) (node (lf 13134604257418382426148) (lf 8191345237617185357836) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3293455)) (node (node (lf 15503532199) (lf 9372080982320913285148) (lf 15503532199) (lf 15503532199)) (node (lf 869299194305118384) (lf 891816092325429308) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13429788193594314358828) (lf 1071934785230585870) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3293533) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 9372026945722454507560) (lf 11879653541) (lf 11879653541)) (node (lf 56630687899719) (lf 1062957271447273523) (lf 56630687899719) (lf 56630687899719)) (node (lf 110620845065368920025317422) (lf 8707709964190497603610) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95118293082253) (lf 878307491057238046) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 1135032458745249888) (lf 1450033) (lf 1450033)) (node (lf 16107798672) (lf 6051225685288554807304) (lf 16107798672) (lf 16107798672)) (node (lf 16980549813) (lf 7305793455477668479024) (lf 16980549813) (lf 16980549813))) (node (node (lf 1261038683667218440) (lf 1144030866671910996) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 2023615) (lf 846753703746043916) (lf 2023615) (lf 2023615)) (node (lf 68725987057749) (lf 6051225687487578062860) (lf 68725987057749) (lf 68725987057749)) (node (lf 70927023841377) (lf 8781713137456840015942) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 105563720745104) (lf 138548129792096) (lf 105563720745104) (lf 105563720745104)) (node (lf 139100906021045) (lf 846775147242684452) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504007367) (lf 6493992582353198022670) (lf 15504007367) (lf 15504007367)) (lf 3227941))) (node (node (node (lf 4630814725) (lf 3178861) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 9298185928430976794668) (lf 1417261) (lf 1417261)) (node (lf 876611) (lf 135802974634054) (lf 876611) (lf 876611)) (node (lf 1974385) (lf 8781641055673546145818) (lf 1974385) (lf 1974385))) (node (node (lf 783713206245908614) (lf 878307491996762156) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 132503030849705) (lf 135805658841139) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832804037) (lf 738665114269679624) (lf 14832804037) (lf 14832804037)) (node (lf 16712114361) (lf 8781650074967428808752) (lf 16712114361) (lf 16712114361))) (node (node (lf 1286173) (lf 1135033563021803622) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 693632411363393550) (lf 12416622761) (lf 12416622761)) (node (lf 53332690034719) (lf 8781388846397831544844) (lf 53332690034719) (lf 53332690034719)) (lf 70926620958785)) (node (node (lf 55528357437477) (lf 138546787385368) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401632412) (lf 846773490995847216) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16712081577) (lf 792711608333107214) (lf 16712081577) (lf 16712081577)) (lf 3473717))) (node (node (node (lf 9597689991) (lf 3506547) (lf 9597689991) (lf 9597689991)) (node (lf 12684992677) (lf 864793389479493690) (lf 12684992677) (lf 12684992677)) (node (lf 1941709) (lf 122054381592670) (lf 1941709) (lf 1941709)) (node (lf 1007735) (lf 7231970443788607258660) (lf 1007735) (lf 1007735))) (node (node (lf 11879456905) (lf 1135014320561684532) (lf 11879456905) (lf 11879456905)) (node (lf 1532083) (lf 882780298319126536) (lf 1532083) (lf 1532083)) (node (lf 16711868629) (lf 7305793433487435923464) (lf 16711868629) (lf 16711868629)) (node (lf 9372081034554964132026) (lf 8191345264005464424508) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1810589) (lf 864785696119324716) (lf 1810589) (lf 1810589)) (node (lf 16845856923) (lf 990869989521514510) (lf 16845856923) (lf 16845856923)) (node (lf 193522637217886) (lf 846753704350023692) (lf 193522637217886) (lf 193522637217886)) (lf 3227913)) (node (node (lf 6641602578041397330052) (lf 85768350007324) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325179) (lf 1062947930162167856) (lf 17114325179) (lf 17114325179)) (node (lf 16846282987) (lf 8707754993589701623822) (lf 16846282987) (lf 16846282987)) (lf 3350935))) (node (node (node (lf 92918464454789) (lf 13087408224) (lf 92918464454789) (lf 92918464454789)) (node (lf 61027123601455) (lf 9298276011418640646208) (lf 61027123601455) (lf 61027123601455)) (node (lf 1827023) (lf 8117197971152999383048) (lf 1827023) (lf 1827023)) (node (lf 1859763) (lf 8707854084876131860516) (lf 1859763) (lf 1859763))) (node (node (lf 116560313335940) (lf 1144021520621748288) (lf 116560313335940) (lf 116560313335940)) (node (lf 9002857885867424759972) (lf 1062924286098300936) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853203) (lf 8781650052977196253192) (lf 14832853203) (lf 14832853203)) (node (lf 1139548161054572732) (lf 8707854102468317904964) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10671579279) (lf 1135009370343440442) (lf 10671579279) (lf 10671579279)) (node (lf 68723839311901) (lf 792718200235491354) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369789605) (lf 8707863078881247084556) (lf 15369789605) (lf 15369789605)) (lf 3473689)) (node (node (lf 15503581351) (lf 9371729708147047514152) (lf 15503581351) (lf 15503581351)) (node (lf 811075) (lf 999902479355985980) (lf 811075) (lf 811075)) (node (lf 139104396091565) (lf 7305649328194964455450) (lf 139104396091565) (lf 139104396091565)) (lf 3424585))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 155653) (lf 155653)) (node (lf 26940786647049) (lf 9298023796645367906344) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 1071960072789655603) (lf 1613893) (lf 1613893)) (node (lf 9298226494919463764140) (lf 6936768489915630878746) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 92368641532038) (lf 136352529055768) (lf 92368641532038) (lf 92368641532038)) (node (lf 11879702671) (lf 1144031961552699464) (lf 11879702671) (lf 11879702671)) (node (lf 13893165199) (lf 5682236760618164142088) (lf 13893165199) (lf 13893165199)) (node (lf 8389566549) (lf 999889285820432420) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838725143) (lf 126456924258376) (lf 5838725143) (lf 5838725143)) (node (lf 93696104730989123072213014) (lf 1071931486091722760) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070875) (lf 5682236762817187397644) (lf 14967070875) (lf 14967070875)) (node (lf 70927023595583) (lf 999906878006476868) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 12819095695) (lf 1135012668878323776) (lf 12819095695) (lf 12819095695)) (node (lf 95509714830349899919687724) (lf 882803943590625306) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16443547845) (lf 1071933685718958092) (lf 16443547845) (lf 16443547845)) (lf 3277083))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 12416589993) (lf 7084360466799689891884) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821735768159698950) (lf 1071964475467087940) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203907735783) (lf 8191237158922709663770) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 918828892453707908) (lf 1144021518340046878) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 35737416605737) (lf 1117024657037197408) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 8117261021547782684680) (lf 14698569875) (lf 14698569875)) (node (lf 991351) (lf 882802292578353200) (lf 991351) (lf 991351))) (node (node (lf 85231410240267290920763402) (lf 125357412614240) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515577) (lf 990890333708189708) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406669852) (lf 8191048000041778364428) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70927023743073) (lf 999920072146010204) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 12886179984) (lf 1144040758854008934) (lf 12886179984) (lf 12886179984)) (node (lf 106115557138589) (lf 990882084149420068) (lf 106115557138589) (lf 106115557138589)) (node (lf 131407143297191) (lf 8191093037137563779086) (lf 131407143297191) (lf 131407143297191)) (lf 3375401))) (node (node (node (lf 1155205) (lf 3342701) (lf 1155205) (lf 1155205)) (node (lf 59927477755949) (lf 1080959575597318190) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794253) (lf 1071977664975962163) (lf 1794253) (lf 1794253)) (node (lf 16175194349) (lf 8781713113267584204826) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956877) (lf 1116999921515298860) (lf 9731956877) (lf 9731956877)) (node (lf 106114751733905) (lf 1112467182413004808) (lf 106114751733905) (lf 106114751733905)) (node (lf 2007253) (lf 8191147077034557440008) (lf 2007253) (lf 2007253)) (node (lf 8523833435) (lf 7305793462074738245692) (lf 8523833435) (lf 8523833435))) (node (node (lf 1279072875734867994) (lf 1144050657881211000) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 1116998273120764072) (lf 792711603165724686) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 105785658228184424664186958) (lf 8117360102938608271372) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 116061638501487749844697152)) (node (node (lf 88255274378863047984037892) (lf 7084306414808068325404) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 1112496871911751728) (lf 4362592287) (lf 4362592287)) (node (lf 136355549839528) (lf 8707709957593427836942) (lf 136355549839528) (lf 136355549839528)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 15906218125) (lf 9298185936127558189114) (lf 15906218125) (lf 15906218125)) (node (lf 15906611405) (lf 1112519965682810988) (lf 15906611405) (lf 15906611405)) (node (lf 2023669) (lf 8781496945983028166692) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 1135014320964337722) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337380) (lf 891811141637423112) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2031828) (lf 882780302345797640) (lf 2031828) (lf 2031828)) (node (lf 70926889361469) (lf 8781650081564498575420) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14832345229) (lf 1135001673762045996) (lf 14832345229) (lf 14832345229)) (node (lf 68723839311931) (lf 1112511163281424398) (lf 68723839311931) (lf 68723839311931)) (node (lf 8634112179769926238370) (lf 8781532961585907662860) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3260685)) (node (node (lf 8412526040113757855876) (lf 9371909845535072895004) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862583857) (lf 1071953476324278320) (lf 70922862583857) (lf 70922862583857)) (node (lf 59930565189677) (lf 8781641049076476379150) (lf 59930565189677) (lf 59930565189677)) (lf 3195205)))) (node (node (node (node (lf 286727) (lf 3490133) (lf 286727) (lf 286727)) (node (lf 10920724719606218145800) (lf 1080956277062631464) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 97926681115941660810297348) (lf 103362683920444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129856929839) (lf 8191147086930162090010) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 221195) (lf 878307490923020316) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 139646433230920) (lf 16040452263) (lf 16040452263)) (node (lf 16174932113) (lf 7231763262812585050120) (lf 16174932113) (lf 16174932113)) (node (lf 7852433461) (lf 7231970450385677025328) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429708439) (lf 138551552344136) (lf 14429708439) (lf 14429708439)) (node (lf 1515671) (lf 135798813884424) (lf 1515671) (lf 1515671)) (node (lf 1810525) (lf 7231763265011608305676) (lf 1810525) (lf 1810525)) (node (lf 1148555360443678942) (lf 8191345269503022563398) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 122606218043535) (lf 139647641436232) (lf 122606218043535) (lf 122606218043535)) (node (lf 95509714830349899516968988) (lf 1062947928685772826) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 130307497435301) (lf 7231817309306648477710) (lf 130307497435301) (lf 130307497435301)) (lf 3359007))) (node (node (node (lf 873787397950718084) (lf 3375461) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12550791341) (lf 864785692898099244) (lf 12550791341) (lf 12550791341)) (node (lf 1035945575395639430) (lf 135802840416324) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140203773452463) (lf 8117459189826991996954) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9961593105863866925062) (lf 107213658783784) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11215908654132681343016) (lf 1144050653250650208) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 64327672045637) (lf 6493992579054663139336) (lf 64327672045637) (lf 64327672045637)) (node (lf 2040055) (lf 8781541988576371720240) (lf 2040055) (lf 2040055))) (node (node (lf 85232590957989897410068490) (lf 138551552344160) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362543145) (lf 1062926485121556492) (lf 4362543145) (lf 4362543145)) (node (lf 1135028616763703500) (lf 6493992581253686394892) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 70926889590881) (lf 8781713150650979549278) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 11208532131) (lf 1144050654458658936) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472861) (lf 1062947929356861476) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504023721) (lf 6936768483318561112078) (lf 15504023721) (lf 15504023721)) (lf 3391789))) (node (node (node (lf 1613957) (lf 3285391) (lf 1613957) (lf 1613957)) (node (lf 59926403915789) (lf 837768493180338228) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925327) (lf 1062971569863491678) (lf 1925327) (lf 1925327)) (node (lf 16175194289) (lf 7231916400593078714404) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879456911) (lf 107214061436974) (lf 11879456911) (lf 11879456911)) (node (lf 8855301943827363070096) (lf 738665109102297096) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12618104422856248672278) (lf 7231970428395444469768) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599019) (lf 8781532987974186729532) (lf 16980599019) (lf 16980599019))) (node (node (lf 14832345243) (lf 954848892573876252) (lf 14832345243) (lf 14832345243)) (node (lf 11585104751532957909018) (lf 846775145766289422) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699579551) (lf 792710508821479436) (lf 140202699579551) (lf 140202699579551)) (lf 3252619)) (node (node (lf 95119098552483) (lf 8412490002516081475612) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523341855) (lf 990888683031461936) (lf 8523341855) (lf 8523341855)) (node (lf 8255283307) (lf 8117450176030667472910) (lf 8255283307) (lf 8255283307)) (lf 3359035))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 1080969471202164800) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 5239505895649074839560) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 8707745998485074772004) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 963877535526600768) (lf 10403111059) (lf 10403111059)) (node (lf 12685090997) (lf 990890333439754248) (lf 12685090997) (lf 12685090997)) (node (lf 8255152219) (lf 8781541966586139164680) (lf 8255152219) (lf 8255152219)) (node (lf 139105067180221) (lf 1071960073998024764) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 34636696870927) (lf 1026916382216585262) (lf 34636696870927) (lf 34636696870927)) (node (lf 33539064438813) (lf 1112518859862933518) (lf 33539064438813) (lf 33539064438813)) (node (lf 64328745918533) (lf 8707754992490189996044) (lf 64328745918533) (lf 64328745918533)) (lf 3211535)) (node (node (lf 6912598055) (lf 9372026939125384740892) (lf 6912598055) (lf 6912598055)) (node (lf 12953575601) (lf 135801498239024) (lf 12953575601) (lf 12953575601)) (node (lf 13429734148749317144620) (lf 999877191192526862) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3342661)))) (node (node (node (node (lf 548899) (lf 3195229) (lf 548899) (lf 548899)) (node (lf 11879653543) (lf 9150611973642008690728) (lf 11879653543) (lf 11879653543)) (node (lf 1026932878448541828) (lf 990899678147739716) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826438291503) (lf 7231970438291049119770) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1206988891270258698) (lf 1116999920441557020) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 131403384938639) (lf 1144052852273938504) (lf 131403384938639) (lf 131403384938639)) (node (lf 131955221430416) (lf 8707502788712033533960) (lf 131955221430416) (lf 131955221430416)) (node (lf 16712114357) (lf 8707709976285125509168) (lf 16712114357) (lf 16712114357))) (node (node (lf 153933305790472) (lf 1117009268907638868) (lf 153933305790472) (lf 153933305790472)) (node (lf 1466519) (lf 806234502648332300) (lf 1466519) (lf 1466519)) (node (lf 68725718605909) (lf 8707502790911056789516) (lf 68725718605909) (lf 68725718605909)) (node (lf 9408965512754617893054) (lf 8707863110767084290118) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12953313437) (lf 125353990062176) (lf 12953313437) (lf 12953313437)) (node (lf 139101174472891) (lf 792723697793630244) (lf 139101174472891) (lf 139101174472891)) (node (lf 13208400238163494748198) (lf 8707556835206096961550) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457315))) (node (node (node (lf 4630585349) (lf 3457383) (lf 4630585349) (lf 4630585349)) (node (lf 128655344124076) (lf 1135001672419639340) (lf 128655344124076) (lf 128655344124076)) (node (lf 745551) (lf 1071965570347876403) (lf 745551) (lf 745551)) (node (lf 9372026984762365821102) (lf 891797397205205018) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 96217938927759) (lf 1144021519011135528) (lf 96217938927759) (lf 96217938927759)) (node (lf 11216124835161333661736) (lf 135799215906830) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1745107) (lf 8191093033839028895752) (lf 1745107) (lf 1745107)) (node (lf 2039929) (lf 8781641067768174051376) (lf 2039929) (lf 2039929))) (node (node (lf 981886983952629915) (lf 1117018065000661092) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639529) (lf 1071933685114978316) (lf 8120639529) (lf 8120639529)) (node (lf 9298154428528259072156) (lf 8117306059743079727116) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70926889394241)) (node (node (lf 1859747) (lf 1144009971319816216) (lf 1859747) (lf 1859747)) (node (lf 7084401006900703232156) (lf 1071946879254511652) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16712081637) (lf 8191147080333092323342) (lf 16712081637) (lf 16712081637)) (lf 3375413))) (node (node (node (lf 4764803079) (lf 3359091) (lf 4764803079) (lf 4764803079)) (node (lf 12685025453) (lf 1144013269854912564) (lf 12685025453) (lf 12685025453)) (node (lf 1053962173398220994) (lf 1112519964743286878) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1974449) (lf 8707655926492527198244) (lf 1974449) (lf 1974449))) (node (node (lf 9731940489) (lf 1026927929504596020) (lf 9731940489) (lf 9731940489)) (node (lf 417827) (lf 1112485874110955528) (lf 417827) (lf 417827)) (node (lf 14967038103) (lf 8707709954294892953608) (lf 14967038103) (lf 14967038103)) (node (lf 17114816731) (lf 8707755018878469062716) (lf 17114816731) (lf 17114816731))) (node (node (lf 121508719730843) (lf 1116985076229275688) (lf 121508719730843) (lf 121508719730843)) (node (lf 16845873339) (lf 1112496869630050318) (lf 16845873339) (lf 16845873339)) (node (lf 1144036915530023070) (lf 8191201122429109239820) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3383707)) (node (node (lf 125905692598437) (lf 9371720694350722990108) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114341567) (lf 999895882286219312) (lf 17114341567) (lf 17114341567)) (node (lf 16040960235) (lf 882783600880680974) (lf 16040960235) (lf 16040960235)) (lf 3522875))) (node (node (node (lf 9740205143286557491204) (lf 3309953) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941189316623) (lf 9298185939426093072448) (lf 26941189316623) (lf 26941189316623)) (node (lf 6375989263) (lf 6936606350433440595976) (lf 6375989263) (lf 6375989263)) (node (lf 2056419) (lf 8707755005684329529380) (lf 2056419) (lf 2056419))) (node (node (lf 98966516678788) (lf 1080971125838446656) (lf 98966516678788) (lf 98966516678788)) (node (lf 134702859460773) (lf 999897532694511624) (lf 134702859460773) (lf 134702859460773)) (node (lf 6107586587) (lf 8781641045777941495816) (lf 6107586587) (lf 6107586587)) (node (lf 139104127525053) (lf 8781541999571487998020) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10551960982613777399830) (lf 1135006071808557108) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 68723839311925) (lf 78073916481550) (lf 68723839311925) (lf 68723839311925)) (node (lf 13134604253569890156580) (lf 8707854071681992327180) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3326223)) (node (node (lf 11745419427) (lf 1144001175227007006) (lf 11745419427) (lf 11745419427)) (node (lf 565315) (lf 990895278289027123) (lf 565315) (lf 565315)) (node (lf 139104396091627) (lf 6493992588950267789338) (lf 139104396091627) (lf 139104396091627)) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3342685) (lf 1335429) (lf 1335429)) (node (lf 101716168319113) (lf 9298275998224501112872) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217821735768226848834) (lf 1062957276212330564) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 110621361578709332567638062) (lf 8781496940485470027802) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 774704907479523460) (lf 86866250678283) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941189365801) (lf 1080990361923141728) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 6493947543058389352456) (lf 5839167571) (lf 5839167571)) (node (lf 16443547861) (lf 8117450194722365145136) (lf 16443547861) (lf 16443547861))) (node (node (lf 153935386189832) (lf 117660831187030) (lf 153935386189832) (lf 153935386189832)) (node (lf 1368215) (lf 882803942651101196) (lf 1368215) (lf 1368215)) (node (lf 53332555767837) (lf 6493947545257412608012) (lf 53332555767837) (lf 53332555767837)) (node (lf 70927023841345) (lf 1062958372301406278) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10604478608) (lf 139647641436256) (lf 10604478608) (lf 10604478608)) (node (lf 103916399599773) (lf 882795691481915428) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504007335) (lf 6936714440123032567822) (lf 15504007335) (lf 15504007335)) (lf 3260709))) (node (node (node (lf 9463472261) (lf 3195245) (lf 9463472261) (lf 9463472261)) (node (lf 33538393350181) (lf 9298239971626505338924) (lf 33538393350181) (lf 33538393350181)) (node (lf 876635) (lf 999920069864292403) (lf 876635) (lf 876635)) (node (lf 70926084202605) (lf 990876589007536154) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 927828394321764486) (lf 107213927022636) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 106114751783057) (lf 806221308240166920) (lf 106114751783057) (lf 106114751783057)) (node (lf 16443482325) (lf 6936768480020026228744) (lf 16443482325) (lf 16443482325)) (node (lf 2039993) (lf 999895882890199088) (lf 2039993) (lf 2039993))) (node (node (lf 33537051025421) (lf 1117024662070427760) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622837) (lf 806229005224329230) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 738667313292935180) (lf 69825498701911) (lf 69825498701911)) (lf 70926084087873)) (node (node (lf 55528894308389) (lf 7895918118056491204636) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298010295745849426076) (lf 846775148047990832) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 136355549855972) (lf 7231970431693979353102) (lf 136355549855972) (lf 136355549855972)) (lf 3506485))) (node (node (node (lf 10134560903) (lf 3539315) (lf 10134560903) (lf 10134560903)) (node (lf 11611185293) (lf 9298023806540972556346) (lf 11611185293) (lf 11611185293)) (node (lf 1679501) (lf 135804585246814) (lf 1679501) (lf 1679501)) (node (lf 1007699) (lf 7305757420083579682852) (lf 1007699) (lf 1007699))) (node (node (lf 1187977) (lf 1144021519816441908) (lf 1187977) (lf 1187977)) (node (lf 1466531) (lf 882803942382665736) (lf 1466531) (lf 1466531)) (node (lf 16644751572) (lf 8117450172732132589576) (lf 16644751572) (lf 16644751572)) (node (lf 2072701) (lf 8707854098070271393852) (lf 2072701) (lf 2072701))) (node (node (lf 12684861581) (lf 94567664255020) (lf 12684861581) (lf 12684861581)) (node (lf 9224227824150620029082) (lf 990890333842407438) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6913040483) (lf 7305793435686459179020) (lf 6913040483) (lf 6913040483)) (lf 3326217)) (node (node (lf 8412526040113757855906) (lf 1080949679992668188) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 1062946277069520944) (lf 12819226783) (lf 12819226783)) (node (lf 1958123) (lf 8781541969884674048014) (lf 1958123) (lf 1958123)) (lf 3375425))) (node (node (node (lf 756683911430455428) (lf 136352529252472) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 61026184060943) (lf 9372062987713613070400) (lf 61026184060943) (lf 61026184060943)) (node (lf 1958095) (lf 8190984947447971807240) (lf 1958095) (lf 1958095)) (node (lf 1728691) (lf 8781641061171104284708) (lf 1728691) (lf 1728691))) (node (node (lf 954862087519223940) (lf 116561319460936) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 466995) (lf 1062947927477813256) (lf 466995) (lf 466995)) (node (lf 16846135515) (lf 999873892657643528) (lf 16846135515) (lf 16846135515)) (node (lf 1139548160517701820) (lf 8781641078763290329156) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12819095707) (lf 105562780532800) (lf 12819095707) (lf 12819095707)) (node (lf 68723570810925) (lf 806241100657721370) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307497681061) (lf 8781650055176219508748) (lf 130307497681061) (lf 130307497681061)) (lf 3490073)) (node (node (lf 1384489) (lf 7084360464600666636328) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 1062952873400696883) (lf 1614019) (lf 1614019)) (node (lf 139104127590573) (lf 8191093043734633545754) (lf 139104127590573) (lf 139104127590573)) (lf 3490121))))) (node (node (node (node (node (lf 286725) (lf 3293515) (lf 286725) (lf 286725)) (node (lf 31339370061833) (lf 1026913080728682536) (lf 31339370061833) (lf 31339370061833)) (node (lf 55531042054213) (lf 1071960077420576828) (lf 55531042054213) (lf 55531042054213)) (node (lf 1957999) (lf 7231916395095520575514) (lf 1957999) (lf 1957999))) (node (node (lf 92368641532036) (lf 138551552344088) (lf 92368641532036) (lf 92368641532036)) (node (lf 16040468655) (lf 131948912312392) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 6051171642093026263048) (lf 16040845519) (lf 16040845519)) (node (lf 8389566517) (lf 8781713118765142343716) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671546515) (lf 131954482479176) (lf 10671546515) (lf 10671546515)) (node (lf 1515699) (lf 1112519958971924488) (lf 1515699) (lf 1515699)) (node (lf 14698569883) (lf 6051171644292049518604) (lf 14698569883) (lf 14698569883)) (node (lf 115457138711704186634747966) (lf 8781713136357328388164) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 14966579343) (lf 1144019868133081152) (lf 14966579343) (lf 14966579343)) (node (lf 95509714830349899919687708) (lf 1112496870435356698) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 16443547813) (lf 6051225688587089690638) (lf 16443547813) (lf 16443547813)) (lf 3293467))) (node (node (node (lf 1335443) (lf 3342687) (lf 1335443) (lf 1335443)) (node (lf 11879653513) (lf 9297969755648862617644) (lf 11879653513) (lf 11879653513)) (node (lf 1035945575865442498) (lf 1071964471440556100) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 132507192058031) (lf 8707745992987516633114) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1171471) (lf 878296496611885096) (lf 1171471) (lf 1171471)) (node (lf 62125695672361) (lf 1135039055815114848) (lf 62125695672361) (lf 62125695672361)) (node (lf 8043744303020015894674) (lf 8707556831907562078216) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1040503) (lf 8117459201921619902512) (lf 1040503) (lf 1040503))) (node (node (lf 85232590831888008332066826) (lf 126456924258400) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543157) (lf 1112510063635562508) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861148) (lf 8707556834106585333772) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70927023743041) (lf 8781713149551467921500) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1335331) (lf 1135039057157390448) (lf 1335331) (lf 1335331)) (node (lf 139101174472885) (lf 990890335318802468) (lf 139101174472885) (lf 139101174472885)) (node (lf 9076870067985174806694) (lf 8707601871202370748430) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408169))) (node (node (node (lf 11074117765) (lf 3162479) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416781) (lf 1144009971320029230) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925325) (lf 1071977669606621276) (lf 1925325) (lf 1925325)) (node (lf 16175194349) (lf 1062934183045595162) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956877) (lf 1135014320024813612) (lf 9731956877) (lf 9731956877)) (node (lf 132504104607913) (lf 693629112828510216) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832804037) (lf 8707655911099364409352) (lf 14832804037) (lf 14832804037)) (node (lf 8523833403) (lf 8117450201319434911804) (lf 8523833403) (lf 8523833403))) (node (node (lf 1286299) (lf 1144052856904466556) (lf 1286299) (lf 1286299)) (node (lf 1531963) (lf 806241099852414990) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 8191147079233580695564) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162371)) (node (node (lf 88255274414891845003001860) (lf 6420241642551826022428) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228341791) (lf 891811144321777712) (lf 4228341791) (lf 4228341791)) (node (lf 1925227) (lf 8781496933888400261134) (lf 1925227) (lf 1925227)) (lf 3473719))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577765) (lf 1080969471201968192) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832738445) (lf 129754385612908) (lf 14832738445) (lf 14832738445)) (node (lf 2056437) (lf 846766898489557028) (lf 2056437) (lf 2056437))) (node (node (lf 1237139) (lf 1144021520219095098) (lf 1237139) (lf 1237139)) (node (lf 11363716799950966136882) (lf 891787500996575240) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1794139) (lf 8117459179931387346952) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 999902479959965756) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14832607389) (lf 1144008873016803372) (lf 14832607389) (lf 14832607389)) (node (lf 33539064504365) (lf 1062927584633184270) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876069) (lf 882782501369053196) (lf 1876069) (lf 1876069)) (lf 3293453)) (node (node (lf 3154452519) (lf 1116978477548699676) (lf 3154452519) (lf 3154452519)) (node (lf 70922862567473) (lf 96765613596720) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129722662957) (lf 990869991937769486) (lf 62129722662957) (lf 62129722662957)) (lf 3227973)))) (node (node (node (node (lf 548871) (lf 3408215) (lf 548871) (lf 548871)) (node (lf 97318121824421) (lf 1116985074618466344) (lf 97318121824421) (lf 97318121824421)) (node (lf 11953940565910645915652) (lf 135802303545404) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129856897071) (lf 8707655920994969059354) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1155085) (lf 107212853280796) (lf 1155085) (lf 1155085)) (node (lf 12819226767) (lf 1144039658134208584) (lf 12819226767) (lf 12819226767)) (node (lf 16174915729) (lf 7305550239107557474312) (lf 16174915729) (lf 16174915729)) (node (lf 16980582645) (lf 7305757426680649449520) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642887) (lf 139646433034251) (lf 14429642887) (lf 14429642887)) (node (lf 2023609) (lf 806222408020246540) (lf 2023609) (lf 2023609)) (node (lf 53332555817045) (lf 7305550241306580729868) (lf 53332555817045) (lf 53332555817045)) (node (lf 1148555360443678910) (lf 8707854103567829532742) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 122608365592719) (lf 116557897007188) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557187765) (lf 1112518860668239898) (lf 106115557187765) (lf 106115557187765)) (node (lf 9003074083391570215076) (lf 7305604285601620901902) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408159))) (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (node (lf 15772016813) (lf 9298023798844391161900) (lf 15772016813) (lf 15772016813)) (node (lf 8486466157489704943750) (lf 990900775847247923) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9372026984762366017742) (lf 8191246166121964421146) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9961593105864873598986) (lf 1026927928699289640) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11216124826914795126824) (lf 1144052852273938528) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1531287651155091538) (lf 7231862342004387381256) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2089207) (lf 891809491833110576) (lf 2089207) (lf 2089207))) (node (node (lf 120409073901723) (lf 139646433230859) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543129) (lf 1062947927746248716) (lf 4362543129) (lf 4362543129)) (node (lf 995415378645057692) (lf 6936714439023520940044) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 70926889590849) (lf 1062971566440939614) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1351843) (lf 1144052853481914492) (lf 1351843) (lf 1351843)) (node (lf 103915996946589) (lf 1112518861339328548) (lf 103915996946589) (lf 103915996946589)) (node (lf 16712081639) (lf 7231916388498450808846) (lf 16712081639) (lf 16712081639)) (lf 3178801))) (node (node (node (lf 13221798021) (lf 3309935) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723149) (lf 9297996781644673400884) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794243) (lf 1071978764487606323) (lf 1794243) (lf 1794243)) (node (lf 1974509) (lf 7305703376888051138596) (lf 1974509) (lf 1974509))) (node (node (lf 1187983) (lf 878307492533633076) (lf 1187983) (lf 1187983)) (node (lf 1466419) (lf 806234502379896840) (lf 1466419) (lf 1466419)) (node (lf 14967038163) (lf 7305757404690416893960) (lf 14967038163) (lf 14967038163)) (node (lf 16980599003) (lf 882808889648119868) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361549) (lf 85771571429404) (lf 10537361549) (lf 10537361549)) (node (lf 12819341499) (lf 1112492471583473678) (lf 12819341499) (lf 12819341499)) (node (lf 1144036915530088654) (lf 7231970430594467725324) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3326211)) (node (node (lf 99517145063587) (lf 8486276978811053899804) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575611) (lf 1112510066051481648) (lf 12953575611) (lf 12953575611)) (node (lf 7449960547) (lf 8191237152325639897102) (lf 7449960547) (lf 7449960547)) (lf 3391803))) (node (node (node (lf 40134925950981) (lf 3539327) (lf 40134925950981) (lf 40134925950981)) (node (lf 130304812884109) (lf 1116998268757999680) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449731143) (lf 5682227753418909384712) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 8781532974780047196196) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 107215269396544) (lf 14161240211) (lf 14161240211)) (node (lf 12416622757) (lf 990866692798906376) (lf 12416622757) (lf 12416622757)) (node (lf 6241869851) (lf 891787501600555016) (lf 6241869851) (lf 6241869851)) (node (lf 139105067049149) (lf 8117459212916736180292) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 52228882915343) (lf 864790094165835828) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860077) (lf 1071955127135223822) (lf 68723570860077) (lf 68723570860077)) (node (lf 59930162274341) (lf 8781541968785162420236) (lf 59930162274341) (lf 59930162274341)) (lf 3244303)) (node (node (lf 88859811084653856798556166) (lf 9298275991627431346204) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559225) (lf 882808893070671932) (lf 12953559225) (lf 12953559225)) (node (lf 13429788193594314407980) (lf 8781713106670514438158) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3162439)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766217) (lf 9371972902526925963304) (lf 11342766217) (lf 11342766217)) (node (lf 8412670172895966150788) (lf 999906881429028932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 110621361578709332567834702) (lf 7305757414586021543962) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 9887652997285959254020) (lf 1135014318951071772) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131404458745999) (lf 1026937269984690260) (lf 131404458745999) (lf 131404458745999)) (node (lf 131955221430416) (lf 8781289765007005958152) (lf 131955221430416) (lf 131955221430416)) (node (lf 16980549861) (lf 8781496952580097933360) (lf 16980549861) (lf 16980549861))) (node (node (lf 153935386189846) (lf 1135023667417153620) (lf 153935386189846) (lf 153935386189846)) (node (lf 1564839) (lf 806241099718197260) (lf 1564839) (lf 1564839)) (node (lf 51133398294557) (lf 8781289767206029213708) (lf 51133398294557) (lf 51133398294557)) (node (lf 70927023841401) (lf 8781650087062056714310) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 12953313425) (lf 126453501706336) (lf 12953313425) (lf 12953313425)) (node (lf 103916399665325) (lf 806241101328810020) (lf 103916399665325) (lf 103916399665325)) (node (lf 13208400242012120989734) (lf 8781343811501069385742) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3178789))) (node (node (node (lf 2483134469) (lf 3539303) (lf 2483134469) (lf 2483134469)) (node (lf 128655344107682) (lf 1144008871808598060) (lf 128655344107682) (lf 128655344107682)) (node (lf 876623) (lf 1071965570952183878) (lf 876623) (lf 876623)) (node (lf 9372026984762097385646) (lf 8191345245313766752282) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 113811198713999) (lf 878300894926897196) (lf 113811198713999) (lf 113811198713999)) (node (lf 106114751783085) (lf 135800692301860) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832804051) (lf 8707601867903835865096) (lf 14832804051) (lf 14832804051)) (node (lf 1693419988264583224) (lf 990888683635441712) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 981886983818403986) (lf 1135032463510175844) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639513) (lf 1112519959240359948) (lf 8120639513) (lf 8120639513)) (node (lf 1135028616360984732) (lf 8191093036038052151308) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 70926621089889)) (node (node (lf 1351717) (lf 1080969471201902616) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401697964) (lf 98417297588260) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16175112361) (lf 8707655914397899292686) (lf 16175112361) (lf 16175112361)) (lf 3391797))) (node (node (node (lf 1543626759) (lf 3391859) (lf 1543626759) (lf 1543626759)) (node (lf 11879686285) (lf 1135006070466150452) (lf 11879686285) (lf 11879686285)) (node (lf 1679557) (lf 122054381387827) (lf 1679557) (lf 1679557)) (node (lf 974965) (lf 8781442902787499622436) (lf 974965) (lf 974965))) (node (node (lf 1187981) (lf 1080971125033140276) (lf 1187981) (lf 1187981)) (node (lf 417811) (lf 846751500763291656) (lf 417811) (lf 417811)) (node (lf 14430036119) (lf 8781496930589865377800) (lf 14430036119) (lf 14430036119)) (node (lf 17114816699) (lf 8781541995173441486908) (lf 17114816699) (lf 17114816699))) (node (node (lf 1286285) (lf 1134999474738790440) (lf 1286285) (lf 1286285)) (node (lf 138001394393243) (lf 891811142040076302) (lf 138001394393243) (lf 138001394393243)) (node (lf 1144036915261587614) (lf 8707709956493916209164) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3178761)) (node (node (lf 125905424130181) (lf 8855301932278463594524) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819325103) (lf 1112511165563125808) (lf 12819325103) (lf 12819325103)) (node (lf 1941739) (lf 8117459183229922230286) (lf 1941739) (lf 1941739)) (lf 3277117))) (node (node (node (lf 9740205152082650513412) (lf 107212853870620) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026184060967) (lf 9150666030031676768320) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449731087) (lf 7231754255613330292744) (lf 7449731087) (lf 7449731087)) (node (lf 2056403) (lf 8781541981979301953572) (lf 2056403) (lf 2056403))) (node (node (lf 116558702723204) (lf 1116999922857476160) (lf 116558702723204) (lf 116558702723204)) (node (lf 16443220149) (lf 999873892053663752) (lf 16443220149) (lf 16443220149)) (node (lf 8255135771) (lf 990866693402886152) (lf 8255135771) (lf 8255135771)) (node (lf 1139548161054703836) (lf 891820486949388356) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10551960982613777367054) (lf 864793392700719162) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738221912093) (lf 135799216537614) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906676963) (lf 8781641047976964751372) (lf 15906676963) (lf 15906676963)) (lf 3375385)) (node (node (lf 15503515811) (lf 7084333443002902364200) (lf 15503515811) (lf 15503515811)) (node (lf 581699) (lf 990895280101228604) (lf 581699) (lf 581699)) (node (lf 139104127639781) (lf 6936714446720102334490) (lf 139104127639781) (lf 139104127639781)) (lf 3375433)))) (node (node (node (node (lf 1597573) (lf 3162463) (lf 1597573) (lf 1597573)) (node (lf 12416524453) (lf 9372062974519473537064) (lf 12416524453) (lf 12416524453)) (node (lf 98530627489893313900199942) (lf 1062957272185798724) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110621361578709332299202606) (lf 846761400931418138) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 918820095555379332) (lf 107212987695134) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 62125695688749) (lf 1117019159478976608) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430150867) (lf 6936669400828223897608) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 8191237171017337569328) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269787) (lf 1117010368419266646) (lf 1269787) (lf 1269787)) (node (lf 2023591) (lf 1112496869495832588) (lf 2023591) (lf 2023591)) (node (lf 68725987057693) (lf 7231817308207136849932) (lf 68725987057693) (lf 68725987057693)) (node (lf 70927023808625) (lf 1071965571556163654) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 12886196380) (lf 1035953268285292644) (lf 12886196380) (lf 12886196380)) (node (lf 139100906021037) (lf 882795694904606756) (lf 139100906021037) (lf 139100906021037)) (node (lf 16040911047) (lf 7231862345302922264590) (lf 16040911047) (lf 16040911047)) (lf 3309861))) (node (node (node (lf 1122437) (lf 3244397) (lf 1122437) (lf 1122437)) (node (lf 26941055082509) (lf 864786790799114286) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175328519692063621130) (lf 999920075568562268) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 62129856946225) (lf 8707863086577828479002) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 927837190414786694) (lf 107213927219244) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 132504104607919) (lf 1112466082901360648) (lf 132504104607919) (lf 132504104607919)) (node (lf 1810645) (lf 7231916385199915925512) (lf 1810645) (lf 1810645)) (node (lf 2056315) (lf 8781713125362212110384) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069837) (lf 1135039060579942512) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526441) (lf 1112473779885522958) (lf 12953526441) (lf 12953526441)) (node (lf 53332690001951) (lf 6936768482219049484300) (lf 53332690001951) (lf 53332690001951)) (lf 116061638510497148659695712)) (node (node (lf 55528894341157) (lf 711654509474201628) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564735) (lf 846773494955343920) (lf 1564735) (lf 1564735)) (node (lf 131956832239784) (lf 7305757407988951777294) (lf 131956832239784) (lf 131956832239784)) (lf 3522869))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 15906218149) (lf 1080966172667084858) (lf 15906218149) (lf 15906218149)) (node (lf 14832738501) (lf 1071986461069115443) (lf 14832738501) (lf 14832738501)) (node (lf 1007667) (lf 8117414159328276348964) (lf 1007667) (lf 1007667))) (node (node (lf 11879456905) (lf 878307492936286266) (lf 11879456905) (lf 11879456905)) (node (lf 1466515) (lf 882780301741817864) (lf 1466515) (lf 1466515)) (node (lf 1753300) (lf 8191237149027105013768) (lf 1753300) (lf 1753300)) (node (lf 68727732019293) (lf 8781641074365243818044) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14832345229) (lf 94567664451628) (lf 14832345229) (lf 14832345229)) (node (lf 1548349) (lf 1112510063769780238) (lf 1548349) (lf 1548349)) (node (lf 7181492323) (lf 8117450174931155845132) (lf 7181492323) (lf 7181492323)) (lf 3178765)) (node (node (lf 8412490009117514285188) (lf 1134992876326420508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 1112518862144634928) (lf 17114325167) (lf 17114325167)) (node (lf 1925347) (lf 891790800135438350) (lf 1925347) (lf 1925347)) (lf 3440961))) (node (node (node (lf 79174032212100) (lf 107213926793240) (lf 79174032212100) (lf 79174032212100)) (node (lf 61026049777679) (lf 9372081002112122585152) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695887) (lf 8707493781512778776584) (lf 1695887) (lf 1695887)) (node (lf 9224480056518695862450) (lf 990882086565675044) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 116560313417860) (lf 6443040779) (lf 116560313417860) (lf 116560313417860)) (node (lf 466967) (lf 1112518859460280328) (lf 466967) (lf 466967)) (node (lf 14832853147) (lf 8781713103371979554824) (lf 14832853147) (lf 14832853147)) (node (lf 1139544861982818492) (lf 990899678751719492) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 14966579355) (lf 105562780729408) (lf 14966579355) (lf 14966579355)) (node (lf 68723570810909) (lf 792718204798894106) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443613413) (lf 999876091680899084) (lf 16443613413) (lf 16443613413)) (lf 3162395)) (node (node (lf 26940786663461) (lf 7084387486198430908456) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630403) (lf 1062952878165819452) (lf 1630403) (lf 1630403)) (node (lf 9298240007368016167116) (lf 8707601877799440515098) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3162443))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 548869) (lf 548869)) (node (lf 10920724719606218145828) (lf 1144006672785145896) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 11953868501719538221060) (lf 103362683437107) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 62129856929895) (lf 7305703371390492999706) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 106507) (lf 139651063988248) (lf 106507) (lf 106507)) (node (lf 131404458762415) (lf 136347495694408) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966972559) (lf 6493893499862860808200) (lf 14966972559) (lf 14966972559)) (node (lf 7852564565) (lf 1062939680603734052) (lf 7852564565) (lf 7852564565))) (node (node (lf 14429642899) (lf 136352529055816) (lf 14429642899) (lf 14429642899)) (node (lf 1564857) (lf 74775381041160) (lf 1564857) (lf 1564857)) (node (lf 16846119067) (lf 6493893502061884063756) (lf 16846119067) (lf 16846119067)) (node (lf 140204578824415) (lf 1062957272789778500) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 14966841503) (lf 9664462920) (lf 14966841503) (lf 14966841503)) (node (lf 95509714830349899919622172) (lf 891797393312735258) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15369543845) (lf 6493947546356924235790) (lf 15369543845) (lf 15369543845)) (lf 3391773))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 12416524425) (lf 7084387488397454164012) (lf 12416524425) (lf 12416524425)) (node (lf 963883583311200390) (lf 1112519962998456388) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 140203907735759) (lf 8781532969282489057306) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9961448981879698046982) (lf 878307491728326696) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 62126769446957) (lf 1144046255204073568) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 8781343808202534502408) (lf 1744981) (lf 1744981)) (node (lf 974951) (lf 8191246178216592326704) (lf 974951) (lf 974951))) (node (node (lf 85232590957989897477251082) (lf 131954482479200) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825639449) (lf 999897532962947084) (lf 3825639449) (lf 3825639449)) (node (lf 12839492372788973043740) (lf 8781343810401557757964) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023611969) (lf 1062970466929311836) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 2617548835) (lf 1144046256412147824) (lf 2617548835) (lf 2617548835)) (node (lf 106115557073053) (lf 990882085961695268) (lf 106115557073053) (lf 106115557073053)) (node (lf 16175128805) (lf 8781388847497343172622) (lf 16175128805) (lf 16175128805)) (lf 3457321))) (node (node (node (lf 13221601413) (lf 3211631) (lf 13221601413) (lf 13221601413)) (node (lf 33538124849165) (lf 1080959575597514798) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695939) (lf 1112519964609069148) (lf 1695939) (lf 1695939)) (node (lf 1974511) (lf 1071941382300352538) (lf 1974511) (lf 1974511))) (node (node (lf 9731956873) (lf 1144021519279570988) (lf 9731956873) (lf 9731956873)) (node (lf 132504104607889) (lf 806229004821676040) (lf 132504104607889) (lf 132504104607889)) (node (lf 1761367) (lf 8781442887394336833544) (lf 1761367) (lf 1761367)) (node (lf 8255266875) (lf 8191237177614407335996) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537361549) (lf 139647641436184) (lf 10537361549) (lf 10537361549)) (node (lf 11585104751533025091634) (lf 1112485874513608718) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 105785658223678075989245982) (lf 8707655913298387664908) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3195139)) (node (node (lf 88255274414894044026257412) (lf 6862963500321660567580) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341883) (lf 990888681219186736) (lf 8523341883) (lf 8523341883)) (node (lf 7449976939) (lf 846754803861651470) (lf 7449976939) (lf 7449976939)) (lf 3506487))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 103915460010125) (lf 1144019866924679232) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480269) (lf 130850474541107) (lf 15906480269) (lf 15906480269)) (node (lf 2007267) (lf 7305793448880598712356) (lf 2007267) (lf 2007267))) (node (node (lf 1269907) (lf 107215269199936) (lf 1269907) (lf 1269907)) (node (lf 11363716797751741530148) (lf 1112497968739041288) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6376104027) (lf 8191246156226359771144) (lf 6376104027) (lf 6376104027)) (node (lf 68726792364093) (lf 8781713131959281877052) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1302559) (lf 95667175882798) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 1062947927880466446) (lf 33539064504349) (lf 33539064504349)) (node (lf 59930162520133) (lf 8117459182130410602508) (lf 59930162520133) (lf 59930162520133)) (lf 3326221)) (node (node (lf 6912548903) (lf 1134992876326617116) (lf 6912548903) (lf 6912548903)) (node (lf 11806492703664705601592) (lf 98418102894640) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68726792429613) (lf 8707863079980758712334) (lf 68726792429613) (lf 68726792429613)) (lf 3260741)))) (node (node (node (node (lf 286739) (lf 3424599) (lf 286739) (lf 286739)) (node (lf 11342766245) (lf 1134999473396383784) (lf 11342766245) (lf 11342766245)) (node (lf 1026937276964839618) (lf 891820490371940420) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61030076833839) (lf 8781442897289941483546) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1206980094170578948) (lf 107212853477404) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16040583343) (lf 1135039055815114824) (lf 16040583343) (lf 16040583343)) (node (lf 16107815116) (lf 8117206978352254140424) (lf 16107815116) (lf 16107815116)) (node (lf 16712114405) (lf 8117414165925346115632) (lf 16712114405) (lf 16712114405))) (node (node (lf 963857191810515078) (lf 139651063988296) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564851) (lf 1112467182681440268) (lf 1564851) (lf 1564851)) (node (lf 68725987057755) (lf 8117206980551277395980) (lf 68725987057755) (lf 68725987057755)) (node (lf 1148555360443547838) (lf 8781641079862801956934) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8191210140077751713934) (lf 1135023663994601556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187757) (lf 1071941381091909658) (lf 106115557187757) (lf 106115557187757)) (node (lf 1892455) (lf 8117261024846317568014) (lf 1892455) (lf 1892455)) (lf 3440927))) (node (node (node (lf 872488965) (lf 3457381) (lf 872488965) (lf 872488965)) (node (lf 102266259734690) (lf 1135001672419442732) (lf 102266259734690) (lf 102266259734690)) (node (lf 40136939708425) (lf 1112510067527876678) (lf 40136939708425) (lf 40136939708425)) (node (lf 9372026984762366017710) (lf 8707755000186771390490) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 81605370723245044522893318) (lf 1080971124227833896) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11216124835161333678124) (lf 9372063014101892137072) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14832804051) (lf 7305649318299359805448) (lf 14832804051) (lf 14832804051)) (node (lf 2023655) (lf 8191345257408394657840) (lf 2023655) (lf 2023655))) (node (node (lf 837756402579759250) (lf 139651063988320) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120705081) (lf 1071933684510515212) (lf 8120705081) (lf 8120705081)) (node (lf 1135028616763703452) (lf 7231862344203410636812) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889525345) (lf 1071978765695696990) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 15235063971) (lf 864786790262095896) (lf 15235063971) (lf 15235063971)) (node (lf 139100905971885) (lf 1071946878650048548) (lf 139100905971885) (lf 139100905971885)) (node (lf 16175128745) (lf 7305703364793423233038) (lf 16175128745) (lf 16175128745)) (lf 3211569))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (node (lf 11068532865974057410596) (lf 864790090944610356) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1925315) (lf 1071978769118249054) (lf 1925315) (lf 1925315)) (node (lf 16175177905) (lf 8117360116132747804708) (lf 16175177905) (lf 16175177905))) (node (node (lf 11879456911) (lf 107214463893556) (lf 11879456911) (lf 11879456911)) (node (lf 434227) (lf 792708304630841352) (lf 434227) (lf 434227)) (node (lf 14430134471) (lf 8117414143935113560072) (lf 14430134471) (lf 14430134471)) (node (lf 16980598971) (lf 8117459208518689669180) (lf 16980598971) (lf 16980598971))) (node (node (lf 12684861595) (lf 1134992877669023772) (lf 12684861595) (lf 12684861595)) (node (lf 105016045559963) (lf 882783596854009870) (lf 105016045559963) (lf 105016045559963)) (node (lf 1004422578034032798) (lf 7305757406889440149516) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3514795)) (node (node (lf 99517413531813) (lf 9150359765465805717532) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 999895880608145456) (lf 12953575599) (lf 12953575599)) (node (lf 8255299691) (lf 8707745986390446866446) (lf 8255299691) (lf 8255299691)) (lf 3440955))) (node (node (node (lf 40134926082057) (lf 3178881) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707709976289488437388) (lf 1135012667535917120) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302181903) (lf 6051162634893771505672) (lf 5302181903) (lf 5302181903)) (node (lf 2023635) (lf 8117459195324550135844) (lf 2023635) (lf 2023635))) (node (node (lf 14295670931) (lf 1026927930309902400) (lf 14295670931) (lf 14295670931)) (node (lf 134702591025317) (lf 1112510063367127048) (lf 134702591025317) (lf 134702591025317)) (node (lf 8255168603) (lf 8191345235418162102280) (lf 8255168603) (lf 8255168603)) (node (lf 139104664527037) (lf 8191246189211708604484) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 52228882882575) (lf 98965710962740) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570860061) (lf 78073915924494) (lf 68723570860061) (lf 68723570860061)) (node (lf 13134604257418382426180) (lf 891789700623810572) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3260687)) (node (node (lf 11745435815) (lf 9372062967922403770396) (lf 11745435815) (lf 11745435815)) (node (lf 12953559217) (lf 891816085010481203) (lf 12953559217) (lf 12953559217)) (node (lf 13429788191944845590572) (lf 1062927585975828494) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 1106053) (lf 1106053)) (node (lf 101716705222821) (lf 9298239969427482083368) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630279) (lf 1112511166905303108) (lf 1630279) (lf 1630279)) (node (lf 110621361578709332567834670) (lf 8191201130125690634266) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 95117487743109) (lf 1144021518205829148) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959783715618958) (lf 9298185950421209350228) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16107815056) (lf 639585922467348488) (lf 16107815056) (lf 16107815056)) (node (lf 16980549845) (lf 846773495559323696) (lf 16980549845) (lf 16980549845))) (node (node (lf 1261038683667218440) (lf 1144030862041055243) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564823) (lf 846753699786547212) (lf 1564823) (lf 1564823)) (node (lf 68725718605853) (lf 639588121490604044) (lf 68725718605853) (lf 68725718605853)) (node (lf 70927023841393) (lf 999907977518104646) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 12953297041) (lf 136349106503776) (lf 12953297041) (lf 12953297041)) (node (lf 103916399665309) (lf 846766893926080548) (lf 103916399665309) (lf 103916399665309)) (node (lf 16040911075) (lf 693632416530776078) (lf 16040911075) (lf 16040911075)) (lf 3195173))) (node (node (node (lf 4630618117) (lf 3391851) (lf 4630618117) (lf 4630618117)) (node (lf 128655344124066) (lf 8855464070661142249516) (lf 128655344124066) (lf 128655344124066)) (node (lf 745539) (lf 108863664685126) (lf 745539) (lf 745539)) (node (lf 9372022478413690945710) (lf 8707854079378573721626) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 96217938911367) (lf 878304193461829676) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783081) (lf 135802302988339) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916741) (lf 8781388844198808289288) (lf 14295916741) (lf 14295916741)) (node (lf 2040053) (lf 8707863098672456384560) (lf 2040053) (lf 2040053))) (node (node (lf 981886983952621714) (lf 1144039662764933220) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526453) (lf 98415686975500) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 8707601870102859120652) (lf 1826911) (lf 1826911)) (lf 70926621089857)) (node (node (lf 29140078370853) (lf 139646433034264) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401697948) (lf 135800692932644) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16711983273) (lf 8781442890692871716878) (lf 16711983273) (lf 16711983273)) (lf 3424565))) (node (node (node (lf 4764852231) (lf 3473779) (lf 4764852231) (lf 4764852231)) (node (lf 15906250925) (lf 9298185932829023305780) (lf 15906250925) (lf 15906250925)) (node (lf 1810637) (lf 122057804218462) (lf 1810637) (lf 1810637)) (node (lf 1007733) (lf 792723702961012772) (lf 1007733) (lf 1007733))) (node (node (lf 11879456909) (lf 1116999922052169780) (lf 11879456909) (lf 11879456909)) (node (lf 1482931) (lf 846775145363636232) (lf 1482931) (lf 1482931)) (node (lf 9076798001593970114710) (lf 846751505326768136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 891816088902877244) (lf 16846119099) (lf 16846119099))) (node (node (lf 1548445) (lf 1144006673993547816) (lf 1548445) (lf 1548445)) (node (lf 12819325083) (lf 891790799531458574) (lf 12819325083) (lf 12819325083)) (node (lf 70925010329693) (lf 8781496932788888633356) (lf 70925010329693) (lf 70925010329693)) (lf 3211529)) (node (node (lf 125906229502117) (lf 954848888547246108) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325087) (lf 1062946276330856496) (lf 12819325087) (lf 12819325087)) (node (lf 16040943843) (lf 8191246159524894654478) (lf 16040943843) (lf 16040943843)) (lf 3309885))) (node (node (node (lf 92918464454791) (lf 107213927612460) (lf 92918464454791) (lf 92918464454791)) (node (lf 34637904994319) (lf 9372026958916594040896) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695943) (lf 7305541231908302716936) (lf 1695943) (lf 1695943)) (node (lf 2056371) (lf 8191345250811324891172) (lf 2056371) (lf 2056371))) (node (node (lf 116560313417874) (lf 1135014321366990912) (lf 116560313417874) (lf 116560313417874)) (node (lf 16443154597) (lf 1112511162878771208) (lf 16443154597) (lf 16443154597)) (node (lf 14967087323) (lf 8707863076682223829000) (lf 14967087323) (lf 14967087323)) (node (lf 1139548161054703804) (lf 8191345268403510935620) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10671579287) (lf 1026922979286351930) (lf 10671579287) (lf 10671579287)) (node (lf 68723839311917) (lf 738675004706947098) (lf 68723839311917) (lf 68723839311917)) (node (lf 15369789637) (lf 990868892426141708) (lf 15369789637) (lf 15369789637)) (lf 3408153)) (node (node (lf 11745419399) (lf 783718700582027304) (lf 11745419399) (lf 11745419399)) (node (lf 680003) (lf 999902477677985843) (lf 680003) (lf 680003)) (node (lf 139104396091621) (lf 7231862351899992031258) (lf 139104396091621) (lf 139104396091621)) (lf 3408201)))) (node (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (node (lf 11342749833) (lf 9372080988917983051816) (lf 11342749833) (lf 11342749833)) (node (lf 98531217785703672605851654) (lf 1112518863486812228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110621361574202983892762670) (lf 7305793443383040573466) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 918828891648401540) (lf 1116999920575774750) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737416622121) (lf 1135033558256894048) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698586323) (lf 7231817306008113594376) (lf 14698586323) (lf 14698586323)) (node (lf 16443416757) (lf 8707746005082144538672) (lf 16443416757) (lf 16443416757))) (node (node (lf 17044376608787) (lf 1135024766928781398) (lf 17044376608787) (lf 17044376608787)) (node (lf 2023575) (lf 891811141905858572) (lf 2023575) (lf 2023575)) (node (lf 68725718556701) (lf 7305604284502109274124) (lf 68725718556701) (lf 68725718556701)) (node (lf 70927023808609) (lf 8707863122861712195676) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 105563720745104) (lf 1117018061578109028) (lf 105563720745104) (lf 105563720745104)) (node (lf 139100906021021) (lf 891802890870874148) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911015) (lf 7305649321597894688782) (lf 16040911015) (lf 16040911015)) (lf 3326245))) (node (node (node (lf 11074084997) (lf 3260781) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 9298023799943902789678) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695949) (lf 1062970470351863900) (lf 1695949) (lf 1695949)) (node (lf 70926084202545) (lf 8781650062872800903194) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 927837191354318991) (lf 1026927928967725100) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 106114751766673) (lf 639585917299965960) (lf 106114751766673) (lf 106114751766673)) (node (lf 16443416773) (lf 7305703361494888349704) (lf 16443416773) (lf 16443416773)) (node (lf 8389615707) (lf 1062946277673500720) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569883) (lf 1144046259834699888) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711688377) (lf 738668407637180430) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 7231916387398939181068) (lf 69825498701855) (lf 69825498701855)) (lf 116061638510497148659564608)) (node (node (lf 88253503491431971867082756) (lf 9371657643955939688476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592315) (lf 1112492473865175088) (lf 4362592315) (lf 4362592315)) (node (lf 136354878750888) (lf 8117414147233648443406) (lf 136354878750888) (lf 136354878750888)) (lf 3359031))) (node (node (node (lf 13355786375) (lf 3408249) (lf 13355786375) (lf 13355786375)) (node (lf 12684992653) (lf 1144016568389795898) (lf 12684992653) (lf 12684992653)) (node (lf 15906480325) (lf 1071986465699643500) (lf 15906480325) (lf 15906480325)) (node (lf 811059) (lf 8191201135623248773156) (lf 811059) (lf 811059))) (node (node (lf 1450129) (lf 107214866546746) (lf 1450129) (lf 1450129)) (node (lf 1482805) (lf 1112496869227397128) (lf 1482805) (lf 1482805)) (node (lf 16644751572) (lf 8707745983091911983112) (lf 16644751572) (lf 16644751572)) (node (lf 70926889492573) (lf 990895280705208380) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14832607389) (lf 1080958478233501740) (lf 14832607389) (lf 14832607389)) (node (lf 35738222026805) (lf 999877188910473230) (lf 35738222026805) (lf 35738222026805)) (node (lf 6913024035) (lf 8191237151226128269324) (lf 6913024035) (lf 6913024035)) (lf 3195149)) (node (node (lf 8412526037914533249156) (lf 1144000075715379228) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 1071953475719815216) (lf 17114325151) (lf 17114325151)) (node (lf 2056427) (lf 8191345238716696985614) (lf 2056427) (lf 2056427)) (lf 3547567))) (node (node (node (lf 756683911430455428) (lf 107215269134360) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11879702695) (lf 116554675683400) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 8781280757807751200776) (lf 14966972615) (lf 14966972615)) (node (lf 8121131109) (lf 8707863092075386617892) (lf 8121131109) (lf 8121131109))) (node (node (lf 2080579607) (lf 13087014984) (lf 2080579607) (lf 2080579607)) (node (lf 417831) (lf 1071931485487259656) (lf 417831) (lf 417831)) (node (lf 14967070931) (lf 1062924287440945160) (lf 14967070931) (lf 14967070931)) (node (lf 2089087) (lf 8707863109667572662340) (lf 2089087) (lf 2089087))) (node (node (lf 10671546511) (lf 1080969473349779520) (lf 10671546511) (lf 10671546511)) (node (lf 68723570745373) (lf 1112485875318915098) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906676933) (lf 8781713105571002810380) (lf 15906676933) (lf 15906676933)) (lf 3195163)) (node (node (lf 26940786663433) (lf 8412553059507934543912) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728707) (lf 1062952874139287612) (lf 1728707) (lf 1728707)) (node (lf 8855504637150434525356) (lf 8781388854094412939290) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p29952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x59c0cd405d80b60172856c56503f6163c2de50a781a2429a02ec05d06413e162328f84a157171c30d47bda00a01cc19887bca1533e1c2f550a788ca0574852c03b0139428e25390a08eb71f643ad50a1898e1372042c2250107020c00b8084a13f0fec22e84b9009a104284ec5db050a08c284dc6e70a493d5602990048f830c0c3308f550f81078e10e832083b7078c00d81daa133018c14980bca12f0ce40795095893e1422849c4f90cf9424611383208f930c0c3ef87c8a11f27440cb8a2c8eff219c3bf50458bba4112846c68d0ded422e1fd84550821408e0bc9022a1131d5c3afc8670ebd421e1fd804d0825421676286df1d993cde16c8f36a10723b447c871f11e9205e40b884b0fcd42063709014a0ff007c05d4e359c6a35c409f8d229c6b04ec0a08e34a06f033481b4a1f8da61c3a50dc6e70bd9283e50d8a0f0e3e287a83ec45b09213df67be82aea0f70a3419050638a6214b4367869720c50d6e16c83d706b541e64c2897d0e3e260283bc2d906b541d614885db046141ce37086e71bc941c616f80f8a0df177c33e506d89ee4092835c1ad046941a617681d8a0cf127433e485590aa1982832c02103b9414614885db20a11e464148790a0c712d482c867ca0c315942f5505f8e0e19f23fcc8630ff14176323848e901f218c407505b835a077a82cc4010bba114a82bc5df0bba19f2813c291204d415627b8530a0a717642eb867ca0a308dc01080c0a09f0fec0208412a09b12f4295504b88ae12427c7c45b01aa3e3a824c02708a5411e2818132a08b06cc11b5043880219f2820c1ad045d40fe0d681d8a07b155c292503b85be072281cc2ed01f140de22d8f8ea06b0084809503388a208da818c3fb1fa13e4612d8f90a05f03147c8502d80b2032479c47d590961f52815c243048235aa3b3c7d90ecd40a616f80f2a007176c11b90030465204e4338812a04f176c3195025897a14b2811c291017d40862ed8452a03f096c0ec501d8522406e2ed89faa033039c37e501780b2031c05d5015805e4032809c5db046d40462818130a01f00bc048500d886a3fe2805c6b10d5a1532804c1ad0055401e222843f0b3a19243185005805e01d21d1c0f5074603e23c1c84b0f05400e0d6826ea00306140be8d8e9fff06b411b4ffd830a154a7fdc2451ff33fc40484ff78dce09340a085ed1e7e024a7fac55510313fce16e82db00553fc679f85ec9fdf080c0df4fed8b3a10a27f5c29101791ec641187b09f9b00dc7e64fe99fce08541904fe7844e02027e8c04b08ba3f427f2c4631ee921060bf8183064107460f381d08aab208c42045518aaa11242a84fe3889611442a746278c4e18842294fad8d5a0f647d6470f8d5a1c3a1cec39d0d9e1bda3b4c76910ca1d527f0c30b060e063a403c80708793f7e1e983f08eb321743ac4fdd8ed620ee433883a9fb716e4270434985a204841a44fd985a20d227ebc4f102da04927eacfcb01213f4e3b587e390ce1f8a7e8c4b908213f3e3be875c9f9b023c2038fcb8ece1f643f54fc98fe221743b64fc78d4e07423dbc8630f6d1f2e43587ca9f633ec41724fc58b2e19f27e1c4d10a9d3f06257867c9f6f1a8c1948fb69f7f19d437c4fbd87ba18c27a8c33d07a60b141f847bd840e0c0c7a887a28ea31d443de42e5859e0b927ddc6ad0d921c2a404c86910111e9e42887a68bf317e437d486190c621827dcc6950df10cce19986a3059e1a040db8fb78d6a0b8c3da885e9f6b12f407d4fb38d321be2419c85110653ec67d7811490a71dd408a47538ea6214c3304faf8eee1ed643487b49f5b1b5438747bf8ea61efc1814fab822a3ea61818f510ee93e9e33b83208ef31e9c42887788ef7167c190474f8e9e1dea7d2c2d90d5a1b5433e42f985ae0be27d1c4d90a9d0d1e16883469f43106466c4f9f8d921c327cec5d513f527f60ac81a293f706b411846fd89fa04c237dc6fd0cca1bea4e1c9c313f60d9c4fe4f9b94e22a9c39b8aaa9f3334446ef81411b813e5e0be8f9581ce04c27c9c3d30e1d3e460228f3c9f1f05547c6c04301393e2e26884269f1309ac2338045013d3e1e41e87e590ba1f9218ac31507e13e160b1809c9e67011c799442987fa10a27c1c33d03413e0601a823d01223dfe1568f7d8ebe219c3d7474b81221d843a587e508113dee3b18f799096205a7bbc3f30ada00e42044f758baa114a7b9c1b30cf93dc60e38f6f8fd21e76411879c869f0d3c0bd812e9edb19142e985fe9ed7015c7b4c27b1ebd3d9e23e84929e7700d479d80909ebb11ec32384928123021c04840d781ae3d727b2c64d0bfd3d8e01c8203085e014c03a4f6184c63cf27afc08901553d7612a8f3c9eb70a0c05e407f844a01fa7acc34104513d5e2658661101a3d5643488548fdb21943f64f538c7a17aa7a8c86b0f7d3d3e01480210b3a10a27a0c02900363d027a6c05701553d2e10f807e9e931164322847b09253d1e3ae8f4590ca1da23bec8650ef93d0e3bf88670ed53d0622a84129e7f210441187649e7b116c04f4f3b83861d843ccc85d0f313ce623e80bc893311142258490892f125c21f8498904f20a441341f18d5e07c41904f3787b21b541ad4f3589120302799c461082518ae356862b1e6307e42d24223864a0b3c0de837105c5084e1118213064107462ad85908397113c0e581d10055) (ReplayFast.packedGroup 6 0xa54190513d835a44f283dc4f70a592036144907a90170544073813489eb1d5c3af902689e701840318320895b13cc27a84ad10161ffa404c49b099612b4404880c8f471efc3d1820aa31b18cc2d38636a317012417c50bf87fa42fa8c4c1670151461e2bf840ea30b00f40404fb782a23eda8c1c06906414606073803d22ff12f407a44a5899a12928bec0a91e8e023a8bdc5c70c1a17aa8bcc4b5094945de0288072a2eb45640475173846208d40f7917187aa0a5a8b7c5570a4145b601d80d1013945ae2ce85bc84d7119c1358045014545a611e8090a2cf06cc2b15157a2ae3d328b2c47302da02b20e6c0e701e6073401551638fca40ec206516181e61a7c07a515f879e0fc280bc185090e405a7f5c4891fd5457625e80f6a2b70ce417c51599f9610228abc76b0ebe02428aac0f301ea1a7c17c515382ce1bf28a8c41f229f09c42c78630a077129c202903b01ed45361488236a297159420451498a0e0d6409a514788e63f5a8a2c1fb00e9450e12b85fea237117c88d512788e6449a85fc5d3217d45062c59086a27f107c7e4cfc91e9903f616f80f781fa006407b513d84ba077289dc4fb09fa41da89cc23d0406403c8449004a26f08e40485135847a403a899c5050cf915c641888230ae144c60bc90d6a25f01240ee802501e944b6231857d0aea424c298852d0dd23f02895c23d1ec6422480751298ed61db43af87e30eb2441e883900ea24f05b4054512584ba17fa891c25d220b06b410f910480f7084403d51218eba025288fc571105e1ff288ec43f089617fa3c9c8330f25446e2bf84c18982103a88cc0bb00c20c8286dc47521b5445e0708128a22b121c2a95113896212fc33e511189da04a2887c7eb221b1d9c047510b883a101c3f687e0a21313540875107806e10bc7aa81b90811441601f858103b9440e32785810bfd44061388f9ca1ff0f5483b50fd808243a287dc7ed0ea90d6e36b835a82130c84082c105021200aa87ccf45015143de3c1876f015143d636f86410be143ce00f807ca1e30f840ce50ef8b3a1092876c413082243ae258869b0aee19f2874c4c10821439e02f802aa1cb1b7c32085eca1c7134421250e187c20682861d0c30811437e2178406a1bb017403d50db80a23da27f3c1af1fcd43664168830a1af05147ca50d5898e108a869c4e7100d43460d5802aa19b0514859486d89da049a3e9c7d310d943160a28fb6a16701248625063909a1862828c58f0dfe1852813c02f011d105622e804b0829407e2ed9009890216743184fed80a202a27f4c245201d3f9e2bc85970ac53f5e0288f5e9f9b120c0328fea9f6f039c07a41a983521e4a7c5c27b1e9921ce0b68837001202a2110c5c704f6186a108c21104420c82438c48300ca02ea435c0510eba3d147af486988ba413a433c05f07fa4022432c48920a11ef601787bc90c70b64831485d807a3fa242dc045203d21660438fcc8e9700dc3a54857848a405242ac6811f6d214612890cc90970fcc8594845807a3f9a41bc08b1fad074635381d0905311fc7c545938d4e164a2cac6a70b2916463538590880f0fcc203440b87e6102a206c3f3081910261f9840886970b441a544cb8d52132a35ac6a30d691c16352870488470fd4211412b811604aa091c08b024504a60458128824f022c093441b87ea106a210c3f50841107e1fa841e824b022c09240ad811202b2170c2cf05c10b8e16782e285cf0b3c17340a78112029a057c089015d02a604480a8883b0fd420e408f810e023a049c0870125025604380948fbf122481347d989023fb23e9c7df0fa51ea63ef87a88e8f218c3a3474d8fb21d323cfc7d90f3d1dce3ec87728f8b219c3e2401590ce00523cbc8670f2d202e414880a8ff720a43fd478990521e220d4c851035120be428882e905b21a442a45d190d21742411c86910591f3643487cc8f5721a43d5478790d21e1a3c5c86b0f1507b641181ec903b208c43947d790461f5a402c84b10e11d2642e87488fe321743f847a190ca1e823a2c8650e89200e43288449003219440e466190b619823ffc8590cc11ff642b86608ba320dc2e8443d900610f23e3c80108791f163ff843c8f87201421e47a18ffa10f2181c7c706051e4e3e283028e8f1f0c18141ed8f4207b20d4c793035100563a380148e9b1d3400a47498e9200523a2c74500293d3623780891e993e7e3568f9e9f271ab47c9442d87fa10b2212c3fd08491c2e356870a8e271ab4389470d8d5a1c32252c3ff094910461fd84108e231ab43884f318d5e3cc22d2c6af0b49088e344822288570ff4215442787fa109a2b1c4010ac5103e1fd840e88270fec2094f4f89023d3a26bc6b109ad42662449098a19f11f480b4f9d84ba3e72799c3fb1e654336065828302f202fc22589faa197129c2964f5b80ca120c7ad50c98c361514424c8491043212c41050c784a227ea862c32105da03ca861c7e30ead430610c81dca17f1204229509389f6424a7e8c3fd1fa1402601f90089f8711fc7e150bd887e1124296484d9046213285dc5770b0619f220ac3fb0972105285cc251050606b411789fb0896177c1ad80bea16f1c0430d408581b2021285ac04903b902ae02b808907ea1d5c3b587ef00e601d405480ab083a04041e481e50f7942ce01b824b0ada1d2a858c6cf046942be044876b0152)) (q (ReplayFast.packedGroup 6 0x4c26174821d03b14c1e3d7875f0ca63a7c7c78d61005e45a47355305819a48d2981d0db04f647527dac4731f694c0626890eea5ff058c04e51d5a3aa0ab297ec1610086027622d80d501394bee0628f90a5f3113c31b5117868a445a97bc86302694b661f292d88187030c97ac45b24f14bce11c823b0142056c76452f1847227ea977c5db0c6d4bb623f90e2a5cb4b947af52eb888a08d2945cfd703ca0144054802f00e603fc1e4928aa5d3113c01552e78e02262a832c01720c94b963b8884d0c354b8e23a8f5ea5c311dc96fc05f08513cf601d8f3ca5bb155c78352db84f63dfc04952d98dc60e1a075c0eb02ee04c296bc2f103b14b5696a8239047a27ec73552d58122024c01a81411cd63b24969c25913f54b4603287d8a59f04f409252cd9ef6024a965c2690baa4a92964c5890af619f2864c0bb017a059c13890c8a3d7110c8f552c786520b9a962c6e70b8e3fc2961c1e7258106ae02482f103be009416d81ab21654b062ad8592a57f0ea437d52bd86a208ca824c50706aa412295dc3ff01da1414098845302ce11a405452a988de4aa295cc64d08b2124a95bc75d0fda014c23690a108394ad622c86f302be180c29885890af6424a959c0db03414ac612e906aa10f115484352af8b8e173c88f515180ae3d143f691511ebd09b6233826d01414ab601b8406a557115420750d98ab6172c86c8fc6a5531fb47a28057246202a491cc4c724714a9e22b848ea54b06b41a88234a54711dc24852a180a6107a94fc24501214a76849852aa19704e4865500d848a4032886c525221a206a94dc0df092d48de91b809485fb0614438411b9f9e023a089c11b05fa044a852c45b2149460e0339182a31703dc07386930676462c07a529988c2104294bc8730eb94a5623b847909ad4a4e0c48136a5231c0430a528f88f64172946c1e525170cc47d55289827621ca943c053085e01ca942c46d08394a0e0d681e0a503416c13744db89a2136a93fc653091d49f63d382e6a4f701942418426a1df120487748238d6a208c42f5049a09204d293cc479092149de02480f924eb00940ef5273898e49c623792309f6b05b47f64a2d930e2634202899282bb11940ae80a09453059407b4a2787be1c42351c6a3066a03fc3a34a2585ae0b747da4a23a4c2351a510ca21145a28941af8a28944328845138369144528861b18373144149be79b8632a4db00dc048526b8b3e0a2c318526985160a3c19048738efa3d14239887289bf1ac435584dea4cf014402b8c76a2eb00dc8ba4107820e00aa932c2db0366424a925d24b1a79498e126824b1c9149869308e93048e394a930c241047a398292fc23b1a6d497602880a6a4b712ec84940af80ae11bc0574d2d848a08fc1218d2ca4b300dc7ea8406a4af114422492558d5e1ab4316525380ae014465f525180a201d2927c01b0469493609d8092a4970924695524980ce10a2923c04901e5491607280f28e970fcc3a55243855e47547a648379e8620da920cb671e9a30c291fc75d012148f602890f9a1f21d7291dc2450c7a17b291cc1670a9d034601d80d100f948de7bd85228a6b015c20f452f8a5e110c29a523588fa1242919c7010a893fc67f88094a463015c20e522f84c648b62ea8234902f205c293522b8e0227a2914c1790175489e17580f280f7036403d5225888a110c1a89223826a48860128234a43f014c20e521d827a486e01b808ea433039c1a881349f5f0b9c7d78116a42f079c10452158b660772366c02b1fe607cc19046cb8d961b342295213802e00840f05211852a060c05f520f80be1f62906c3fb08ba114a905c5db218d482636486f4a40f115c24a5077879a41da902c065090602f2901c683065a0dcc172520187ba18a47cf43078d321b3c83b830707aa3e7417c46238c461c42313c6270e1947fe22a904ea3fb1b2438751fb88ee103c20885a7002e10a281ec64d0f57116424747a589ce40f2127c08902da13c48e880a8840f081c12787ab0f4947e68948fd6a3ef00d485cc24b0121214642890b8a3eb43642c851f380ae02a28f8c52d0a6a139436d91ef8f4220e42f651ed88963f8c2a683df0e191e9e3d387b8a347468c7ca51eb88a217fa8f4c14b09fa14b28f3c2711e994796228852ca3c710f48f0cf790a413e5e0a28f96a3bf032c0bc819aa3bb1d243b05071890e061405d479f8f3e210a0e2c797002a07140709070a3b700bc2f591d99e7e02428ebc4ed0f8944560c29114a3ab3d143d651d39e8a46fa8e8c773100d3f4e7e98408a29b176c8a651a588ea4692831d0630f85473e0058074a18710bc01990c2a39b1b3c83b51cb847e171c8e290909edf3dbc0e151c98eb601d28e3c18b0175430e7b1856d2185467e280919ea38b15543e151c38a02114a8e0c0390ada10328dfc05708de02a28dec4d5084d46ee01984072373129c07a51b789ee058c81251b584f602b28d9c05f10513da623a8f68a36315b487a51af82ce04928d6c5310a5a1a5c365867ca3570194414c3fd105146a62538406a34f1b541ec870c904f209c3ff51a582ce3fb28d1c3d7026946862ef9112a33f177c229519d8c3221343b8519b8b0e077a8ccc04708c212e420850918ada3d4e2e38f52842b08548485197835a0d5c11b519589ee3f928c9c4710f4146468ac8094a31f101447742938526) (ReplayFast.packedGroup 6 0x10242178ed707fa11dc95391d08fa7033c7ad458387fe410a2bbc6451dd5004e3e980470026035c74b449fa2a21d52009d31b0fa6011c88d8ee91ed63ccc94c8e650aca160c2bb823f04064c94775801308fa4c0c6e34013a2363ba4018820300261f4c2308c0d18124682009c5c7047e303460484e5093e19f428085071ea63b9470e883d0aaa11c404587990f86004c0e153258fa61184947531b8fa6118488d8ee90c7218f477590e388f6123a828c47f09a2438c82885508fa74c6c74b80df0fa54c6e88d8ee91ab200bc122929f0eca155422a905d1dd64c6c7a951a187f6114c82c91a08fa735649928ed70fa639947b5c587210d1f4e22a8f5d1dd611b488d8ee90b8e00bc12580910eca1d742aa8f450fa6124c31c86530bd63a5c2b28f6b04063e042098dc704e2005c79c47d388fa1f4c6e3532588aa4a8a991c3f509ce11ac3d053218aca103a7cbc5031f2d4a362738526a30f117c8c351d18d961be27b7c5d50461057606a815c86b711dc7f2412d825a0d6a605cf6f0811301e23980511ebe09c429b91d11c3a3b3401983f30112139c60387570ebe1f8c3e284070b8a129c0a280e701ea006c02193211ab1301e23980511ebe02a40b783c91d9a00cc6038c0b25194c86048823904614a3603a928d00e548c62179230a63f438c2d3848ea47b134426e51d1814a3b9491e914b88e602a22e9c2030066014403a87570eaa1f8c7a28f7721b63ba477585d30c86474411c823d1ab2119c8a551d18066080c02880750eae1f8c7bb8ee90eaa3d1486d8eeb0ba61d7c8078d5908ce098c8a5d14b0bfd47268e487ea8fa740c476f84550fa649e477284e708e63d747758089263e194c3268e971dd2171c24884771dae0fd48e88f6aa63f125c3e9c45501aa036c06f8d5919ae3a5c3e9802f00a202443ae8f451ed24a3c775531d8ca6125a8c9c4e72325417623d845520b94c6e2b284c0a283036c82547d3848a08f477491411cc91c1602c807c8c6b0f1c36283470fa61c12317c635089618ba98cc0e7025d43461fe806921a1482e269854e850b0a1490553178d120b9298acf3f0125082e037820aa6270cdc988c69905f14c2e3608fd8a60f0f74388523d9b8e05b47725027a47a409a972c47525c942e601b90b91f964702979d1dd01214b3e27692cf1f9e024a27ac02f00a213d403a52dd86761a4c17c515188de454296dc7d50ec54b56387862c886710cc05452938eb201c290cc6f30c0121e643c802aa35f0cfc7ef506788a2272a79ec0d31e7940a625e84dc983300f403e400f801e337c06d80830c72306423e8dcf08ee3bc423d8f050ca63a7c13d84691ed61dc43d8843f001e337c06d81fb043e0ab473592f31f02358260cc647183130760fc82969833003c66f8c191dfe405c6e786531d3e3c1413d80db0c7249e4041845b03f635847c0821f1cd530660078cdf01b6412c77c92dd001e337c3238f051e0e14dc06d870113361c441e983df2565212630e88490a8520963b98824843700fc174821b03b1273e156832b055d273676482411ac1270601a91688e8f08e480e456f8de219f2007c6531d3e3c1c2b783e51d92003c0af83e10c8e3c143a38dcf21b61dac3af847504f6014422b8f8f1ac200bc31c8c1b183e270497285c522d202447358239035a08c411a92a5069a0a5c0ce81a30636122c0c784f7261515be3238f050ca63a7c3a38dcf04f64c1c31c82b10ade0aba4e0c4571836307c37f87011dfe13dc23c854d20b214c429686f10dda419a411c4f708f2154a2b7c6531d3e3e3c6b082411d9208e42b747b388ae48d23a3c00f0d17115c982432f864220341a6822e82eb080c11e82b2801f4c1c3298e9f1f1e358404386391836307c77c800f1d9209040a0900f0eca1d743b187d71e8a3de43238f0521b6373c78383e50dc64b6415982af07161e941a281fb040609c416f8eff208a39ac0d6804903be08dc2c285c5089e11442ef867d01d200ac0328ef107ea11b43d084ed2526389208dc351025d003e77c86531d3e046c007820304b239aa007c6531d3e3e3c6b09307047218e415682b3078209c480787631ef21d843ac875d0efa1d943ce835d005e021c60e8c1904b239ac4e088231396389409e84ed065e08dc809844b0b8a3c1496d82751b9e003c038804f001246bc060400f89da1df419689cd0e8e1efc3c787b30d1606fc0078013024a1e8423881748d170b9434586850a4d273607180ff0249272e0a79218904700bc41149c184b239ac11c802f08a213941978237104700940d2801b10450cbe1f0834506a20e6c712813d024e059c0ce411b9f1e358477c86531d3e18e4197844d08a213942b7811b1f1e35842b786531d3e00bc13889fb04624b547358025034a006c3b2823d0f3a208e0df81572051046e08d8f81002e008473582f103b216d4909456f8ca63a7c0fd82031cd60bc4024903e82373e3c6b086531d3e00bc31c8f811cd601240d692a5046a00ac712834501c204f408d8128865f3e3c6b08ef9260e194c74f8639262239ac101823d0566055c90c8e25027a27042da85af0b72272c4e689cf0ab60cbc33f88230add4c461788049035a4c32987c06500554c1e9838f8f1ac200bc3298e9f0f5e1d7c0d6809104823b2411c82f100924c360f085b503b14c2e298852d08a61bc437684b52085))) (q (q (ReplayFast.packedGroup 6 0x1d7409c814101222fbc11c9225251d2ae604487d9157211ec1f982cd003e005c02783d702722bfc8c186470b3a0bf4597c445091d2bfe323859d0d76425c2e04ab98d6243ba4e3c247038d05ee0a2817b26320f340ce486781b6306237ec13d243a3f3c219c2d505a244421ebc2d505a600dc8ee921a85fb3ef431642118fc210220fac2fd165e022416a82d105a62f7c61083f3006e10cc90d875d0efa1d1402b805118662bfc23b81f5171e04a427683d683eb2f7c61083f305fa2cbc01b808905aa0b4c219921b0eba1d1402b8c3308ee014457f804f03ea310c07387650fae08440a28ed705a2219c4e38ecd175d07d60a892e108ee2ae416681f488670bf45978bdf184200dc1f9808905aa0b4c77587490eda10cc5c786fd02ce02a4239817d18991bf62198b8f01ce0bf459781390dfa4c646218141175f0d44601443385fa2cbc5ef8c21006e0fcc04482d505a63bac3a487810eda1d143ae8139243a04ec6218c0308ae10cc0b68c4d08f241543798c5d09223b7c5d7443385aa0b44219812a9dd70bf4597805700a230cc57f8477007a3bac1ebd141188507d6213803d07fa039c27e86fd026a00ac08583d703ea21141904eeb95720b3409c813d02822e3c60180e7069e036c913805d00f93ba602590e897bf012c22a90e88237039c08d4baf81be2f7a03dc0e7026a3e541eb803d01d601ea433c24b10ce2eba66bc9cb06a218042ff91490a0a08d434a8f7298cf012496b486985e2491a3eac2d3059e00d40e3479ba55a432c90d443987e6216217ec2110086055422d80a28423022417e8bdf04222bfc028843904720b5416982cf005e02443b2875d0f3a1f5c3a283f3184209441298257175e300c62e81c71d9a159420a8c4288c3054480c443984aa2cba108c2fd17be08441288bae84230bf45ef846105fa2f7c12a8b2f006a0844621823905a60b3c21c87650f3a071c2b2856d10d2308221cc2fd17be09545978035226d084617e8bdf04aa2cbc55c82cd04a22ebc21c8139028204f46018b8f01b20fbc01e80e70332489c1a781770422437221cc2fd17be09545978239006a02543b2843908c3095c62e44398fae08e4766825318050bf611c8cd704be098c12d8c0318ba2ebc21c8aff0076319c17e8039184211848188c430822129c3cd813922d91e6e37382d1059e0e243eb87d5103220fc293843b0bdd0bf666b826318ba096c5d7823904be300c21c8aff18ce0b4c16781c705fa1b9c8538c4285fb1e6c3ea82d1059e0e2409c82fc98cf15942b68c2108c2413a21cc08905aa0b4c02880311dca1e543cc8745107a0fcc21c8c211e6615942f5864118cd335e11c8089165e335c57f80511dd21d948074ee9805e08e43ce87d71dca2ebc12c825d180631747668edf18860fcc84f8c209dcb0b4c1678fee99af335c5974ecd85a20b3c0a086e70711335e11c8ecd175e00fc66b8c3300be036c03e4cd784723b345d7825d18ba02241fa80571dbe335c01b8c209dbf0b5416991dd253d3b3604482d505a600d47668c3307ea015c9794ecd806a0b4c16784771d9a010461080910eca1e740e3856d1daf40f462e4ecd80be00d416982cf01221d943ce81bf03f6020274bc23f2121399627b852a869f05241a74e1d82fa140c0a481309b8f17541a6823299af115487e422788ae4a8a009c01319ae036c1134a2d88f24a9a113c01319ae00f41138a2c8e0b00f406487049ab3163c86a854e981b09ec7c042279f1e35646068e970026335c70e821f1cca08f401a8227007a01f400f8021009e01648aa8dc7027211bc04a875d1e8a3da47af8eeb04e23d242ed826f04613876009808319ad3036009808519ad302623b8426980f11948db4a2d9dae017c03e486190c21f3a2e9c02904610bf606990a4850b035483e401380263e3c6ac401380263b340198285085e3b5c23b903d1dd20bf406680df1b8e3a5c94f875d1e8a436c775864726024a3c2ce8ee5088a18c423984f984e23f5a17ec0131d9a0a142178ed708ee40f4774808700660fcc24b904b0c72191c3298edf1dd63a5c2e3929f0eba3d1486d8dc700ca0bf490284291dca09c42c784e708d311c48314285850a004c766803308d23b7c4288dc709f2174c23c8ee5180e1dac3af87e3012208e47ad45d3850a1eac27cc64d050911a6142845908d2371c23e80cd0c9a1252234c15909f23994142845900263b34019864d0ba63a5c06f8469092a1f8c8d490bc90a3116498244f9850a11640098ecd0066303460484bd217a14bc29686e909ee13e427e92c91dca3874326920723d6033411c8dc7012215de7a38fb488d3014422c90af08d211d42bb8494850b004c7668ee9109639945168139050a3b7c22b91d1094e214495642859dd228b409c80131d9a212c7328049027a387407380f5094e4ab492c87e1048a3d1474b80df23be0a140cd8dc7234a3baa428d2590fc6091474b80df050a21447758dc708ea01448574a2d80263b341f9921b10b245d42b284a70eba004c76692991dbe1bec26e931b087e110c9928dc7019a262428c8a2ca64b3d140098c071dca13449548ed6a6371d747a28013251e4c147758dc7256e301c76b84d11dc94a66253845702b24746297852d09f61bdc34c80f6a1830124860504383f6159485a4f5b88b2004c76680330baa17fc30085650d2a) (ReplayFast.packedGroup 6 0x10fc56786010d9e05e483b4b7788e242da583c47d25712b56073814f0baa335a567c5d505061804119839305912b2e01c8c0a958b09349624ab7864e3eba55ac46f23f1093e239824e938f04f496742218c7a088242ec0871fed21560188ee4908b11bc918467f8cfe1ad23eac24d24991e5612292628f0711548fd426584ca440a3a4c2cf10a9190e1308dc68a6b11bc29a45d78d024b1a252c25925490c1e1cc83068857122490843d789fe12921add0a908110bfe1d293128597175495842078bba459a0bbc5d71fcd0366225860080f7211c30d401580f609842ea82cb040e036400a803707e62f1c5748177170e30b40fa864305fd081e03d82610baa0a64327812301b201ec1ae85e1002a00dc1f9808905aa0b4c57480510e8a1d743aa87e1201e081c61682ff88b20bee23b848e840f00dc17d82ff085e441c103807481b301ec13085d501b20b2e23186f3044b1934300412b9e8604aa0a8c03710b9036603d8261220a036400a8037178e05440bb8c2d00be483c0fa8ba322d209ec3ae8f4522ca20a461d4177802a00dc1f9808905aa0b4c02b846f0e8a1d243ae827122d210aa0a8c0d9002a2f1c03d82610baa00dc0528b89254a0d4495e8ba3046a09c40f991690eba3d147a68c2d241e0a5c1ed814f263104a64d589850e5a26b2091c4632431036603d82610c9e089406c83ef059501ee0bb8129024600dc1f9808905aa0b4c1eb879500f608e412e809102a21d741fe874500a22b1427e835a80f717540bb846300f602943c185811f3a06b49588f6d07aa0a5c10790b48f070f5c3ca85d502ee118c03d8129024600dc1f9808905aa0b4c0a8878301221d943ae87b10f3a1d140288acf158a2b2c27e87d5217e15940fa85ff04f618e415783e5160d1e560bb8123006e0fcc04482d505a60b3c422823904ba1e52422d10502ee01ec0948123006e0fcc04482d505a60b3c3c1879581221d943ae879d0e8a013c01e884502b202048aa81fb01ce06fc5bb47838482091c5c943d787ae05de03d81290246005401b83f301120b541698b89178e0904048875d0e8a015c0288c2d02ee2ba23a4c08905aa0b4c3a4876d1ebd0f5e0948123006e0fcc04482d505a6015c23787450e920f5c3ae876d027202447a680a9048e09c40b390191f3a2dda03dc25700f5054601b83f301120b541698ae1173e014412392f280f704a403d815108c61e0c32781230baa440c2ff85650e9a2ddc5cf84fd07fa0d6a0a8c015006e0fcc04482d505a62ba402887450eba02441238ba3035a1604860407b84ae1e0c112879508c6193c0948123059a17542ff91030aca1d345bb8b9f156a017c0a884fd00f51d3601b82470e9a02423cac015070a30b23c1c03707e6022416a82d300ae1d143ae9137025200dc1f9808905aa0b4c02b87450fc21e543c18463010a1754327803705a60b3c2ff91030aca102421789c715951e0e01b83f301120b5416980570e921db43a287e10eaa1d742378015010a2ba47eb910704e210ae7ce8ba2825304a45dc842b00a21e0c56a442b806e0fcc04482d505a61d14215875d226d1e0e00a8bf302462e043c0c151230110ae00a8bf308c600dc1f9808905aa0b4c3a2842b0eba07d48b48f6d0b022e5a094c5d5002a2fcc0918b8108c62adc01b83f301120b5416682d304ae193c2ff86010d2a15d4374867d02522b54028874907ae1db409c92ba8253193c094438580be4612094c0dd092d048e00a803707e6022416a82d105a6048c09c813b17e604a45fb847302da13c409587810f061d243b1876f087a01442e28ad5007a02448b2823904e208c4012917e82530054091813b17e6118c09c906c824700541f9808907ae486c028875d10e6048c0948af1175e30ea094c015189a46cc574412385aa0b4490d875d0efa04a4272812302ce1d943eb808907e60f5c02b8015059e2fbc616846302b2067429883e10db60e12626c47f07fa4652621c4fd029614c2619c4772571308623b92a698070f3c14b4baf81b6089a55cc63d0c3121768b4823d0e9b1d943ce87d48cbf17543004177859a05da32ec3fd08ee11647ba442b81120b54169874c802b2ae400a81f508ea00dc1f9808905aa0b4c32f87490eda02a40b38ab907e602241eb81390cb907361a89221025d05de02f918507fa00f4073814522c20734079884505f20d3c21584d502ee043a215c05f108a21740f886b108552e1e04482d505a6014486d87490ed92ae600a81f508ea00dc1f9808905aa0b4c55c80510e921bf41eb876d0272050486d80a902ce2be45bc811b17712ae655c8ae100ae2e1a5c7c55724552e1e01b83f301120b5416987490eda00540fa847507ae3da40548139159e059c57cc0df03352ae623b8ab9207a2be255cc6fd158a00540fa847507e602242e38ab915aa053c4e5835109ca140c98c87c515e2059c583881f15ff155c9194ab98282093490d92db1d991d363a4876d1ed1197e027886680ff037403f40158bc6005232ec0db0335178e32385d181b6125a00ac6fd0c0a00dc1f9808905aa0b4c55c805708de1d143a483d70eba1db404891f302ce00542178ac521ae110c947401585a60fcc16a80150fde1d143f0874d0cba0bfc32f84070812107c28a8591100e20c42f185d095731bf401b83f301120b541698ab9170e2b84028874507ae)) (q (ReplayFast.packedGroup 6 0x9400d80f2a68b12f485e92a6a687039c0a280f2a6830fbc0d1533f87de037c0d1533d896648ca99dd1490df14ce6678813d1949047e08f874494331c0450c52338baa03dc1838235004a4ce2505c47509e205b49194a01941628443928a00a673006c07a53378d5e1aac2e0533585ae0b6c0ec460d9e9a183429a533388ee10a2998c0f923970b5c8e5532f8dfe41e43908727132d4cb616c82db046d42ce0a290b2a657057c95253298dc248c228ac515080d032e065828317114c9e0be8fc2a3b347642f8524d8dbe4932992c4730f414b3e23892cea63b1b7c918531b8ece403a989c59d0fb21204877916b0b82133c2c286bb20a60bf48c152f39f86061c8c1518ba316138a977c021003601f296dc43d25b33de429352d7830e153a967c6df0b8e021c1f9855709ce478e8c991e310724b2e20292b0a58f19d437a52c58af24ad295dc39904694ad62cc8206a563171c31d85e8a55f056429752a588ae14c294ec6e10be118be356862ea533037c98e50c185e24302941c2191ee9498e27086bb230543760ac84bd21ba14ba859c0e7216543068608c66a4b713dc9544fe78ada3f9c7bb524d806e3fe2918c63b20ed411e0be814906a2411a13ec47500a21d743b08f450eb202a47af827d00e5476601b91d8a457460c4144517810e1fa43f087eb0aaa1e843b385ef0a2e0252562c13902ce067a3dec141158915862e185c10ac2163213ec0ff079209f43de52258ebe1f8c3cd4fc18986138a25dc4bb1f813d2e35286a70c29371e1788dc6819301640648f4a8d431adc17b84c30d41413622b904c985f10b4617506f846e41148374e6588ae39920d5c157035512b627684ac8a5f12f4297521982b214bc0ce82ff01ed484635d8342a26f12f489b52078dbe3fc28f5d1eb09c547ee2178f54a073012481c51f990861d9c94f45cf90861d9c4e044ef8b9e13bc3d051f38d6e19f28f7c6090a8547ae24e84d69eff3dfc94f51df82b214ba8eec15f0a5d473e11e8e72a3970cdc1904f4b807e3d2a8e3c6bb09c111a604584f108d146de23882cca35312941a881338292114409951a589860bdc07c50638b8e418a8cac5c704e2163c83151859fea17c20ccc0bb003e03cc19b8198a153090c04584ed2151154635886ad0aa1460612186e70be145b6253852e85d70bac1a1516985222e2210ac2150105459e3e28846a28b12f4271486582f20d4443251439f2e346a89bc15901e944660ab82f101ed44462418428a20b17349575103846e08c413790ff871e0e6c0d1411b8292046a87ec17f101943a635584e0a1bb4c4407b50d58b8e464a865c16708c143060129246a17f171c23687a0a16f171c23687c4959700cc7bb856d047e080c3f58acb0eb6473a7abc4ab09523d5a857c24321531b9c76f50a587a61c421ebc4b307ad28a625e8a28a123133433e43d781d20f5a2b1c80d046106be0d78562a0ff0d141c350778b8e17b2836d0190bd5419638386d8a09f03ec01281e08ae3156c2b88590a03b102480cc5651e853fde24486ad0d5e0a44977435b8b8e18f41ad4fef875a077a7f3c7e90aaa17c21adc0390ada08fc1ad4fcf85ae0b6c0ef4fcb807a039407a4fbd829e04d27bac1ad1ee93ebe01580e510193dd612c8c669ee305942964f6d84b240727adc02503b13d0e12c874c94530bc4514442d890610b250dc24314353bae243818920fe04da772c4050a4d3b7e2e3863d23dd3b5e1f991ca8f3f06b476b41e3841e078a0e1c0390ada3a5c3cf81c29daf0d4412c822e989b12f46264ecd8aaa17ba6e3c0e7029e491a166c08b05990ee61a883b899af161433e4c5d8ada08fc2f54c4d989a14b43789092989b14c492d852e901713f44054c3b80b200fc7f94c2d809e45148324b59806e04f455f8b499ef602525a1c061238d2afe276813d0a492ace22184510c0110b635786b100ca10b2434c8690276050471c48699c3604f476e4781812a3f2c20346fd8baa450a0c5c0610316134c072810e87071abc21640d9887e03621c0c46d243d0b3627887a082a30b5c16c83ba81730b7416c8134802b02e411c803702a202443b287d70f3a005442882d1059e09741308b3f1692215455f82cd185a0e02166c14102762d643c08b3882a3214405c801504ae2d0a05cc851002a21a45ac845901722d0c37e8b4904822acc16680370baa02443b287610fae1f941c186030aca05442068b3f094e16242bd929c87070b4416786db070630b61f28b6e90d302e400a885116861bf45a4824105a200dc0a080950eca1f5c96c8b6e8dfb02e400a885116862acc16682d3059e00dc37e8b5908c61bcc0af85310a5e114425392b50c062cfc2b2823d1ee2103237ec01510a202e45a182d505a600dc1f980870dfa2ce40a28c2d01ce02443b2875d0f3a1d14027886910ce2afa434c85510d22cfa616c23d25962cfa605c1ad17252fbe27e89ca975f039c0a7804905e203ea5cfc0c9160d2e5e2839132972708d487f8230839b17540e64ad5804a04ba3a6c04905e24a0a091c04903c102e632780b9002a048c5a485d508b217fc2b2874d0b022cfa091c64f0172005455982cd0baa048c5ac86fd1672053c9128ad49713121c0c280be970f007401481d885d30ba40ed4acf90824462164c6b102160c8205cc5d5050608c401082330c9e033c05c80bd0592) (ReplayFast.packedGroup 6 0x80c01789c11e761d840059292a79311cc27c51c59cbe486a8aacf4d1f1644fe138901b1dcd42fe29e84f89dc718cc31682710b1e44fa770c653019e125a76cc08321e645540e780f29da342642158ace9573171c2388ab89d8f0fd485f4e9187f611548104e5f9f2e4d8a6e0c45501b649e26a9c031040601d2668c5c7238a3d4a27cc4f91f1e354a069c0d309252fde0628f5c893f3d8c217849e8a5f031495c44f99d2214bc76c8ec719a200bc7708ed109f211f423d8dc11dc6436c3b5875f1382023c72f8f6b17ed3b8623b84f989f240f477044f99d8e334401784f91d2214bc76c8245253e1d942aa8013263a4f229e8c477207943360d6804907fa11dc22986d71726039c868802b00ce4332763d3d127a6023427c8e91053214bc2f0824501b6004c37d8f5d0c82258c771826f0b8e3dac7fc80371d8d48ee2e3923aa7a714bc76c80130dbe4f4677093cf8c9a17429cbc44b0bf913e622c8ee10a5e3b6400986df09f14056217915089f34e5c771864708b23b8474880130c8214bc37d8a8f08b6354c12284551d8e00dc2228497019a036c6e08cd1253e4054217875d1da23d1427c9008a72f11647708e9108b6354c22a8ec7006e14bc76c863d272d3a4694c8e9086b3175437e82330c0215f41ac86f881af010c06b5395849618ec2e39394a79b115424853cb868a0b2a297c52f0d163702297c4570a5e11d49e4d28f1dc54506025908aa06306b49ab452f9f1e354c0ac8f9908ae12f481890bd0a5a3b1c94c8e910a5e4504668452f89f60564297915d0d3212f402893c90eba3d147f68f5f02ce09c490c8f9d0ded4f2601b900f04724a7c9198ee0a36b11d48da4f9988ae12f48f44e1789721e0a5fcc45707fa11dc365903d0ded2fde763813919a2142c09e8e1717f2385c046813917ee11bc7cc4bf9885e00cc20384a723152fde70b8ec7085e014c01987e10fd63d143ad8073200a023409c8bf717f23eac7cccf9902f203340cd53c78dbe1b9c00951cf848a473a879c01921e541ae12c906aa78b3e9c38753c3849a090475f5239806a0242057c443087e02bc91c9270a7830e9c1c8c39104693fbe7f781dca77f18a4930c3dd0e191e563ca9260a77b08f41228e78a7774ecc00753b9879e0f6c0d053b787aa08d29dac3db052d29be38a871f14dd0ade15b833d22bd4d9e01b936701294ece12582451c95443e01b910f08194ace0078d3f047e34ba15cc0db0106125c15c81ef256616e432385af09c2138c14b92e1093a405c867817f09ad4ace1e783db256547568ea8f5ea76301d49d7cfab22ed4eb63b687f10ed61f8c217884521464ab29d5c3ed0345141e05d80bf002e07dc0cc8ace86ab141c1aa53a993fa05648ae82ff0a5d4e9e0288f5f104a150a9d2cf451ed13e3601b83f3010e13b47c647a789da1e9a7c6c7a10eba4e4a13ec75d1e8a436c13e416182c23e329d1c5c70c7a286a8bcc75f272506260c485529f5f00bc04a4859835a3eba3d3c13d010e0fcc90e885922f245d2171c2e30f4e08229d0d3a1048208f472c53a19d16091c725539fa73e4e84536872515554e86391873b14f54e7e39b87350e3a29c29cec04905e207829cdc71513054e66997899aa72f004c2e38245272b1b7c7fc46c5817a0f6c05d43478d8a0d1a9c9c13d011d4e4609d82410129452e028914aa71f110c24a511180ca44428aec15922b94e3616c82dd02f20514097538b85ae0b7407953898b3a17029c3cbe126fe2d129c2c2db05ae01240ef426d82b609b2987c2db05ba0ff498753838eba21cc5e8538186220c3c9c0537d84e209ec9be53818baa0a5c996537f85b60b648a6537d85b60b648098c5ea6f708e4916c2db05b248b212dc25b12eb0c4418782db05b208bc11a85db052d25b616c82d712da25d41b48982a6f32c041018bb0a45f0b6c16c922ea3a70fec0238ff2a3373d1c90d5033a06604da52cc03b14b1095612a815ca1cf474c3ae4eeb85b60b5c8cd4a6185b60b74025802a94b30b6c16e83fd21cd293e2818eea917f016445f415382a6293a059c0b32659295602f8c18949f13f405c4a4b85b20b5c5278a4b14c20d7c52a4a4b85b20b5c1b183731495293e16c82d7149e29641b48a6e9f7b110c4e5435581ce0d547de537787e6464a9bac24d26511a7634e867ca6e71c046bb40ed899e03b2177c2ef0b0a076a8bcc75d0d0e12a488287a081db03b48bc5367a6ce1d82903c63b240d20ae3a9882b0ae54dc638089d2a6df039c7de536d8dbe4ac245fc3fb00823fca3c2c84d0f0922d645a81bb117d4dae33a86f6a6d31bfc2a64b43890e2d0a9b3c7e50819318e62f8c6306413efe3348fbe8ddb1c044cd456f8dda15ba7d3c66d1f4d413e1788049209d4d960ab86f30a5d4d8e9b1813b028238da9b1ce19027a3b6a9b0c3ad01f14d0606f93408f37055c0d1421788ae496c3ae87e10f35083610b820d0641413e20484070aca129c8274c0980be3022891d1231b414d7e0768134a6bb1b340fb8320a6b7017c4335359827a21ca9abd0b11725496e23c925a9f570cc40288fd7015207947d5535581ce051409a535384ae18027e5c03d1f9603ec16e8320a6a313dc0ac852ca69f11e481e4b49806e05045a4934ca683055c9a0534d8dc61e929a5c64f08b21bf27d5c0ff07923eaa9a4c64f25353dce7b98b92a68f)))) (q (q (q (ReplayFast.packedGroup 6 0x45648074a4180ae11bc7714a3d947a29043938a44860f1b3c18386f69493073c5244be58da21c2a433c4a7027210e2431c6450f55202e0f78296839311148f241c1806201c2002c1c9000a0702363c6d7172518de96c883e8beb1994339858c898b0ff423b8452816f3e3c05b44b789a211fc1eb8829247a4bb427084c30b321aec33e91830a024b5a0c5c457052502de0c58eb508ae02dc75d8293897a4d420c5c0b71d7611e425b8ea31a962f9c5f584c503163ab48d984d11992109c2fa875d247a1384253843920a2110c35d92f2831718dc6dc8d4b098a12dc7518037011e02dc75d818b07ae1d843f287590eba1fb423c8d4b096e3a8c01b8be717d64d3c3828ebf1992014c21790051096102420381fb1cae1594253927709ba4adc17682f7098e3b04149905317fa108231bc0b71d7612dc7518d4b0bea1d74237847907e6021c7cb8e1109da1e842e286371d7e3b1c76086470ba240546644637816e4d3c75d45f59a96131425b921b1d45131605b8ebb027a3e5c70844b7816e3aec5f38beb07f6012c23c84552116104c25b8eea88bb117427b8415098a0fec23c8f711cca483434a86cb0bea1bda05bc6371d6a139c05b8ead0d8e3afc5ef8ea307e63e3c6a58087101636e40669111092e481431c86251d8211c48ca480b97be3a8c05b8ead26b633240198f8f1a961b1c75f86371d6a139c239880b2726403c708824d0496004c6e38e569017021c1f9875d1e8a1e847eb85c50b8e09c4760864720111ffe06692288d8f02dc9e88eac8c6f02dc75693d11d7e056405b8ead17d64d6c22b84771fa23324751928f260a0fcc7608db90b8e01441278e11101613f47308bef10c5038e22d8bf6816f02dc7c78d4a816f2f7c751803710ce3ad405b875d0eaa1f8490d8091243a050470880131b8e395c883824b19924f3c75f40b790ce3ad42738bdf1d46021c7a2877d0fda4c8c0718db9019a02dc2e485cd21b1038e2e2846b0a6e46fc7a6816702da09c4708814502f6435c0cd8449143e036c664842f2542163c30786371d8102de5ef8ea3019a02dc0718439027204f40cd81791c21038e2178705199102de066847d0b8a2f7c751803717d22f945f584a7095612a481d816702f2384490e813d024a049c3b0800901c60d1436387590ffe1d3c05b50d9a1b23b0205bc17f08fa03345ef8ea317ce2fac05b80bd057220346648323085e045403940b7804202dc11b503b834202ec05f801f002e07dc03093b92661219e4338cc9097a115c8f48e1117be3a8c01b92af02b245e40668db91f6a1dac894875f1cae0244514903a90cf00f4433801f226d45e68ae92af13fa066c1d2833722d70f441f851558a064c9a89fc6fb133143be23c848ea0a311e44018f45085e3ab48d58829260240f417d8db9009e3b0475f86390b8e11d48c49050a1b33d2475f50c98c9a125a81dc0130472091c9e18e570dd23f062ea8c0a9e6b110c1fd91c321d90a5614a8f349dd7467c85d4ee7a726293609e929694930ce4988436d86f60db4524437188fa123a1b0c36106ee0dc45264edb895e34b43ca8d3c8083010402f808081a7116c0694a6f8e4229ba769c64722d51ae635c8fc08d4316143504ec980924692749c4bd2431073613081cc844311d41104e9188f63a42730c0e7234538660268eea868f0f1c1a34d5588ae49e2177c21d05dd03b628280ec815711bc0554cd388e24322431d13b10c52ffe2b590d897f700e481d484988e221223d3c451235912be74984af0f4e1c1466947a7895e4c1422d8d5508aa3b2406684970c7211f48258edb1cc23b9c5ff8bfb002643bc769846d085e44ac89f87a709f23e5c70c50efa35649ec888920509f2131c2c7827108e2139c3808557109142c636884529cc312bc72fc6471b87033424b44af9b86397c76984af08e611d485884f8895f397c76984af08b6355422a8ec9006e115c76d84431b8639844148fc3009e059c0be80a91c3245e43b54e619cbe3b4c2578dc31cc23a4e94c8e929cc3115c76d84f91cc2123432380131dce155c13d870112d24c1c4cd4e61888a115c76d84f926b6334c273843f0026155c73090ef0b3a4024263862d04e21bfc9d34e61802613e4773827b0c7e1c04523ca47260e2a9a72fc4af08ae3b6c22d8d5508aa3b24221843f1b864a647498e5f09f239848aa8cd301b630028aad3ad237e3ed40b390d71c3144fe2468c019802261a730c42f19a6036c15c85d10c8e004c773855704f625a272fce5f085e334c06d85d1010618e432381fb043e3b9c6068e609cbf4aa472f90cd8eba486a858d3011dcd2ff62c786470c6112be6e18f8f253212bc5fe50558ed61d7c4e04bfd9aaa3a4c27c8bfd27a930062ab801297fb11cc0448c0117fa0fcc01b90552436270404881391cc208e48588cd300a24554769913f0ed643342e284510bba1f1412784e71c323b6c07691aca19b06b411a89fb07aa433289fd0db227e3f5a8aad3ad22a942c606d82b9093227ea82ac75d1e8a4f6466980db25461244769847b1f163b9a257cf8f1aaa370c94c8e9324f2036c6698bdf1d924f6423c8c0117fa486c8e2900f027213dc11c879520aa14b482c81ad0d2e12bc33e91ad21614f663ae8f4521b64a3c77353d788f249fa2b8c4ab0ae14f565ef8ec8a7a711dc98fc0d509214a4e23b931e9e77) (ReplayFast.packedGroup 6 0x26c24b6c9f913ea1c9c4fb40978c8e19341878311052e18e4189806b265a2db45b385c716e20b6c16e845125d225d424c802d012e2c347fc86db0dbe1b845ad932b169525ae03b81cb81b6020a03bc6470b5e18e433b866b06220c3c18283130b6a16e4326870d00ee072c6318be118d21ad41f886f7180a0f943708a7d14de29e235ac25912e91a061f286e1147d072e31c86470b5e16d42dc864d00ee087c7b582d7039611dc21492130d022f04568803304b22f642e380b70c722eec3708ff904b62c52340c6390c8e16bc2da85b90c9a01dc16b81cb08ee10a4909804f061e19dc38681fb060a0ca412c83f1068f2dc45b386770cd61bdc5a583e50dc2292c53e871f14f10ca613d847523a9072e31c86470b5e16d42dc864d00ee087c188830f052e0c4c03582db05b20b744ba81cb046d01e659b900f161101de1878311052e0c1416d82dd04520ca403c807725d24cb2194c311060a08a497091ff061e19dc38681fb052e0c4c16c82d7133a25ac6318c691762308c2b6897712e2267c4d0835f06521a0435a834692d725ac54b8a990ada2d044b68ba095332d444b68c0e952f2d9c4b68c30933b2f845ca8bc117b215b44b5c99d12d6184c4d04a95a11247ea53fc445265929ce5a08e9716a1298e01f8fce94af0f941574a159e8a436a509cb950ada2f02504c56510c125b602b846f04f647523e6c0b70cee19ac187830505b20b5c1f886f717761b843e6896c8c6b284c5048a150e3e18d24bcd37f12e90d7e33b866b061e0c1416c82d706ba1b841f886f714e6295c1af8a6292e71b841f28a0290c301147e7480f96a238645a047cd92e60d7c4bc454b8a960f7c085870f0cea135a3c7c3c901fe1efa35ac8610d691e3601b8fd508191b6636c85828cb7352c36f8d468997155c0b94103820614f40b9878f0f1a203c3e684cb0cb60d224c6ca7f13192a066b98d5d0ada34ca53fca7f0a3e146c5444a7f9502147453f4a39a77a35cc11f8d32898b4dbc1aa913283e3170c0f885ba842f085c26249f18882113c3014349878a0d224f7c88d005527a622392f893cf277487749e58e561c644f7494b9296146c28e8a9692972a5428f8a98842f04e44a5821693c7328c63c813b199d278601d8141027e346a4eec43f0886154a4ebce3509f127461e781f72395273638f89f0937f27944f3871513d126f613f81b125d208da4ddc98f210a12ba4c7c6e30dc23be24c6c9d713ba14644ec494f8e2a28424a6c029046d252e28f851d1319181e12686e713a11506303894b13c215044f4494b8a7e14f44f14607937a26ec29d89be898b085c4a685191295085e4a7898f0a3626620aac9cd048609146a6403b97d6085c747815509f200ec65d84c50c0e10bc74684772546125c95c845b0c8e004c2578e651a79181e0aa84f9042e3a3c2628c0089eb00cc23984f50c0e023a10bc2171f1e34f210bc08d007632ec10b84c50f650556262847902aa3e3c69e8bdf1d163e5c701803b19762ee410b8e8e82ab05548258e8e82ab13140c28bdf1d163e3c69e815508f200ec65d80331f2e380c5df84ed027a40ec2538013080e1f9c7bc85270dbe4d3c25746078ec21d643ae8f452515055601d8cbb085e36e201dc1551b82055401d84c51d16125c3038d55010612bc747821f0b6a1bec9e38e4904de3b6c2b68a3882ab0554262808282ab131460c84c500be016c66484d7093a05542714cc9898a2ef627081558b72125a04dc647092d00ee01d84c502aa026c04190f3212e3b62303d0c9098b036c2628bea8bbb1b7c3d244c59976035469e8e951d1e2efc5dd80cd1b562ee470184c52436403c09c823901ce181c746842f1c223b6c0248ec9229203d425384b3255a19f43f085dd1e8a479c4fd46079f2e13e40738d3d02f62ef422c860719913a5674a80d51a793a5606d8beb1976023406682169caf41643d34bfd89a220a45fe8fc29c23384406d8cba9c233e5c27c903d0892435c9d681672295332627c8477177a218c74a80130e222fde380855715152ef61fe8bbf17763842303c42f1d1a11dc81e928f1d45085e69e8217098a2ef4701421788ae34f46d58217085e3a3423b8cc9207a4a3c27c8bf71d29085e01980910472486c09c8dab042e13e472b87550fc24944203840903f6129c2b286069caf3d147da914b2196380a10bcdab042e36e25decdab0eba3d147da84f9177a36e66648e8c977b10bc92d4bb9805e36ac5de8bb9272604f43ae876110e63d143ac84f919923a34217846f275e47ea262cdb9028a13126dcc75d1e8a36ac2218e57085e3a3466484f92296059c86b44c58ec21f943ae8dab1b723a3c72b84c50892140c81e928f09f23a8e00984af1ccb4b3c74a4e578ec21d643ae8f45005e2ef45dc917724a23eac7cb93c8898b0fcc6d58089085e3a342628cc9251e171427c91931d2936e68f484fd254a129c34b92ad085e2fe47464bf7895e171c69e8bf71c0600bc1fe8bbf17763ba407381451d1605ec1f98db90eba0244708cedb035a491c02482ed230600aa6dcc0891e8a464c8a591531d1d2fde028824f07e62fda664cbbf177612da5fec18724c52fde7748e8a97d72f7c745421789ee085a303c1b9225e39222c4c607254115ee2ea825d059606b42ff86010b1215ec9ab86cf0b0619f4282845297d313f42624be78066)) (q (ReplayFast.packedGroup 6 0x1dc188830f04be0a5c996844b091d097e03b8370843f01dc10f847d018a124a10fc311060a08a403b86790cd60c4c0b085a500d616f48e9858c82c301dc17d4123a45a048a0adc57f0b79048e03b82db05b225d4117823508fa113c22281231782124c0588a6082472f64091897917c206d403b86790cd6100c2b6858d146e18ec05b412385b20b6c11a844512ea092c1248b15007603140b0407780ee08e4329821f04be2f640918b950496092458a803b08b6056c4ba412380ee08e416d82d7024601dc11c82db05ae16d402481d8843f01dc11c922d04ce087c329807704720b6c16c8347047e090c5898b9912ea08d4222815b80ee08e40ad434784ce087c329807704722eac596845b047612bc4ba815b818a056c0504267843e01dc122823d26f62eaa10fc077047248b403b821f048a09042578f750b6a3d0a10fc07704720b6c16b821f0b6a048a10fc21f0ca601dc11c863905b60b6416b81d903b6386401680450aca16cc2d38b1b165a2aec4bc8975045e08d4598911104e2171458f8b3708da10bc20487e90aaa21342f490ab0e2a1c64543421f80ee08e401f821f2669097e9bd80778ca601da0e5c5a72221054e435900e812f143c76340778c9a01dc32386390cf219dc188830f012e317c066870d18ca054c2d2825f186219ec1898c4b09ae1c044d189910832262a0a9c0cd08fa01948d592050ffe312c138904b222249ec5c584f10e0230fc2c784c70aae2122064c04920b5025e06480870c8e0c3c33b870d012e01dc0a98c690b8e1c145848fe90eba033423e84912096110c22a8c491ffa30a49bb8c5682a701dc0a98077019a0324323830f0cee1c3423e866b03964c1422184571ffa1bd46228c4f0dbe155c4cc41cb84e201dc066830f0cee191c386809708fa18e42e381cb108e2ddc066847d0922412c22184551ffa30f49268c148397171c3af883b201e439482582b915d50326323830f0cee1c347c7809700ee18e45988b370b8e072c13880c904be2c9c5bb8847107643943d98b2284bf06144ee9234839701dc0a9d32d088a4c12064c0cd00ed025e32380770192025c81b8b14826f116c91a40c997c2171c064409780ee18e404b813702a617ac0644153917e2f0401b8311061e0c1433882d7107a210c3f28767081a025425381391f9504de04b863915a219348ed8bd8812f025c064c64d17b1025e03b8097117e032450940978aca025c9c28b950ada2f0404cc4550981025e568807706220c140fd85af045244448438bc5178201e60178a95012101de323867706220c3c16d82d905ba0a5c03b807917c22d1423a809712d62b44028809902a62c54807875d1e8a02a40b382370896114409b8b7b1f6a2f44386855282a715945ec8861172a15b47998bc0813301e431c809717b2191c5f085c712d62b448ed8b1512ea097c06a87cc812f191c9c0407980f201dc188830f0c8e18e433c86770b4a16b42d3864d0e1a025c5b68b7116ce0264560868116da171c16d82d7161a00bc8078ff90eca1d7436f86e10f622d6c5a581531676072c5a0880f03be0fcc00b91b710522d820e5c20302ea1c6c3968a1c8133296453191ff161a2d042e78a72812f01dc0e586470c9a169c2c7807706220c3c14b8639012e2c045848afb04f611d42e383470c32099c4238abb107621847998acd1d2e2b6a04bc30f0cee191c386864d00ee0c4414b8639060a0b6c18982d9012e318c6348099166225d411b835f0b8a30141f2897086bf403c3b287b106220c3c14b82db05b225d411b82590b8a4de44b8896d05590266634830f0c9a0c4c188830518c619dc38685a70b5a0b644308f3326f22ec4611856d06be18d44ff409780a209ec1948099055e080c04b468196ce2dc433b866b061e0c144ba825b04be2d041f886f71696080c4b942678b8e1ad43404097a1b61dac3b8875f107621348078097176a2eac58982210e4e03544b44097812e171c1108267166e418443042678e3648c204bcc65165a0f9402284af04ce4cd203cc96b061e19dc323870d00ee0c4414b86390cd60c1416d82d905ae193404b8975046e171403c827b26fa2c04634896d12e22cc442d825f26f20fc437b8c050dc2280a4b8cb01005e3fe404886e10eca30143d8825926f20aca4b6c29f07ca301412f8b31005e3fe438d8733142101e616c82db06220c3c3238297046e17144ba864d00ee18e403c8b0116122bec1a3825f04b22aec340cacd006a3fe491c87650f622134157871b04410d1e57d8b090cee19ac187830515ae0fc437b868080f3193418786770c8e1c3431c8099055e0ab41f08203068e436c3b5875f107625b46328bb51ea6282403c43478c720abc1f0830f0cee191c386896d18d10266028830f0cee1c34188830506261ebc3d6883b1e8a436c92e8f5f18c631a40b3843508e6439462788231889025e326830f0c8e0c4414b8639060a2db45b38b711582171c04b83f105b60b644ba823704be0ea41d38451161a4a940178ff90dbe2d6a04bc647012e11dc214801701320c44187829705b60b6424c82368133191c5b6864d16ce171c5608b71061e19dc38680770c720b6416b8975068e2d0410180310132097c5868ff90db61b7c1db815f16b5026616c82d704de2d2c04c83e513850d1e7e782590b660d1a4b6ca3d12da01bc4d989af0e4e) (ReplayFast.packedGroup 6 0x27cc07f89df05a20d9c1b583c50242294c5188a37057e281c8af8331148a04540f287750f961e3c32c834a82070dbc35b89b7131606544f980ff1516065c4ef865700260b0c52982ff0b4e0b3c52f83c50242040c0a18a83022a136419880f5140e00940e782b7045d050e3ba87770f161e1c2658142859f1b3c18384611f650b0e4db898b032e277c0ca89f306de195c07f833f059e0c9c08a87750eee1ed417282e1262e19541618a8d077a287232bc0ff074a0e4c5298a5f064e04543ba87770f961ed432b436f936e262c0ca89f301fe2a2c0cb89df067e2a4c28e837d14a60dbc342838d14be0f1409087888d0b0cfc4c5819713be2a4c1b789b7032a27cc07f8a8b0a3a004c957872f17ea2fcc54885b9058e281c19883bd10a50dbe1ae837f06de28c452f82bf079a0fc21bec3270d0a0df47d843bd87e2457c1de8a4503ca1efa161c2c3057e281c0db8a30946f0ebc524465785ca195c1a44a1d8b6e281a3c4c7892615284e1e986210da6191c3864a1188323392310c2c70c420f4c4fc83a713fe12342458627a162189a3c4c7d10cff1e240a14335866a19fa0b9c12102e513ce27980c09413048450442e38d1206ec1714a0981fe05ca310c2c707a627e431086d30da2065c246848b08a627fe013801d01e5188616383d3032e4efc386819513fe1882501c58512f1188631083d313f24d1c11b49ff8daa3eb479b870d0bb640442818027117d27e619b83a107e127de35781f9064127d631681f90c651e8e5328a8f06c629723b4c035048e02421e0c3c103ca0cac3d142c589c6137435b909081a3115c8124083a1b609ec23a919c80bb1da4928405b81b60ae432f808325de125c24c807700b606847c182c526b627d402e807d01a200fc326910280b7036c0418bbd0216036c24b80770106197c2dc84e3093a4d6c26b8187007a016a4fac5cf092e0c5c0d083d31fb627d424e85b909c527d626b92950aa5197e35890e88b9f112422184908af704e42bd8ca30282327499f8ca90b9e27d409c857b19461b7c2e7863919362f7c64f80371ff6171c3238ca68b9f326c5ef8c9f027215ec6518141193a32a432f8ca513ee00dc2e785650ada3d0c64c465f827215ec6518141193a197c5648ac708b2175413085ff0aea4cf433c465f88b204e42bd8ca3028232744fc82690cbd27e622c8c9b19320dc464189c10eba40f49478f4508ee329c7c58ca08b9f47e487a457b93f24d1431c857b19324a6464d823d097a477c36d864d194a15b42e785f093f32f7c64f457b8af628a422b84bd23a115ee3268a29158e2b2422b84bd217a15ea299c037253d13ee27d86cb0a6527de12292991935130625384c093eb193465249f1a7562b3a4e1c259203526ce35886af084926c694f8f471ed126be11e8f3a934713dc5fe49a195562ab43968a70933f11647b2499d868213824c8d36101e925e619b833d03bd0e5e1cb823484d709ac13489f08f23101447346ef8b0217f2135c6eb0dde160a10ac4e70dbe45ba0d8c1b105123dba0a6c26308ce1754301826b1f3a0b2c146814d042900c61018031101d05ce1e28fd902e61e443e8463589ce18d24bbc6df230a177210fc653043d25ce253932092e309147a9883910863d143b38f6900024a7a4b6c23f00751f3611f82030f9925ae9ab860092d31754233845292971b041a448bf88f21234229412b82da3ed4278812a8b0f161c7a1486b898e1092433c4a72215218e118823303660d4c88944b58bbe0d4c83540e981d201240b282f1096a03ea33cc4590c9a15f433c8600898b0d4411a81b30989218650a87e083e707cc14b4859806e216242dca43260e2a422d1c47304f61c0430e442980d2168c21441d383a616ea42cd151247d203e02892510ed23da2403c4e721ea1b7c2ab91e1107d1f3631e93028d6b092c807441388aa104a340c9cb04c22aca33dc6e7221919e6375867c8c6b022499245d1809221622d3c04925b904261ed8108823342d496e411182020462086c06f0221041e08681068b4b0e941f842098d1206ec93e8208842b0e7c8e6405b80fa016c10a44c18aca1e32201c42f25410d7e091816181be05821a3c5c708ea201a12dcf472295087e0678f6682b70a5c11b41238246056c568416180ee125a091c123172a012410f8bc102c22f14217825b068e2c520b0c21f04b62c545e0803302c2110c03b8497261e2d149c58139032205140478fc327062dea1a3cbc105ae0b749c5886701f1099e253843884b7048c5ca825b02464bec5ca421f82463dac5ca41238246056e03b85d082470c440da830504522b4409180770cf2087c22c826702b60bec94785a484cf116403b8bc105f619dc187934f04be1c4c5f08bd100ee19e41888bc50b4a10bc2de85fb016e1c045498a910e5e2a2a12fc47b10c5087e18881b5060a08a456886790cd6087c302825f08aa116c53f8bc10b1a2c541388ed3270e2ad45e2425f80ee438c10fcbd915a200c40918239036a01dc33d831317c2171c12f9295254e2f24133821f162a02dc36f863b1ff1099e03b83130cf6097c94a92a717922f645f085c715a200c418881b5060a08a409182390cf219dc335845508b62f042c68561162a15b426c80b70dea252c903425f862206d4182822900ee19e4335830f04be115453f858d052e16f493d85a484bf))) (q (q (ReplayFast.packedGroup 6 0x7401380f3066e458417c8309079a28541f84309866e0b0406f89b6858328fc2278029057b0e444ff844f0052277a15bc44f00521a12060c0292139027e04f80c1067e0b0451f831482b711042238490813f113c0148a1d0f12030435585b9013e00a419f844f22be08c204fc09f00ee1134220840107f60074011802707de0af445288bb10ee065c0ca8889026221f4040806f18ea15ec09e8c4d19b503063c4807702b6027c0608a0907de0adc15ec3fb089e00a400e8a3d20d60e3498642b787d20fb41f7878904ce100400e83ff004e230c45e871f0e56231c46286ad0d9216942b786f50d2e03ea060c15b013e1e2413383fb0612030415e83cf056e457c19b8b87147a230c45e871f073a18a4463430982b6113c0148a1d06110e7638f872b118e3e7c462430982b6027c3c4826707f60074184839d056e457c60183370c5240fc51e88c3118e1c7c45e439d82b6113c2e9409f8882007404f415b8f1200741608a3f0612056c37d86470b4e300c97f844f005200741378237079a0e7450183f082b728fc32382c10612099c22780290046281c1e98a130e1a429436a907102b528fe1d083a713fd28f69dd92b2946f0b042278029143b0af41184a158576431a504c44f00524f02503ca07141224bc38a892a94131c7c3958944940f25044a187191251277e1c6823491a7227444788e114122202051c51b04cd027e0518197013d22d620083fd0c4a3cc20dbc8b5036e06e446949b7889e00a44c8d15f046d23ee479872f11d91186230890a916f21d4446c9450e4e24aa43ac7330e3624ba430c6570f97250439c892a8f770ebc95d478f803a008c040478b927e1c9c4934789888e40f23c3c8f90e3e23b23bbc41911d51d3e4a1871b12811cde47b872991ea1cac4764685872619661d482348caf1cb43998928862b113c014915f062a0fc2060c023088e02f40ca80c0862b0f3411b430986120c5232ac6ad0d92160a327cf51032e0eea306d3a11a9a34fc11d8d2e87870f0c49e893b0e5a23ca28dc51b125224ac39489268a37146c49e87351281146e397872b1275124e468872711b51186037888487870f0c47b872911e90f0e39b873112810e7e09e8e1286f73d143f6860c8697110422382bf09250c9e1cf823483b30e5c0ec4307a31e23a2173c2e7116e0dec47142e786ca0da446242678882111c248830704ce016c22083fd019a037c06a80b7064e0b9c9478d8285cf345c13d90a105cd0c9e02d8267060e033406f8461016e1104223848f0c9a00dc1fe834b078610bc47d88ff064e1fbc26e84c724e20e046f843c39bba3c6c78e824501223d1c86d434b806e33b464b8cff1a02091413d9156864f00dc22684410ebe489494f921b0a363c9a183c05b07f6338c2208447253202dc9828491251e40f46e980d51e123c1c6b290db048a09ae7a3900e84cf0ef402d826704d60c1c2538441088e0ff49479305092203546b78c811b06345c2178861080d0c1e0198f8f190109ae133844107f6111c98f8d6484cf00740139137060e055c183826707f63bf4135805b07f6338c0178441011e21d43ae80cd01be3d146e980b721b64a3c784426b87f630ac614844f0882111c09c813d04d638a2133c30700b6099c09c832706960ff4788801d004e03cc1788e7d22564d0405b434b8272007401383fd027a0d2c719929901e602dc178912b1c010d2e227844d0882008c2238027017204c43ff904902ce009c70e83fd0986371c2c18c3918b62edc5ba805308d644a405443278272113c220844719ea2c2c584813d195209ae26190490b05099e18384a700b6099c0a4834b077a11041fe8439243610bc230875d260a3c7450a8ddc84cf00dc18384a700b6110422383fd04ce4c14248848f01be01dc90d80b70ec20f0c3f28245047a10342b2826b085e40f478d426b961633fc1358cb8860f004c19383070b4f110498243278272129c0a283270026016c1fd844719c63bf4714802f09da132c81e8f068997093437380951ef6149a193c013094e016c193834b99ea32a402d83fd19da11042239305091e325c323903d08de3e3468085c719fd0c9e01b8441088e0ff421c842f08c2123c7888f1d207a18e43de8f1a860f0c1c193830706ba113c22683fb0052111c01383fd016e0b941a580930eba3d141e18dd31dea46fc7a68f8b02ce09c478482370262191c93743c387fa0f0c6ee8c97085e22321e1c0930eba3d141fe83c319da436c78e846188824a3a1e1c0930eba3d1422084471f162234217848f0c8e34021a5c30701b621d2193c0df10e90c1e22683fb004e0ff409d8141064e0c1c1a5813102ce0dac77e8f1100ae11bc1b783bda53202da1b7c037048243e4048436b804e007489b434b803a009c89b8e3a864f050409d8023088e03343ff904b1c750c1e2268441088e009c6f28b7525ee365a180c66926d50bfe1a8826124450b9e68b8d6f19023f2442242e58026090405b42e181f2264496e42cf8c7a0914194827b00023dfa161c28f0bb608dc118834d04dd086e364908c841306b412c821a8313140c2438188821b0c9c34481bb05ce08243dd83010e9e0432117c3d1079e02fa0a1c0ff07861efa081c9b7067e1adc355898b032e06541b7810306ba050c52f82d9079a1b3c1f886f70df21754327825708c644b42ff414386ba) (ReplayFast.packedGroup 6 0x9c1718139140e146c43c83d31426065445e889d026222041bf82c111c20b4436083c51296234c3e785370d4642943118629124a07ac46542e3805200740118027111e065c43c42c185823cda111c3cd066e0e341f8420b836e0444227802911ea250c1e98223066e082c4fc89df07e1082e08888f504ce082c28d42c1889e00a416042238446220a160c6d5071e0a9e9df8230844706dc4a183fd044603fc080889f0a962472111c11111ea235c43d819706fa224a0dbc2670dfe06dc503420b858e21ea0ecc44f089a0c641e686d8836f099c0db81d90e2e1c6449341d9927a1c8c49541b78b6606dc49a86ff013e113400e8023088e0ff44858405122a16b42dc84d9125624e4458808108c2247c2a6853b0832339a0dbc5b304ce1c6449182670e321bfc352844d003a008c22383fd036e23fc48884d9110216e448d854d0b5a22ac0408101124a01bc198841903ce4b0c5708ce7106a1c0c3e441b784ce1c6404f840511fd044613383e102221bfc0ec41158b66242c48a840512690446133886104ce04442d981b68223099c0db8115128a16b449c8935013e10041ff85b91162242c20289150d223e9447181e70d4e0efc1688885065a01bc26c891f02023ea4088411584ce10041fe8733022a0a9c105888f116e06dc31593bf0b66249436a89230b72238445583630656079c47f8223110201bc17180f111a1082e153820b05810b864878937080a2462105c2670e660ff445b81b71196152c48d85b904ce06dc455832b03ca0a7c2d685b3124a248c47f84192582220441a87a904150b0615382670e6606dc465889d0b7222ac14f8267036e22dc20083ff0b5a249447f86a704461a444408fa501fe01bc47082d107810a9e4308266822b099c39988610272099c200801d07fe009c8b080f509b222dc0db88811fb6246c7d285ad065a22ac354810111c224940f3811505a20efc7d44223813e099c0db89110b66086e202892283b322dc1114113843223e439188f2813f0c243c4844f0052027c153811304361bea089c11302720074013917e813f0b0413381d9111a027a160c26703b221d404fc1d9013e099c111c8f911ee1c6447641d983b2044c09c809f0f12099c226844108020fec1ff802707fa0b8416088f706121a4c7d2813511ba23b4298872f0a3a088c71088f3024216b444c88e711e2152c3bb4309822604e44ff42e183b2044c09c8789003a1a343648655144a1bd2160c1d9022604e43c48267089a11041fd801d0046009c1fe8531036e16e42d6808101ea13641608885123e242c45882e1127106de0db839c85831ccc111891b11fe106449241b98372420a0ecc09f04ce076439b826710c207660ec82c1013e099c16b86990caa1e1c16b86990caa06e2160c1130272007401380fb097a044c09c801d004e03ec34b809f0f12099c37a86c903721e1a0ecc113013e099c0ec88f4854f1a6436783990ded086e1d7823483b304e400e8027037224a435686c903b201dc2c186970d3203ea10cc78b0e761c9449741138226056410d41d98e761ce449d41cf8c8e480422780291f3e0f6411b41b9837224bc390892883731ce43938942836f1ccc39889268227086c089844f013e06dc10c88f6836f0fec1338789036e0a9c4dd809f0582073c4778309114e06ec0dc81d8861316e447d42c1813e1ca413341d991720eb446641b784ce027c39483fb04ce1e244dd81b7005200742d985b91fdd06de133809f11f5044e10d83fb04ce1e2408989bb036e0eb4160825903b10b0632b826683b3099c399873103b2249a153ce6b0dbe39a2111c3fb07fa3bc436f8eec83b31e240e782670e660fec00786df1cd216e449188d1037622aa0dbc2670e661cc43c481d9044606dc2dc81cf118224c418a85e7058223520dbc789039e0fec0db88af118224c42f381b91cd506de3c481cf04ce0fec00786df1cd222f418a85e7036e22b20ecc3fb04ce1e244dd844f0052007415381d885c301bc7d042a787f6099c3c489bb089e00a400e82230b6e0e5c0f0422384ce1cb436d809f089e00a41e182230e9d044e2278113043608663c486fb076200a4193411382260862111c231089e00a49df86d5046908663e582668227086c18482190226088c1d692dc8447044c13382230b720e72111c8d90f12073c49a8689116206ec442822309b2247c0808461156d088e00e802705c1073e20083fb0721044e13383cf0052007408981df1256099c39d85b91279044e0da8267039e22c4442832b12561cec49e85ad08c224e40898779242d0866184878907f600a400e88c50446124449a81dd0b72086449e82a70bca3a7a248c267079f16cc1cec93d0e7624aa111c21b0f1210041fd831504460e46347858c862b113c014839725b9088e1848935118a1e2422783fb005223643448223037a1ee4735882f0bca24f411888b51272156c2b9430984361e2422780290df61a3437a86cf076208d2160c3fb001e39ac0de88c08437027c3c482671116086c1608893111e1ccc3938895112e1a3490442c1813e222c16082668437027c44582670436224c160c739111d086e04f888b05821e24133840107fe1aac447873b0e4e224444b80770ade086a160c44d088214c204fc441088e027c160819709290b0604f8441088e0b0424a42f98e3e24ea160c44f0582)) (q (ReplayFast.packedGroup 6 0xc1e242821885f3099c284401d803a13ea173c01d0c4d0b8600e88be820b00740824109803a042216ac01d26b9041e00e810685a300742e842c7803a30ea15fc01d20410aee00e8ff284cf00743654223803a1b3210cc01d233d082e00e8fe483e70074229402b803a00aa04bcff9012e1d720f2c34d051a08ca0ecc27125a5073e01280e50ac506f641b912683771b1c11a414da1ee21b205ac23507b607ca058c01d008a3e7416581ad029a02d4058896900561b5c25192c8837317544b541b78d5e18ba0b9c141213505ae98d881a82b716ac6334143828a4c62090c58f0e0218fc26388488233459c5bb41178baa08da08ac2d305aa1d12089c16d08e604f48be4041a5c247fc2d58040822300cc206410d8e361c844d440838b8e18f404140c1803a287c858870e81470cb40a18852813f007422b847908a6416480582be810305ac3e0402986a2052456a8236804f03349e640238046392c1218e58804709244b6401d813e008c08880c10046009c4a0817300460074348833f0d56056c2268077058e160c0db83a70daa18840cb83b10775009e3598120803b0074011808101450076013815b089e00a4105801d235d020601180c1022a0482013c023036d007600e80270745008e090815b089e100401483ff0d5606f4011833f02e601dc16380810ade2642040c023037a1e242278029257e08d2011c68d0f12111c01186c903764a9c37a402384ce044c13381cf037a1aac2278401005200741ff802300ee16e42d9856f023206e426c8081022e23e449b88871166043424983d90469045e22684470a9a1a940ec88e111da246c44088ab05a20f1c037832d0202045c3ba87bf03ca079c46588b5124907661fe8727114e21fc47583c300de339c2d6841911e106e60dc8118839f1e241b586fa837b0b6436786ab0d1a160a0dcc1d9060e1c9c17041218242099c0e78223024206dc34a85f70b6a0864133865303720b9c0de830d06320fc41d482ba85cf1bec95f82bb874a2e1a111c15b01b6088a15bc27b054f00dc8ab42238882111c24782230242056c014801d04ce06dc0dc82c7037a1abc1868319063a16fc1f8822907520e940f041bd8242099c0dc81b7037a1382111c1210882111c2478267036e06e415b83c4837b099c0de81cf85f2250c1d6893e837b056c226840107fe111c1fe8077058e15bc0ca855309ae0c2c18b83f0824304840b9c441088e123a090c6ad02b601dc0e783d3058e099c06081bd06ce22144a082a711b20cdc111839707e2238c35e8195032e0d7449588a1112a03fc090834902e61f442ab867e854f056c03b83671426113c01482bb0daa0a9a15dc2df02b6284c06088c505ce193c19988b0837b073c060815b14260aec4628885128224d419a885f0f6a0ec446c81bd0bad0ec60ad8a13058e113c014822304690aee0ad81cf1426113c01492010461086e8e08f8718b9073e03b81cf06ce04420e7c1cf023201dc4778405043623a20e7c0770232073c15d826710c20d9e34a8654857701dc49184051222086e1d88110839f01dc13388610e72195434b869507d506ee03b82ba823306ec03b8119039e086c15dc3c10221086e08c88e711fe0f3448341cf91ce23fc487872704cd06ee08c88e711fe0f3c48241198882111c1fd8119039e123a08cc21b07f623fc2008029003a0ffc013890f057601dc133871f120e1aac2dc833f0b661a342d6867d0d9e06ec1d28119226e17e20ddc8df120222a42278029003a233c0ef81bb0cb2240c487815b005200740118027032e457c4f788c913d20d9c3098e628577243c47f83bf1209086e10d815a84170aec105421b8576086c0ad43fb8182242a1f5c913120e101449943d9875e17e21e7c73b04cd0f3639c8266843310041fd85f70b19044e089821911d90f1632686fa878723ac29d88f885f30be4391871d12510be617c892687831a3432a43bf8e46099a1d8c6970ca90eb638e8735125d0e9e7ef81b6873b00dc8c8439788020ffc16b869c872312bc3ca925f14450e3e1ea82ca83df07bc9da41118222030447b41b7818206dc4a2438d9a9a1b9c6ae437d88a247b217fc5d505fd0dde019928686db0ddc1b64369806e10221b1c47d0ffd0d2e06a92f486571204214432787a63e7a060c6db01810c5600d8f60815700bc055427d805e09f2184c449271d0b8e99b93128583171c5ff42bf888a1e9a15ec47109dd0ad61fa90b6838708fc0e1421b889e00a4105c2bf0461076610d8910818306dc0888267089a11041fe820b018223e4476872f11e616b4478887f03b2222c0ce85310a3a152c47585b90f1e229c473806f1421076608880c10416099c476872f11e616cc477809f03b203c415a41d98222082c06088ed119a099c39788f303b221fa15ac79111d107662d988ef0b72239c453810d80de0432060c20b036e11341ff844707fa030418b830f07a60f441e681d907d224bc47288a30aa61a4c26b88db12420da485f40c18182082c19f83f1089e00a415e80c104160cfc1f883a713f227fa060c2e304ce06dc51b82c107d6082c19f801d0046009c060870d0e220ad44de8fa6856b113422381818302482a060c44f01820ad44a682e384ce06dc51b82c10052469c1a5909c858324fc397892e8417099c105872b022223b4133820b0e561134014801d0046) (q (ReplayFast.packedGroup 6 0xb2c7ce820b07aa44ea14ec1ad0f123dd202ec29d054a01747eb455b8c3a44143e2861b0c321b0c2ad911e8c3b1a94353861c90bf200427391ef2325214e09d857a906f05648ef81c9206103ee07d8351249d11fe27b847f2016268a058c0b11f110cbe0d684b504b220dc19740e9896a3d0c0748cd68f97057c83d4735849a42022efc7351ddd103e41c85f0877342ec20743b3827a37ca129c14907de094c1a883b907661a6437a85df0f9521262ea9352836706cc1184685972e435a1dcc1490771061e23f882909a226cc0348849030e471c342484988fe20a42688fc3002e3f8c79a4173849a05ca41bc2ef0cf920be23f84b7936612da412c0670c41205e373856d2382205c3f4843b1d99205e40b91c0901705b400147ff8dc21b8c75845178a2e47023eac241048a12ba3e8c49d0a551f3e2b6929c8f9748848a447c1848a1e323dfcf7725521f823dcc6bb0d391ed6122873b01211ea67c391808f4f40ac25782451a9d1cee3b2873b0eb91e462b2910e8f1f09047be80928f171aa421147898baa09848b94787a4d2270a3c0c4a70c5d196632c93a88ef7055c37d43558df60d5437a45b587da0fa41904003827a271c00185b48ef31bfc972419f8292067a1bcc27b0c7a09043b5877110761ec491d8379055d1dde1fa85928eeb1bec30346238bb649bc80142f585ea188a3a7c4ed09ce38b23a6ca4d13810e7e1cf8ec5027638821cfc141073d1b5636a913c8e8b439c04945778aee3fa239dc7b1109a3d1402a4737939214fc4e947359b923b0c3948e1e8e5f08fc1228d2e8abb13c40b6855c8e534a243ae87d485770b8c240859d203e087492492688437171c10d406b86260c4403582ba8e4b01e415082a68d3b138c34e84e087c70fcc1f190da8db32fec8e0469d893a1a722c9c3e31f150eee0a2819a8653014410183bb065104be1d5812e8797039c71842d19cc20b420b9c14102e50b3e934863082e74b340b942218c620db43bd4019804a00620e9c59d03a64e2202ac2450c7a171c13d847512e20b3c7b482211f1646d44e7861903ce4b0c02a83cb0f2515768da83e38ee60d1a1bfc6990db10dd65f2870b0da607ca08cc4e7023108061bf83750e8107f613d863f08e21c0400a823d1382303415387650eba08040fe87b1109a3d1415785a30c3646d41f186a70aba164c0b787928d9f1b3c7dc471d9efa49b212dc25b201d1c562ab86bd8dc61af2381cfb5104a282a1b2d39f06ca1c0c39c8727155d1c0e1b2939f14ee1c7c53a465982b24574176865887070e0c34246f982924d7a377c4cf08491b6636783990df11b5e2ea86ee8dab3e74366c38f10151b2e21f93968a9f1334250448989123b42248c08d092106e612e81b8813f13dc04f40b1a45e02c2250c4870a9d006600c84a08cff114433f46c980ce4422050c26d014106ee22881ba8c4f176431346c7897a4772162c4df058919e62ba86788d834cb443146a98d523d5a160c6a70581168e31f85a2868f02241a346078282181a082c105031d1ae635c8141027e347a35ec14122191ae66a78e15027a3b3a2a7c1850a9d0fee1fd92468d6328d4515871b14651abe4b089630e2a2592250c4a10d391a8e5458a890e2a2a1a34ec10709ad1a4e240832b0d1f26cc342468da0f24cbc9cc873913551a265538aa50e3629aa342d183237a0c8233fc6d718150e9e4bf83a7134904a600c8f5a821b04a4086939b130119660cd916b0345195e82f85528cab283c4a78a0c8c9f0f7c060462f806e1e02315c9bf13ca27344f646278a024192311c4c301ed188602480e721a242ca1edc9a114de2aa438d8a6c87071ac41c1436d87be0f6c3194365a73e3e6c551872114d50d861b08a2106da29441b28a5a86c30f841b08a208bcb4a5c9c845d782ae489a2e9c3e509f1174600d841084271f64033918304261aec9c445b5801245f22d5c03d09e5169e1208b488b4b04f494b921c8b1315bc6cd82411b31160e2b78e4f048239722b9c56f1c9a090472d456f848e08f401d456380920bc40ab924488cf050409e8d88862b13b409e9236828f0a443ef8feb1e6e40d2050c46704c60c540a380a0862b119c18a440b8aca102a260cfad0fbd06f60de887300064482231c4630bfa1304295455f8b021476134874c8a371ae433e44fb8aae02da17fc14905fd05360b6814c81f7272c26283550a06130c33482f50a12039c0a780fa89e7039c01544ef885e128e01991c90811124e7958f971c8512462bd813d13c5118612682450075114e09e857a889f15949ce444d8482295a223c2d509e5110635b85c288670bc40ab92468853161482b441b828200ea20cc967053e25ea200c70723e50ffe3838a4087fb1b8c25743fb803249d21f5c5d504c24af2149c463097a47a4149429587be0a521ecc15f18990f4e3548422879f356431843cda08e38921e3c3f50f421fb42c443c3a1f6487a1e0c141269906a62af81a8837306b40dc41bd80ae06f21d7d15d075e4aba149c293077f3a4c7f090dc862b098c2ea831512d50eee11f823b095d0ec62198b3885a303ac85941e19cc20c820eec049035a0b2c7ce825d03c20f540ee833903c6018416843ad86a2293a1d3c71b134d0e8e27382b4872f41cc6df436b8d4e1aa420d4367894e08521a4c48524ae402a19ac55305921532199c08b23ad) (ReplayFast.packedGroup 6 0x8d4138828b068a3d7c3b5875f038a03ac36c88df10da04e40a640eb828a03aa0e2c65f06421aec8f584e0820f3e3c084828f08f64a64323848f088a0844070812b00a200cc22188c307e6178402d8089020e00940d2832b0db2188c46f813904e2353c69882491ebe15b410184a7038a1daa195c1452686458496e915b0ac10a3e7c7929901c2042409586471186016c3cb412b88f6191c24784451186178402d88dd11523d3c2ce85f505864b52084c04901c24a6402d8f8f08f6230c3238177091e110c222812b0f2e06b442c81070fb2407c2ce832b003e019c14786ef0c5a3b247d2823503a61aec9e2410780a2197c2f080a500d61a7435d86fb278e22fc311827105160424934915f020e067426e8139094e23546b48d7d11c310bc3208a8e91ab11cc2738f5f0ed6204c29348bf828a039c0bd90d701d6235242cc65f0c8e230c2f0812300761b9c15d8d451a8210bc37d80b70aae2a223cbcc7b18e231cc37385e10df6320416ec6410aae2a92095c6470cbe230c0248f8f164606b415d8f8f01c2230c6a892991a86090c02d8c7908f6191c24784450bc2359c34e842f10b2290437d8fad0c8246bc3d140e19f1e4a6416e8d3f00b631d40708d2f04061cbc23d8647091e110c4e5812b0c823592095cf8f253234fc02d8c751abe34747da876f104205b423d8647091e11144618d5d09ce11cc02891d504e218cc37f85450aae3592070cf8f05ba357c02d8c7516362c740ab82f51b8e44642198d1d09660384829812a85bb0b740ab85e12532016c7c7847b0c8e123c32f8443088a272c36c87d91e9e005c9c588ae8db3191c461847b24ce237445f821111be35a46988d1f047e080c5658fb50ed61e5c3f186d891bf00cc1f9846f085e430c80a8d351a322c443aa87e11f6a093c9288409080e1db40ff84a90fe20b04201421180663504695842f202a15b410848bf98f631c46378c6d0ada08fc893876b107622fa46ecc791a8634cc8618d6685bb10cc16e88db8cbe229a46cc8110bb9235e2b281fb0945235616a81b691a7130c5d786fb0d41233646685bc91a30fcc8694131803204c2220c17703c6110433e464b8c964a6a294c56b0ace14a2242d28f2602230c32384850066359c591842f1196073405787e102ee233e20384a7058923362c784028a5314a4293855909d613a441348cb8c8e0f3a464c647079e4332463c215190123167d68ffe918711ec32392a6879f11ec8778443088a015c2378f450fda46fc7a6816704e20f3a460c565115122fe87a8c80917b155c67f48bb88b64f4a45cc0b5007506ae0f181aa916f3acc3208f28916b339465089c718ed22ce4f08d4290b33c446bb88591df922c606d8f5c915f229c16188ad802e007c2eb91828cd319a496343cd805e3a7c8079393079a1f52431c863012522ae01793931fd23812057c44500662a046b3840908de1f843f187ed015e453c20148a9865616743238ed31eb216ea453c0490ac61e1e0d6825926121e1a1fdc15705e20fea43bd28922411b5e1f9824e8bb3122c1ba426984d2430217cc2f903e5104e373907e87ff3c941228d7487fb4f1c1fe436d8e121114221847b05c20db44ee431b853211841218c72860f09c431141cd8bb20ffa025ccdf15f62bf422a804b060e104c875908a816b1754130835107d602d40e642a5a6ea02da140c77d10ed086623c8218841b0a641af8f9d05021b3c6e38f750ac62e1410640a181aa1934050425d806e02947ce86d504e215947e9914684470564077c0490baa09741658f9d035a45cc1ea8f75207e0a5c15282ed06360c740fb90bd01de088a367c65108b20b2c9a586cf0dad22966658cd919c609041f2863f2485228e6088c130f6a3a6a43fcce319960f047fa9374825704ac1a2906a8c6f4e8c3738636902f1934110c5810baa4492074c0e90af23d0a0dbc1b70441028e07f80a28357158c0d546f9806a4e52283d38d0a0d092612488168cf309747e045058a0a1be22a7c4ff0a9d03ee5f780fa8c9319e44cf42138c92084a0a6c47302990b460a282d0839f0b740e746b98a161ae22c9c3f50b26139443f48a188c2403a44fce0d27263ac2369c2670de914ae7dd870b0da614aa44ac0350f9a225208dc11b095d22762c785a28a2f0fcc01a85c7049615b428b48998886123a44bc23f100d22569ca80b6912718e42474891998233c45768ae90f691a9673c8e4f174e2e8c3528cb0815f1dac3f780ae911f3fd410a488da0aa436a445ccbf19d22b9457087b4911332f456c8add0f6a337a443cb9d1736392c3da8e6a910b093404a4883854a122c0dc48818ca628b243ec05710fa3d3210dc63d043521fe31e85c704f6015c7c5887da5ca1db437f87f124e6153243dca8b1f762a2243ccd651a7e0f946a64045a14e3e140228cb4841713dc23c820a885b10b45904877846a445c01547fb8d0e156a181c7fb06051ffe01d87ff016d082601f81ad0512082408448759a5a492a3e7c2490f9d21ce68f90471ad121b668f91f71bf1056e0ad939c90c704f47cb857a90c3322413d8cd48f13080c69c46c389da418a352c73b1fd10f466a8823b1a6504160ac89fd097a4ea402480f503363edc01283d10209141e0bc8143226205141ab84490a0d066605d8017033118762ea826101f5186e2ea802100d208d48b88f6e854b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8e77290f48013097c00d808d014a11ec4618023251e026c221836d2536016c7cb800905ae0b6418283110cd619dc03586f5009208a42b0802d07e209bc1b084af17da03ac5f8402d82ae0edc07b81951f45002623d8023251e110c0c0801b011a016c94d809b06da0d24461802d0df6029c13787950012041c3ae88cb1d863bc474c8ef5131e190451d4009805a008c94d801b011a11ec4618349251e110c222809b06da060437d80a70f2a3e5c02d83d7009649b43ae8f450012279c38380e1011a09bc7b940e18cce130c162400986920f5c0b3800904e218c431981b70b2e1c1c28d40a79f2e0f5c024817703c606b4350867d0c46189c934822b20d1012e46188c901d64d8a016c47b00464a3c2218181003602347cb805b2536026c22288c3014a03840ab802d00961d943ae87b11e8a232c66c8e671de23a6477a80e50c82029c87881748097041c9d9804b079a3be2083d00f038a012a016c0a501c23e5c94d802d020e473c0728ea8820f4a6c7cb80a501c200b40ab847b251e110c0c0808d00b6026c2228349118649b43ae8f45014e067493585b481cb09141258e4c814f059c0ca800904e218cc0db854b0d7626741754009814e497400488b4805b00dc46188c9079e1d7493681cd253e092c1d98e4e80474a3c2218023028a02e40164023a51e111402d80232532230c23d801b01ca4d8c0838e9f1dfe3bc471287d50379041e257808d006e486c3ae81e91d5238bc78987a710ed03960119299118611ec00d80a508c2041c1cf80930eba3d1407285de820f118446186fb011a49b43b2875d0ec615547bc80eb029a041c9e386b90e9e149c0878f170c8243d42028a8e821f4d643d28e32820f3b3c78587291c5503ae230926d0eba3d1423d80e5811a0c1c7a6402da51e1114221847b01d605ec08793548047230c23d801b014a055c94782f5088611140728313061e19dc1af938b0172063c016819d0e1e1bd41f0863302a209c411c80910eca1d743d88f45055e008c7a68641186d0396947844502ae0bd432f805b2532230c23d801b020e04ac45380e51d3e3bfc77c8e250e9a39aa072d3b3038a1d747a287ed01ca387c77793591dd903960ab846f00ae03920e2d1f7201e32b2095d28f088a110c23d80e7069e03ac9b7810f838a3eb44fa4107a51e111432f805b2532230c23d801b020e043c45381cd0eba3d1409581e99e8a40548df8ca502da33da0e6c037011a227c93689c1147248746fe412b99d238bc7da8f12821f006c94c8107251e11140ab805b118611ec46d810f02561d943ae85550f3a053412281cd03d24d6478b91b11ce107a61228df9035232820e6c2451cde33940d4d0b91096080c5fd414d9d4a381c9ac8ea6825714cc9298108821f055c17a865f003611bc02b81090eba3d143f680e5a37e3d340b38271033a18c4319858f0b3e3eb47c984230b6a19d426380e5021e00848374109806e14cc8fb8df31c9e044c72841079f7a4a3a011c0a526fa490200dc01b2602006c9a78647004502be43a839080473e3c0578107253209bc00d818b1f2e026c37d81091ac2008c68e8d5d1a9a0e3443c813f211d04267c78109251e111494c810708f604ac6a38d6b093e34da095c01b031602bc37d8109251e11147c78107253209bc23d848510ea4f1c1088a2f147610bc3208d6e82134a6408440af8c8e006c1a4934102ae0bd47c7805b24ce041c1eb847b251e111408480af1ac22c6c69f8d2f1ab63594397820308de19048ea82710c6618c43838fc4815f4d0400d810902ae041c0c58f8f006602bc6b38d411a6235bc6b5823f0406190436f8acb0ada17c441e879922c502be9a0801b021200cc947815705ea041c0c58f8f08f610bc1e781cd015e1f8437a8407094e2632084c1070036062c02d8f8f18ea31f46388c6f18ee31e4640856d047e0f3c32086df081d01ce0f4846f0fda0dac7a282d31e9a46fc0399251079203fc19881a8820f012400d8f9700b63e3c23d80a5269e4a64980809b1186191c947817706da01ac07081090c4609c4145814d0ed6204c0958d4d1ac234746ae86e709da04fc083412b82ee0124052930100d60424461934f0256353c68f8d6b1ace1ae437384ed020f041c293414da51e110c323834902ee230c9a783d708f6497437d81670d42195a095c0330c8e11ec21783cf039a1f8446741098c8e230c980934f08f631f463c8c7318ee31b437383cf09da04fc40886230a4e0a2c083c4a709c6137416286bb09a63e9a070c04900b64c04323806b0692229a00dc0e100364a6402d8f8f08f6191c12f928f0cbe35846a38b2d18fa34dc222849f1ad61f644548f4f115e007c00b85f504de041a070c01b2532016c7c7847b1186191c12f928f0cbe35846bc8d47165a31f46b9844501c212bc08482bb1ad50426019842f202a29043aa87e110de1bfc928840903f615942e18d810d660f9437185570e7d03867c7825f165a236a00dd29901c2006c7c78d3f1abe230c323838d1aba178437d82dd1ac9006e7c7929901c21784084826f00b611ec323848f088a006c3ec88a91e9e007c00b85f5020f0cac5c9401b851e11ec323848f088a042494c8f8f0422006c6b490c31a69006e94c80a51f1e03842f0810904de0a3c23d8647091e1114108812b00a225d4221805b08e6041c00d82c30462) (ReplayFast.packedGroup 6 0x3d148a5816715f20fc40ce4269805e139c7828e2704d239b40248dc7218a3b2c2538141099509a60a286b50eca1d743d88f452296059c7ca8af9033a11242218ea107c2224c0ba420d894e4462098d3d10006044c239802317be00240988ef31c620f2c0a2820d1cea4a6481e8eab089208f47ca825d82ce096a106c145014a012421990c51daa129c0a0910f204e15940b38af90da904c60018051022611cc011850b17be00240fa8131041a10bc12e8b9109ea04e4434851d11ae09a212ec42f04ba4a640fa8be309ea371c20d425d885e012414c825c841b142c713820d1b8e3a848808ecb0482054a098c50b0516309c6118e271cda05140bd80e725323a844e0875d1e8a452430e903d22961c4c765844902ce0504098428b851637fc89582a7a532383a145c42f03ea02941458bb3028a13d40a08e6305434d0405a428ba252452c124c167028a3e54109c4492079044e0118bdf0006002471f8f0102263a041098f2b27a23c548958233a5323ae2109c23324361d747a287650aaa212c21782131e2908ce0288c4f18a6142c09c814109f24a6475c91391382080c11e87650ec21e743f2861d17f6470479541138046002471f80e70226050421984f88227002408982e11e55044e001800917be3c0490d87610fca1d747a287650aaa01240118e3f01ce313c017811322ea103421784a71e2a2ebc81c847721a213e43478233049a17bc21a85c51fae09c48cb4113800600245ef8f0124361d843f28049004638fc0738113028a46ea089d21b0ec63de402480e7189e314c21784051e2a4344119852709ca0b42011cbdf000600240fa802f00a2044c09e939309da314478087631ef203f478a8023094e149c9e88f2b04671b7c7974023800600240178051022607d46288bdf1e0203f478a93930eba3d143b2855500463a04109d29927a23cbc1818eb9048a46c2011c023086a00bc028811303ea314407e8f1527261d747a287650aaa3cbc88c929927a20c0c75c87d521c9008e0178051022607d462880fd1e2a4e4c3b18f790ec21d643ae8f450eca1554276813d1f1a3f5c2e282712232084c928929927a20c0c75c92f1278e008c7974213a2323f5c1388c5103ea00bc7d5917725324f441818eb925e24f1c1508ee50be103f601793930ec21d643ae8f4508de0ddc7d591fa800700245ef8ce1006e33e4001821301fa3e6467984e70466331c9a0828b0e2a3402119cf99160a2c04119861d051508ce7cc8cf317be33840e3c2411692340207ecbdf19c200dc67c8003042602946538ee719e604149b280df0516331c054c8530bc9000e0048cf908e62f7c67083f3006e02a4653816d0e520a2c94c8cc7253e09143ae80031e8a0b3467991650b8a457495783af04e20e6411940a980123e646798bdf19c200dc23980a525320514663929f048a1d943ae87d71e8a02a467591bf054e059c138823102860674014834507c221840a08386815300245ef8ce1006e4a64663929f0eba3d143b2879d02f605147cc8cf301ce2c1458080a501fa02a47af816704e200a4364918b10c218842538141049232da07ec47717be338494c8cc7048a05ec0a28037160a2c04005804f084e13543108cb7217215b40e384a701f90c0e75b90db1e550bae27484eb0ff90b8622c881685bb115487742d38d4e0f4a162c5c90b9647d2160c63b16ed04c6098854085771fb432693d11d4a10bc422837b0a7a2a12159c45508f208648d083b8855701dc23f428f8b8a0b82135c5b3256904ce028826b1ed100a61a8813300510a2e0048cd4850f09842ea845f1ede1b042e842318dbe3402115c891001233ca109c00919f907f60fe8cec8423466c7c541e9a10e016c66541c5828219ea0dbc58f157106ce2e3863d10b9063e2c581dc81cb0aac30582b28173080c11e81750c160aaa00dc5db0035029e122824b1955006e118901304de0d4c1a8909480132f7c0049301031e0024240801b04be230c0db8051005e02e40538eff1df2123c23981130886389486b80e502ce12bc0a090268173006c004818f011a02e40d98c15025506ce05c801b036e00bc02880090c96230c0c7808d0366044c5c1812a837b01c405182b283673a6c2bb8e20817306dc004825f0c96230c00d818f090226cc20b808d028a03940bd80b91142462c349875d0966130c18583231e8a414c310826f037a06cc27c83550c0d06ce8a3914b04e2059c0d98684837b22843ae8f4500a23a6c6098c111dee39a48a3914b227209dc139816f060610c20dbc00904be192c461801b26b6063c66e8cdf197a336c2398245036e202c64f41b7a6b6336c273825f19be039466581730aae338a0c7c00926020024240818f061e19dc03b848f088a167496a418f803600240a8c10f011a04ae240859d0c8e4a3c222862d0fb2019c325901f1e9e097c4d9810724d21aec79b9389046a0874137410f8c96097c24089b326b605140bd80e501721a4c18586210f2a462c25388c10f19041e325825f090226cc3ec8f4f115d03ae6618c9b0b4a3302072c17b0902051405c89b3115a1f6205cc077113202e2070c4811366084c1439007251d029e322800e8013191c004404b80ae11bc01b83f30112091494f92590e960a9c3ae86870ace09cc3f6811506d649c429a849b1f8e0b044188ff90f421afc416402d8dbe)) (q (ReplayFast.packedGroup 6 0x171446840ad80060004012805521b61dac3af89c105321814052801500ba0a749e88df880bb436c3b5875f1382403c1f9876d0fe21dc442687e300a200bc4d8827b08ea0224217884509920da4956805d0ff50156000800321b61dac3af8051005e26c40128605014a02b427c805513820a640758e3d053a37ea075d21b0272270414c8dc7016a39fa02ac001004a000c86d876b0ebe02b427c8051005e26c45ef80551dfe388c60b8c150a161872056c2411f5e49b40a0805597be388c7cc8ef6804b00040178003004a015427c80ad21b63d1c9c840ad804a015427c813b25320474000800308ea02945e98bcf17be3a7490d875d1e8a3f5c0758eb722020efc05693d101fa0532075c0552532000c01284f902762f7c74e921b0eca15541524055a5320094000802f1f6a1dac3af88a101d60154257939117be3a7a02ac0030002009494c80eb1f6a1dac3bf875f005e3b9c278816d023a042402a811b026608e42ea82cb206219fc826411b80023ed43b5875f005e009494c816d09e21dfc0758ee70212047405283be80ab00ec09d8055024e0d141658bdf1c95042601780ef02764e4402a81272796393a077cbdf1d8903ae7da876b0ebe22843f1802f1dce047402883f3201e486c127856f027204ec2e284af08b203ac72e864d037103ae22c8239014a03ac07786030dd219e414940ef8aca17dc8b6840c81d711642ff8565081a129c85e848e8153112c9534025a68202a40008003004a1d747a28fb521b61d9c0568bd3179e13b45ef8e9d07e603f41a38ea727a23ada054c00308ea0004012875d1e8a3fb40b38a291d25009694c8003000200bc9c98131015a1dac3f1811d00a22f7c07589b1004a3be42af8e69047a080c981863f1df90096000900f015208e488c8433094e0094227811081d7055c5ef8131000200bc9c9811d00a2000c30280a51d363abc1f9900f0152093c11c90c1086617140129172815b436c7da8eae81530004807823902ae0bd402880a5021207342ea897508b219344cf86010aea48cc37584b30cbe19f202ac24702763eba003c4e715fd000602a80070002339c9e88cf68003015400380ad19d2000401b80030c0a02a465780eb253232fa075c055000e02b4674800103fa000a054cae715c602940248f9d059606b41ea80eb197e1b3414b8f7503ee333427980a9194103ae7ce84590ca2037c9a0827f06120b440dc40ad800e000400193d1015a4a6466240ad8cbe00dc23a8605011a029414c827b01d632d44e0823d0eba3d148b28f5f015a329402781671f3205140bd93330286046c6788c1d06a2050413789c481d72bec0d680eb194a02a477384af145233c2075c04902f6209427940078006000401b800715e22bd43da824c800f000c2f08001006e015400384bd08ae4a648ae8159255e222c26f82d70d3214b4610909304d6138a003c5c70bc200dc23a8089253208ac4688ee70ece486c936853323ee15ec2308dc7195500065ef8cdd01d6178400180a5000e0004444400797be3374014934110fe336a000c035195a001c0008ad915ba171c65e824f0e7625c41228f69193e024c2b28dc706f207a2075c05517be337c9e88cd880ab03bc075805517be337a02ac0eb17be337400185c700ae0fd402a8cdb1f32093c64f405597be2b6456e85c707ea11d404484e726461f143d6876b108e015413440eb800603bc01b8089253203ac3ae8f451f163314661828b1d8d03ae00180ef2532197c0758afb198a0adc10889c10faa32d40748dc7267103ae00180ef006e4a6402b83f508ea02242e389b119860a2c3e2876b060e03ac8df926d23ee059c23091a919550c1e6618f99224e326a145c4e709e208ac7cc8c9a81df03bc3b5875f0fc60a2c052926d060e08e425e8f9926ca20dc1494307a43649b409c8239006e19343d58449223a03642b2840d094e03dc1bf935524650a2e5ef8cdd082e000c3029299197a09ec3268ce3114a1c0431f9365148e155c66d4269a53232f2077c0031f1603bc126d299198503be0018f8b00ae4a6481e8449237e449c0b390d71935008e07381452675000e5ef80030012008c0778efb1e4209a476e8307028a09340b390d715f211247598241201e1d94145879d1cf606a481e8f24849b3b74239805104b60dbc12682471d663c943678e7a860f11cc71c886902da409a134c08d014a4d0475982691c7205b412d83ff047a0a7473d4269a6823acc6238c45011a0d4430e814307fe0972077c009097a02947cc8457026205648ae92af00520efc85e801d0d3203bc37b413182ca0344089c6c70de212f40b281c922ba137c93287ba820b1eec8ae402981be0412011cbdf000600240178023022611cc098826907e600a472192991c1e4a7c12287650eba054c3ce863504e21714183815725a606a46ff4307a532383c1228e1b1692391a014c00300122f7c0118113026209a401783070052486c0a08313253247dc94f8e5486273a1425789c126823af2014c1450eca1d743d88f452296451c0b3827121ae2be40ce844307c200a475e8e85225605d478c863905f500a60a28af9062642e4253802923150c4e285808d005209bc3ba8e62835309140d44307800600245ef8023022604c413483059b8e0a2c807921b0faa0504181d29900750a2e0738145248e0bb46e3817b0eba) (ReplayFast.packedGroup 6 0x2012c0931e7e48ea011c0250156008c015803701fa4a64025805b000209144d882b7009e20a444540ab80b60004025802b2532008c01b822b01fa171c23a8f8d1f2e326a011c02b006e03f494c804b00b6000402889b10246008c5e58bc7105e3a94217884b01561a9413e87e3203a2282011c04b01fa171c01584751f1a4a6401b80511362048c1f9805b000202244178f9716fa008c5bc842f109602d413e87e30f8a145490d402b97be03f494c804b00b600040158cbd19b62b7456c873b048a218a015c04b01fa4a6402d800100a200bc4d888a302462f0c1eb8113110e047482b802b1142411c455402b8096014401789b108ea1d943ae85551e8a3f5c13892d30055044e44a804a81fb03f40898bdf001d044e07e811b2532012c02d800105ba337c74f90db1e8e0f3207ed299009611d4302805b0002029432f80fd061e0c4403b835f15f64df414b90ef111a054c22292f1175503f608d929900b603f466280372532012c02d80011f2e20bc2298211111503f602d800107ae4a640258f9701fa436c7a2875d0226073207ed29917ae2f6c08d805b00023e5c4178e0d01fa3aa208ec5850d423d0c37d4113835a012c23a8605014a09ec0a9823902261f5208dd2990096181402d8001014a3ac46788c3f1882436c1eb876b0ebe270480786a504721f540d6811398ce3d0c214917281f72ff422190ee81d7114c049404b801207d402d80010a6e02240258b0116062f7c0c58f9719c233cc65383f3006e114c2769299198e4e4c3ae87631e8a1fb47bc934f105e33f4675823108de015c7a691bf0a4e1e841398169095212ac2e585c9058a1e2a025c04b00b600049a79299005e01440fa808917be062c7cb8f051d4230946118efb1c4e3fa4122882f027a13b43b2875d0ec23bcc3a287b10fae3d143ac83f508de3f5c3d0827104e6171407581bd04060a7c73692d31ffe104c76540eba5323a843208f088097012c9e8805b00024bb426884e10b5248f4253882f0b62317c9c290b9176103a623c89b309a2194c17d84431f8615341ef91c72455015612286e7038a149c2548405095617bc87a85cb0b92209c2ac404ba532016c000934f004a01540fa805b000214dc7cb80e900963c942498c6101f903a60fa8eb317c603f4707404b885e012c122872480ab00940fa805b000230d47878eab1e323e5c7f482451c621d943b1875f09da04f42aa8f791e3a43d487286df086a149c20280b4804b016c0c5800080473a947c68e06803b25e41a14001a53203ac0118055004a00047048457097a000e0ac915d255e14b485e801d0d32044c37b4001804a015407580e901f60d7c0008003004600bc0288f99028a2f342e380b70e0218ec972827102120bd44e58351208a2e5a084c4610ffe3fe207dd2991c163e6475740eb81d201540128001005e000c07592991c1602dc44a863b1ca21ef46e384f881d703a40118055004a0004001929909ce03ac01d84fb02e503ae5ef802f01d638146e38895110d03ae0ab84e70b8e11d404483f311a210f43b988051fda059c0ce80b707c21c0431d86df0aae1d02074cbdf0046015401280010006181494c81231d6e3a7c5ee8e0d1f32039c7588305028a05ec8a4871301d201741a8823904ba050a074c08d00761e5413781410e6e096a056c14923521e7c1a88259094a07bc282845120ae04d4179812880570a9401d402397be01540018605014a008c05693491f3205140158eaf01d2050415084f881d302b4000800308ea0924813402b80464d2405680e71f32015400080030c0a0294075802b01d200ec72785830ed2096c15d875c8057051401540eb815a051402a80030c0a029445c80550282486c3b18f79269a02da05ac02f00a21d5c3b593b0815b4d240568055004a000400186051c162df400a80a5016a03ac7048223052503ae04689e109e902d621793d11c0d02b602a835f08b200949a08b7f02ae1754130864d0c924cf4300402380aa0094011808fa5323812011c055000200bc0018475004602440a9876304e23de41f58f99011e00ec74e8e9b078202da047cf9904ae02b2011c001005e000c23a8023011e1d747a28fd704e20fac05a9101274102d67cc8239015b194422c83588047008c09c80030057181405282a080471164046802b0c1a194442486fd0d2a3e64011402b8006175422c8605014a039c0248265005501560128001005e000c30280a50532436c3b5875f00aa02b40758bdf01ce403c04789c1048204e405a80e91cb103ae86d876b0ebe02945ef80eb097a4d9470982411f5e04e485e903c81d70a640178605011e27041cf829d1bed02b6028802f136202b45ef8e24815b436c3b5875f00a200bc4d8808d17be307c60d900f047201740aa40558002000c86d876b0ebe014401789b1201e270412080ad00aa12bc6e38239175a2eac02ed06701f50156001800100aa02b486d876b0ebe403c11c921b02721dc442682990c0a029400a805d01d602d42b9861b2666227417240eb81ce0a64074c04900573e740d6838f005607dc14b40ad8002000c86d876b0ebe403c12082391382015401280ad0faa2e046fa805d0596385433f865c815b000c000802500aa436c3b5875f201e08e44e0877300a200bc4d8829908ea181404480a5015a37f45c58b8d1eea06b407491731c6e))) (q (q (ReplayFast.packedGroup 6 0x8c0008d6d01063502011c119006604542c780b508de10bc20187ef0fe61f8c3ad87731eee008c92881331e99008e05a8009000202246a4802307463512099c1fb04f6050a08cc001016a2f7c0048d631a7e356c3bb84e70046357a08ac00124ce04540a28839000231c40048c7f016a18f42e38c5d023215940a74115822a000493380b5006605343aa87e1029215942de81fb026610bc03a41338fc2052400480011ada35bc6a0863b0265053608a80091e8a05a42178f4507e602d408e80090a1600040b98d491b062b2c36f86411e9a34e454782710df64b4c2258b2e822b0fcc0009267016a002408a85650232054c0a487e90fc215547a2816902e635246c190f505363d320a4c0330002052208cc0b5001200040a641158c72000493380b5001204640fd811502a605360a681451071054e05a80010066054c3f08149815605246a041538002499c0048f4509de05a208ac1fb07e6000493380b5001202242b5856d0ace053c01981531e8a1fb408a816908de10bc169840302e635249288f4d0eae09cc3f18591080e20cc25482eb058a1e820b9cf45016a000404485c721b6464c0118d4482d300046b690db1a81054e004800102a610bc6b68d41026635ba0a9c75500664942099c5c70fc21eb413d813300561c84158414f800231bc0a28839016a0004638800918fe4e8c7a18c72828b00040048c7f274a31c208cc63907e6000493380b5001202242df86b3028a04643f487e10fd615547a2875b029e054c63f85c7232605560118c7a82a71fb47a283f30002022401990db022a2ccc6b6846f085e211420183771e9a494408081d1066209dc1398792829f02d40048001029a436c6b68d83085e3d3487a829b1409053663f936d190104660a283f3000202d400480890232052463f8c810b8e4db40118839232631ea0a4c009000200cc0558d6d1ade436c7ee936c828b0fcc05a811d001200046a480b70cb6171c0118d450e02155c31a886f0e79046605a856d028611d408c4143800202d40048c7f1ada34e42178023023a00240008d830dbe142c6bd85571eea1bec544411987e6000405a80890b8e09ec0998c810046046463d413380020f8c01984e70266101c21780231ad104ce86d8771103a1dac41d83e309ce00cc00084050a261434407907705461d0c6be8d6f08f2164a05acbdf023a002400080891afe2cac63e8d6108ea0fcc01992991a8e09ec86d876b0ee21db43f1884d0eb21fc405a8d6b085e02ac7b18403101e101c2b2858f03f612ac25485bd0c72156a05ac11d000231f40048d7f2532351c86d876f10421dc442680b51af23604093c4e708ee11d438085a30aae163c4358542816b047400080b4823f204441c936d12e6085208ec0092532000408f934f1a8a047402d8c7b21b61db43f8876b0fc611d432693d11ad22f7c6af8033085e02ac20190ad101d047e08f855f024d04c60008d6518ea1c040154127823a04c413d805b0002193409a8133024d04d629b87010aae18fc5234131a532016c08f811d000231c405b8557207a112438182ff1a35047e94c811f016e047c08e84590262205c02d81338002320469d8031085e4f446b74131823e0004093cbdf1ac9047e08e811f0c7e09ec2ab87010a6e1934523411f8aae139c94c850b000200ec3718bdf1a7e047c2908525094e04e48c588b2823f0fcc94c800100b631c408e8475011220447a287ed23264f446a08f4d0c1e100a08ec001023a2f7c6b1411d8002008c6bd84732532352402d8c7f023e049c36d811d0aae360a093c001024e34e4094c64d0b021b2c81e412780024a646a4805b18fe0144101864d27a240f46b686cb085e1594251411f80a2000440888151e8a1d647af82711f3a34e47b193d11ad9047600080231af6139c23992991a92016c63f85250a42129c08e8d3927a213746b684c71ec610bc1e1411d809244648628d57027e349a08dc5250a4204e48dc41138b8e0b0207ec5c70fd21f9c2aa8f79263a14a42f740ab885e1022040c0e7029e489c0f04073887613949b4861e80470d2c0118001015600cc94c807308ea4d3c0408d470b8e03f46a0842f22860fcc04484ed06661f1c3f787e524e203fe851840681fb0d7c4174081804614dc000808125da163c04180b5965a20ba040d0db0ed620ec23a83f3000202042178d6b0b8e4e8c19988731a9d020686d876d0fe21dac3f1883b0066000440780310812101c0fd8565094e137426388451ad634c49d183fb1a9d01ce004800100e64d3c6bf407381564a6400080091a922cc4039882f1ad901ce0048001166607d4011803307e611bc2178f971a4e01cc3f787f30fc60ccc3ad87730812101c2e585c906ee49447f6856b095203fc0ff8205010101ce000800900463e5c69384ed085e430c237803300a20fcc04488450806131c26e84a71b06101c36f87e10fce1fac7a28f790eb63fb42938073023d02ae94c80010012016c63f847500460fcc0448c7104f64d3c63e863d015645549768c6d0b1e1b0a055c00118fe499c63b8777000231fc31e85c704f611e427284ed18da05f43bc855280472f7c011402b80a209ec97240238002002401580231f1e012e94c8d3e80573e3c6b1402380b63e5c0008f8f18ea34742768023269e3582011c00101061ddc2c792ed1ab50006011805b269e) (ReplayFast.packedGroup 6 0x3542004c001191e11f40018cf10012008c15881fb005200ae120823d199e3dd465840238002000c6788c8f08fa008c014c52f18f1008e00087af0ebe000c6788c8f08fa2bac5778239048208f46678cb1036217540c781e519b6486c09c80cd13e10026000800319e2323c23e823904e23e747b78cb1004208f405e80c518f1000e0008c8f0472091411f8c79205e32c2000c0090046016c001800100520d2c67740098006008c004802b000200a41a58f20805700ac000845b000600a401880230f9a015c0398e771cd22e945d48047043243b2039c0570002000c01480231ed60d2c77b4057800222ec02b8001000600a4011834b1e15015e018802b0066436c3b687f10eb21dac3f1802900460ddc422842f0202101c204856b1011000602d8003004600a40008d7108f200c40048d75005631e404187cd0b1e34cc9768d671ed63574217859280a313642df402b80620144052802900e600ac02b91991d3a0fcc23285c708ea02240b1815d022a12f411c863923e101460288072816b02d40f940a58056301c039c001253200ac014818b1a89015e01580290012000402b8d49110235ea02bc02b005200240288c071d71014612a802b8012008c000802b1d66035c6ba402b804600040158d4300a2359c0118001005235c459180e880a3008c00080511a66021463c80291ae211e4018865321de0b742218d5d085e1efa028c0230002021463c80291ae211e401885c708ea022412886531ed643bc6ae844507e627ec1388fd70ed61dc402b87c5109a359c97684d10b1e01ca015d2990052008c1a58eae80533e3c01482990056000e22b84bd006217840014029a5323e3c01480510062002401180011a8635245ef8f990b8e34fc36b8d1a80533e3c06a8023000200a46a1808518f100a606a85370002029402d802918e103565ef8299006200240008f8f00563e6402d8c7518fe31b41f9855c814341dc7c38406808b308403b84771366115c27e814b01da395c5f4402b8062002401180011aea171c6a1863d00b631e49b9802a806301140508030808b008c08d8009023a3ac4792805b19e200c402280d525fa125c31c8328823b00c408e844902c6034208ec2850061046e06b8031a532000408d80231ae62cb40188d6b023a11fc6bc411d823600040118d73006235ac22b82fb1c2e35846c08d4702620472018c0010236351c08e80010236008c6b98457001235fc0228203006210bc6b0845d097210546bc84e31b0214ac2db85b30c7e286208dd29908b2049c08d815f0de6084c298411b824e046c02d8009008a008c0008d7518f200c42ea8261004600049e8899f1ace15fc2178d5c824f046c02d8009008a06d40118001024e35d41e88c7904064c0c31f8d76824f01140da80a50525046e02281b500460004052811b1a8501160228127028703547c8413388ee26ca08ac1632689015e3b687f100ae11bc217841f108a163c26380330ed61db43f18759022a01d2093c00105c2049c94c8d46824f0b840008d8100020b840048d7f04f6008c6b9909f1ac2115c31f812700b631f40988d7908f213dc93c82ab1ad610bc147887c826300040048d7f21b61dbc410876d0fe21dc4426876b0fc600cc31f827b0e02168c5bb858f087617140988d6b085e03fc4224131800200246bf8475004635cc22b8477084a2fa42638d2502da151a093c001001235fc31f827b004635cc22b8c211ad643bc6bc870110b610bc08ec05b18f901160118001008a047469b820b1a6504760228023269e301c73c40458002011469b8023000234cc052811ba6ca0a4a022c02301ae02847298e791cfe00248cc8e851cd609ec06a88bb008a39cc21789671d0e4c1c973411589ba07ec253840b0b7902d61be854d0103140436881f280473e3c02d9299004600040408c7102aa00045ef8c7507e602d40048c7f0b8e11d404484e7087a1f0c410884d024e3202040c023016a2f7c00480010102358c69f85c7010618f42c792ed0262357a040c0b5000202241f98081022a11d42e380830236351427387c3109a02dc31d9290823702d404081150106048c4178022822b008c0348477001200045988119105e045208cc30b062e019c1c1406980d216849994115823a002400080b50102008c23b89b3022a16646bd8d491662142c6c186df0c82155c08c85ad0b5e046c2468375026616d437d86550d4601bc4dc41339b06142c1ed86d30d2e138a08dc9990df63eec2da868c8233360c5988aa50cd21bec7dd85b506ca1adc2d8867d140212d43c44115800204740048d49016a35ec59880231b0611dc4d9850b0dbe19042ab8a9f1536265437d8fbb091a16d455086d314d21adc3908a9c8103008c23b89b3082e02d400480010b1e4bb49999249003e005c0108069010235ec27381150ed6204c6c186df0aae046a08ac47300022cc40fa86a700a23fb47da8f5f02ce05c40b78d2704e207ac2ca88350f920c8c1908357206502062c78477084a131c97683f300a2000404484750b8e02046a284e711a210f43b9882125c6184c27d85428103171c2c7933300d2005c23b924925da26cc00090db0c7a0f8c3b584e509da139c41d8b271a46286c04084f8804702d40048001023204542c7802318fe31dc63884750b8e18f413d8619109e1dcc7c54023823204542c780b50012)) (q (ReplayFast.packedGroup 6 0x11602d81ef03ee073446181fd008200e47b581dd044e09340fa842f0e02262c98384188083010402d81f68083115c04c81eb251e07f4020815f07b200e47b581dd0af200cc022824d00a610bc23680750eae1d543f187ed080e4a84253858f039206ba022d2c50071010601c8019a2ba062c25e91df009240a417b8bf9003244da01cc03917be077201eca91078e1f8201cd2990072097c09881ef00b607dc01e824d2186074201cc03d049a07f423681ef026200e402d81f700a610bc6a987570eaa1f8c3f680ff243d00f69e8804504fe01040ee8131007a07440fa92990dbe15b40fb809903de080c11f864121ea3f9c41e883f0f321f947bc91c1105e2fec0e6805f82721772022c04103ba04c422b83f308ee02649479299207a07f40f781d10b8e3a5c23f8839039a01148db826c80833f4422a8477026209fc93f845508ee02640f793d103a207d40c3823f039a417424781fd0f064c74253888e807b017c23b92df026200f403f859d008207bc0fe81dd070a03740fd85ab034a070c12e40dd84da022c8d981cd09e2295406e81ef17be07748d981cd08ee4b7c098859d03fa11c476b825da7a207420bbc6410aae2a1206fc12508b6036c0fb803301be07bc04c845903a207ac2468445088610fc12e840715961f843f581310fda1d6c163824d00a601d40fd82cb098e1334942842103fa163c0bb862d08021702165c44308b6049406d81f704ba037c0f7845704fe11640e8848d087e153427081f50d6e1b7c3209209151d0b1e221809903d62ff212ec09903d610bc5fe824c84b71ea4088420582d2177405b40e9827a050422180df01b6081407482651396088a102c24508c2272c13440e981be050409c81250886403c3b2879d04aa00ec18280e9058e039c0d4918b2292081425984c30cfa0b442bc859b040d095680787650f3a04f409c84451f7a097412a82690352096c9698f75035a09642b193b703c5049622a845708b6110c07981dd024a050409e817d139609ca092c455059609f422d81dd08ae03cc22c829d091a1114221843f01be036c0b78171048a3fa43b2875d0ec615543f68f7902f61b7c2ee864121ca4c7442b815d087605cc0c08527094e1374271923d098e052c02984230b1e1aec1674011802210dc092400180020e5a182c00108cd0bfe000858885f700041d842f580024002175c00116710ba60008b6885cb00045b242d780022d9a169c00116d50b2e0008b52858f00045a642c580022d7a160c00116c10aee0008d96856f000464942b180023252155c0011bc10a960008d8e854300046ec429d8002373a149c0011b690a3e0008db085170004643428580022d1a13fc0011a1d09f60008b5084f700046ed427780023712139c0011b1509b60008d0284d700046ca42698002361a132c0011905098e0008d8c84bb000459d425b8002361212bc0011b2109560008b3c84a30004684424f800236fa126c0011a1909260008b54848f0004646424380023752120c00116ad08ee0008d9884570004647422380023222109c001158508460008d9c841300045a042058002366a0ffc001190907f60008d1483ef000463541f58002345a0f7c0011a0d07ae0008b0e83d300046c941e1800237920eec0011a1507460008d12839b000468841bd800237a20dcc0011b6d06c60008df0833b00046f1418f800236f20bec0011b7505ee0008dd282e700046e841718002322a0b7c0011b5905b60008dd682d300046d94163800232420aec0011b9905560008dde82a700046f3414f800237aa0a6c0011b5d052e0008dc8829300046ee4145800237b2098c0011a0904b60008da6824f00046d2411d800236a208dc0011b3d045e0008da0822b000464b40f38002372a076c0011b4503a60008b4a81b3000456040d780022d7206ac00116e503160008b62817b00045ad40b180022d3a052c001167d02660008b0c812700045b8408980022dba042c00116d9020e12293150be101ce4a982a312c1015e00f801701e5011e2c081dc804b09140124035800237ba018c44b0892036411c84628007000c014803100021c146d84031810a00a6000800319823b84647400380b600a400180010062323a001cc79000618fc67a403188fa031422d849480530004647847d0c72000c63c80c520f9002606292348007002467885c7000600a465891f70eca15547a98c5d0aca026466d4029801233c400180290eca15547a9856519ea4ca47a18cce8057087417440298a66024c66d800115de323c2c38491004703342834009800600a4000802b1962323c0118c79006a116423e85d503e603340048261199e00c413880bf1e7204b401081168063000464780cd15de0abc3d7875f0a0e4e44651402b80022bac5778c8f01623e740c78c7904e21c7466d4029800600040148ccf191e0984066800880530f9467a4023818a098c004c64d12bd000e00086050012008c647800319e200a4658823d047631e466780c504d900a6000800319e2323c23e8aeb15de0f8411c902f18f209040158ccf0362175416581e5234e33d40668acf06821a32011c2390046000411c80308013000411c8009005200c679e8d0f048a08f48918de0805308e4011cb9f1e7a433c8168a39058e008c3ea824518820822011c2391e7a28e4163902d219e35cc59282430412) (ReplayFast.packedGroup 6 0x5c40658076810b293c8d3818880ef01dc10f817080ef116466f8cdd08ae000c273845b18ea021c238807719b23b1c40882b5103e05c40678ce310fe001c2ee83ef158901de3e9817080cf1c340c6806680d701dc02190ef08ae116402d804300ee0b7433b866b02c2048c37a806b260202149bf80d904fa02f412480930dbe2382042c06b08b20b6c16c914d05ad01ae03b8043092e058422c844300b611e433b830f0e1a154c2a684d100d6061416b406b88b6116422b812300d619dc187870d0cd61bd403b80a901b202f412480850126065431e80970d1102a622280b280d7061401c4043815211ec03b81090206043c01c80d3008601aa087c1090152040c124835f17be09f402d80d900d644ac024820882134dfc054c35f00ee370c0498299061e0c4414b8085058219dc38980770e0218fc5538557017a02a499641038b3a01dc33b830f08ee123c22292d4811301a403f89b3207a046404480dd0206043c0de809b251e191c2ce844505fa047c092810901d9047e0f182e2821f01fc81e808901ba016c08181631fd21d942aa8245263a053a084c05b02c63fa43b28555011a3a5c0de810f0255040e03f84b681bb20bc0a9408980fe40f429b8557006a155c20b805b010e091406a8089022a3fa43b2875d0aaa037494781b1247643547a986dd0dca0fcc1fc800d07ee1594416817b210e1fdc08e8431227103762ab807f00d204644d9903d010e111422a817b07e643540d886471e9e1674804862d05fa49a47d6870f0d7608d433286730b76074c2c640ada53202dc2ab816900b60a2c1af80ad01ba06e437c823b1ed605bc21780fb905e053206ec05b0516026c9479301024a10bc0a640ad816e155c0b4828506be01fc056809b251e191c1b6812501d2110c425843922ea060411d84a70aca078c1eb84e3088216f435d859f1f4d02b605b805b051600bc142835f0bc2142c0dc85c70c761be4084823b1ed602b40b78269027a083421c407f80fe037494c847d08ee10fc06fcf8f007202dc0a4805b022a1934110811d2256446c0bd40dd88ee11ec23e807f253202dc0d88149006a016c7c78115012e00e206dc05b17be05c2062c05b0561030623e847900fe053a04bc2450c7a171c043802f012e3fa203fc47900fd02662e386df0c76021c98e8ff110721444763407f8aae0264224847d1f1e00e403f84ed21ae095a04cc47d013202867c78038813311e42ab847d00b6058c23d81bd0a1600bc03f843b09da143c28882570132054c31d87bd1fe213e4122825302d102660de8a27253205a431f90c90c9a06440ca89eb0e4e275203fc47d00b6058c23b816d08f606f404c815300fe11f423b816d018a11ec0de843f0c7e193411080ed1382080c89587651f0205743d88271050e174c0ba4099810e1b7c7638839247601fe94c816880eb0f74060406787ba02fa028c00319e501161fa846d2151010602984a2807301440fe8067049a11b41fa804503a2010413f803900b607dc03a8f6b253207740f7842f00663e5c136808b09da3b1c85787e1203a094203ac05b03ee019c12680391ed60774217807e80cf00e40338f6b03b9019e03a84d100ce01fe0e6805103fa01140e8804104fe07d436f87010aae21ea03ac067181207dc23b804503a2010413f81f50dbe01440fe863b0066109c01c8075080e02843f487eb047215543ad92b10aca30b203ac06708ee10942c78075039a02640f584a709b616b407d4075808a0744020827f03ea1b7c02881fd0c760fcc2e3803909ce11c43808615108e0ccc3e2826d1212234c1aa406788ee01d4212858f008a074402881fd0b8e010413f81f50c761b7c03f845503ba036c0e684710e021854033884681b70b1c03fc1f508ee01d4212858f084e008400b8051007202640f5807f039a43bc05a850109fe4a4c2cc85af0b5a077c33e869f09b501fe02281d1008209fc36f805103fa18ec2e384710e0218544238803102620ec08f8215256210140ee407580ea3dac01c407589a20734020827f098e01d42ab81f480eb01440fe804503a207740e6804104fe07d423884e70dbe1c042a1881f00cf204c41d92cb0429014623d804503a2010413f8039013207ac32381f50dbe014412687d90b3a483c00b806703ee4a3c94d844503de0bf431686410f0e078c12886fb142e17041f28a8f00de46bc4da4051808a010432381f500a21bec01c8f6b03ba074413f928f2536125c0f780db03ee10bc0bb81cd041a037a028c04503a2010413f86df00723dac0ee929b092e07bc06d864103ee10bc547404585c200e2020c18b253200e47b581dd00b607dc01988c303fa073423881ef008a010419381f50e0201441268053085e262c0818a8b032a27cc271853d10cd01060fa80391ed607741f9812903a2230c0fe847108ae310c136808b0b8e13c43e185550f8a211c31e8041013207ac38081130c2a0a6c2c7917b26521594128820707b1011602d804103ee07bc01c8f6b03ba230c0e68457008a07d403a842f049a4abc028c8c303fa4f440e885c700723dac0ee84770e0218fc238804103f60fcc22b809903d61b6c133805123d209b404584f10f8a3b7c423829b2155014625d85790b320144212407583de07340fe803903ea18fc380807507ca0a7c151825110b6122c1ba8259146101d653285d914cd)))) (q (q (q (ReplayFast.packedGroup 6 0xf5c9ce815705e2012488c869b209e015c82b82810fc100b609e82930a1618bc1ce84a70ada08ec05691190ffe2d62012cf97008a00940f4802d00b60992016c04517be09cc019800305d614dc7c78039048a3fa43b287610aaa1d643f2802d04d64c0415d82630dbe015687a90e521be0ddc06285670b960404354402d808a000c7c780391fd209143b28555263a0aea012c003008a3e3c01c813d010a030c7f4875d0efa0bec0228f8f007202147f487650aaa02f40228f8f007202147f487631ef21d843f287650aaa00bc1228003027a13b429b806b105e0094253862f21be00b40a440259f1e00e47f487650f3a1374263802502ae44640d4811b023a1b7c06240259fd21d8c7bc87650aaa00bc28593c70df60094062818f0482052413d80550c82191c54740c59fd21d843f287590eba1fb40178053085e02ac8fd841d084215940fd900d0b1e18e42de40c3808a022c00184ed010a3e3c01c813d048a2f7c0618037012a1d7402d80d90ec63de43b285550a1620bc1238ec7018a191c08a86df0c8200b4547877b13b5030e02d8170810b01145ef8537053a032c04282d7085e030a065c04517be0a740018f8f007204f406584a7010a486c3ae87610fda1d643f280d7036a01145ef829d05ae000c7c78039105e0a8426e8053098e042206bc04517be0a7416b8f8f0072049c895882f0541032e14e8f8f087200e2061c0dd054102f60228039048a2f7c001817b263a05cc05ad28f024a026a04fcfe90071021602d82b680ef00dc01780088007062c23c8077008a0784001844508aa116422d80f3055600e494c828f0c8202147f487650eba15543f6809f033a191c80f86310486163c8958403022e1cd44e1824e813f4dd474b824f25a6045a042c04500b608aa001c045013e4f5c042822b000622c40ce409f808a0a9417a850321ad0216022828f269e0aac23c8077251e021427f84cd016902160ce8f8f007209147f487650aaa3d4c2b285c7005e07843208ff90002022c10c80d7017a11e4042845120ae027c0798c5d022e096482082ef05e60d348d38335041e076a04fc0d7017a0aca042c19d1f1e00e41228fe90eca15547a985650f62171c01781e10c823fe400086db0eba035c05e81f309ca3b1c9698243022e4ad42b68175091e19f407983e10e661e0c7a08691046e469c1ed4077808a01dc042809f269e0aaa04fc077251e011403b808503c20864138819d24c2000c2e3863b1f1e00e404f93d7051d027e01781e11fd209143b28ff90f621b6c00082af055a0f8439982030d62096408b4085843211e402284f704160afc0f980b5045a22044ba9261013e12743e58084813f027c41181911aa9021618087d080ef09c4022845708aa116422d82b905560784079803904564a641478533048a19043b287b1055a11340fd8203049e3dd408b4045830a405c081806b23560334345802720e22d0c5c48551003e005c010804f04e2030c2a780cb101a01147c18051033606842eb813907c2274407c84a709864c1482b844308b2277425091a7098e125c11a863904724a042b280771aba35d46b3846d021d01de9b380ef0f1e3a6a022c0cd20e2008400b801f030a15445c48b43020602140358487101a01142eb81bb222a469c03386d10469011611c8185019a2d0c5c4806b0aa220347c1828d0506030c838804f002e007c0818085004e46ac80b8537033606842eb813913f203e42539305088611642509281098e125c2b28639008a4d9c03b800f005e02543b285550bd617c42e386df1e11011631c804501fa048463b8d4104b635aa07ec013095e2c646ab8c73162e1b7c07e81108243048463f8d4904b635fa090c46d021e31f463684ed0c6e31c2087c033085e442a022cd5b1a7e34746a6800f008a358a084c033085e0e042108f55080e10240f38570820703348b440eba01e1d943d890e1055d037e08a81630e020ac2069c2910bb623143ef4047829e011c3828cfa808f3e3c6be8087008e3cb40698f1718b231545ef8f03085e4a6405b8fe9048a44ac3b2875d00f249645f38e830aaa1f5c0fd84a70aca15ac2b3927705be0bc406f8f231f32230c7208f2f095a3b1a06fc0131e5a091428586e72746050437d838b07123cbc1f082a9068a191c3d14047829e11f42978bdf1e06315c62d814f0e0a33ec0698f171afa037c05b912b008e3a0a06fc459043e053a069c14f10a2053c3828cfb1f1e35f401780cd10e205fc23e80650d8a481462b8f2d044e444424b8f2313ee189431c80931e5e1ef400940cf88ee11649a480de80f73db4637402788fa009a004c07b001233840b88adf15b602a60668093091101ee0b880cd00f600246708171028e0024670817108fa408a049c3ed019a1e6a03dc0090c8e338203bc171019a05c4004916919c1002603b8c7508b600240b8407780ee337c0b880cd015101de049800300f601dc0d98cbc80f705c406680a900f502ce2ab86ec81532c1c0b8409784e2048203dcccb0126000c03b8cbd02e2337c03d8cdd012e31d404382450b9e02a43ae913101d502a604980030b8e01dc65e817110064c8c66c9205222209c40db4097826e05c203dc07b069631d203dc0930006337c03b8cbd0c7a171c0b880870b9e0eb464f84ed171246ac88a827119b21bfc23682b500f5024e345817080ef) (ReplayFast.packedGroup 6 0x6f40048bdf02e6006c0a28fe9048a19043b287630aaa1e747bc801904ee055c0d4812d145244641b3819c8033000c0de835d16921f3c0ce80190259006e14c801b033a000c9b28f990cb2220c1df401b97be05cc0d88003037a00242d3827727a2157c13d912b025900260138f8f0072009415b9299051609140018163022a1904026822317be002400d822b0dbe155c5ac82651b8e07fc2b691d88037009c02682230426006c22b805108f6176c15f91dd0de24994082405188ae2f7c00483f3004e01341118025056e4a6414581150c823e3c01c8245010e000c0b1801b0562171c238816523e1013600d804d22820022026c027004a0adc08a804d0b8e0ac494c828b1f1e00e4122800302c62d2405e404d97be009c7c78039004a0adc37092990516091432085ed10861d9c9368008805305e40cf40279f1e009c0148abd1576013409c8051002e01de23e80cd03463ce405d83ed21f901460148f8f0036009c55e804d02724c1422280cd034603dc07a83ed0742073a026c0031f1e00a463d805118fe4a64638802518fa18f43458c79003602140048455255610442b2804d18de08fc03b40859f1e4a640148c71004a31f40288c7f0c7a171c3458c79000631ec013801b07e6021425a8c810e161b7c2ee8701103220442aa90d50bd2245c202890c810b000c7c78c7b253231c40128c7d0c7a31bc11f856d00ef25dc64040519f1e1a2c0148c79253231c40018c7b004a31f4013801b1eda31bc11f80c3001215b4640864112ed00a6013868b005202140284029804e00a42298865018900a601480cb014e2f7c00483f300ee021c00180950eba034c06b8cb281a703640148bdf00ee032c05380950eca15540048e9701a503660148bdf00ee032c05380950eba00241f9808700064a6466180d7a1aa034a053d299014d034e013800301a62bcc57b80a919f1034e013929901a62b4c09180a9198d034e013808500522f7c03b8245012a1d8c7bc85dd1a01032e013801b2231031634580c481873a4414885db08aa11f49558411231a005c14a8a1e8053009c012802919fa0216066807b9fd6008483a90ff229900a6012868b19e2009c0128afd019a141c22981570c0a000c0128cf72532331400d91190f3632d407b90a5047a33fc1d09370804f021434580270052000c94c80251f1e0fcc03d8c7d157a31ec6388c7309ce11c4857808b004631b203dc68b004e00a4043807b006e032c06980c30129034e1f9800325321d943ae855521aa330c9d184f881971a2c013802900064a640128cc519ee12bc2d38cfe804f032c013800881971a2c0658003253200947c782912006191c2604031852211f406680bf02f200c2065c00325323e3c0288cf919aa31fc0e38cc680f74a6401287d508c23312018c6470c45006e25e80850036014401884a7000600947c7807b19fa33e463f8037048a032c04a87631ef208c494640cb856203345828f8f18fe0144283845280f7006c02880251f1e01ec63e82b715fa034c7c7802500f631f401884a701961f5411e8cb50f223d0a065c01b00a2000c012807b19ee139c7c78c7d006e129c04a87631ef222f4291407b8196171c0018f8f00f631ec2388039003601440018f8f18f6139c55e83f3094e03342838c6d01164b6c36f8c8080f7032c018863d094e086c00d8051000600dc122807b0f7a4d9c659901909f1032e00d805100063e3c0658c7b02c62bdc069c02308a5032e238801b00a2139c018863d094e086c1f98f8f0196084c06c803903fe021c01b82450f7a114c668822301ce15942b1834f0355032e06684710b8e032c7c78abd003601441f984a70a0e31b41668811118d032e00d80c580a2030e229913108864c12018c01b094e000c94c80251f1e330c1458ad318e2048c6628cc708fa11c4018805101862f7c004851700f632ac09c81410092039c01d80cd02f20d3c2b18199088d030e0019299198600946628f8f18e2114c042807b89ce11c42e3808707e600dc46890d525b61d9c3f080950bce1032018d2990d160a2a00dc031094e006c08a807b017b230c115407b804a0adc94c828b048a000c0b1821510361d9c93680da8037230c0019299004a3e3c03d801b004203347f5401b8522176c7fb806b08f60b0c83a914d003609bc7d6839b008a1f7c246909913e101ee001864701a500c62538003253200947c78039157a2aec05e800908aa00c463c84b1097e3204829807b008a15948438f410522006a018c031017b000c7c788c318f2009463e8039094e191c05e856d01a631ba05ecf8f190201ee7c7929918e2000c63d802518fa201c18d8f8f253231c40018c7b004a31f401c889700f502165ef8008806312e40044025a5320092003c471000d00967c780250c9a00e422c8370804b4d3c3268459004a2f7c1b8800902c6045412f80370562037c31f80310456155c27381350d7a2a9c13882230c861c42018c4590c9a0dc408a825f056218fc3d58449269e037c8648bdf00124d9401882231f760f9453b819701a1011623e81f2805b0c7c1868319063a19c4355933703e21604114402590a20a2a001d34f004a011494c835f01f6011405080252532011402d828b17be05bc217802525320114149800317be05bc7cb8269005a092c11d81ad08c208e409e805b051600cc276828506be)) (q (ReplayFast.packedGroup 6 0x1640004085a532394203fc0c7000101e6066800080eb02fc000407181760002032cf39000101760bc800080ab05fc000405383060002028d2991a89013e94c8d48809b4a646a0404389060002020c47d000100f6032800080772034000400da532003201cc747000100d6000864f00ea02fa016d0750001009e1ed80270e561c7c39c8a7c804f009c39387331561009e53c871914f500963be80110599006e787842f1df500661c9812e802b0964015400d8f2a02ba005ce5f00010016071800180b60004002825f000200140059299016a003436f8f8f00720024017806b0006026c94780e902a2486c3b287610ec615543ac87e51ef21774102816d058a091402a400b97be0a740008005001200347c7803900d6000c94c81530526002c2ab810702ae0a84217912b13b2049c09e8dc703d1003600a805b001a116401a401580b600342228001000a191c00485e11f1e00e45ef817b002a052494c842f00a602dc1228fe917ce1d7403c92590aca1fb40fd84a70b7a163c8508420802b0004002847b0c8e49545ef806b00d24c04070859d023218b417e811f0e1e17d4454400d80024a3c002400b852600043ea84af16920092000c00b000212f426f806b02b20344957915d0d32424c9a285b30b5a081a005d145000300341559299051e000402d8f8f013e0022000d299051e2f7c079800d05560fcc3b2875d0aaa000c7c781550072002c0ce8e970b8e48ec8db8117054a371c000400b9f1e00e402d80090006055400682ab17be03cc03581510c8e090c235800a801b4a645ef80f31f1e00e43268459051e016c00493d1048644ac1108116801710bc94c828f1fd209143ae807917ce1fb40fd85651199001600a800d000a000c0a740058016003400280091f1e00e401780190c761ef400184f901da4a0c0b44015803200147c780390df20ef4005c019000a171c7c78039001200bc7f482450c7a21747fc87650dbe15543d8879d0bd600540ba8203055a09e406a8027037e002c7f487650f6218f40ba82030ec21d640178071065a401412282ad04f2171c2aa85eb0ad21e7474b8ff90dbe1b74372875d10ba021c1f3801b0fba13a43fc8ec70861009e19283e70fba1edc98b40159f1e00e400280190c7a171c42e800d004e005400180ec804f000c27c4015800a006431e8f8f007209142e380091fd21d942aa906c801b006400285c71f1e00e4004802f010e139c23880151fd2091431e8ff90eca1d743b386e50dba15544268ec7232623442f58f4b07f200341fb8565004e20ac05890870149009e7f487650f3a091442a80272271006e017885502ea080c3a98071055a1f6c196827907cd005600480191f1e00e400280152532006a013c7530fea10c200dcbdf02dd0056273802f010e0fcc86a87e1253202b40e2803b002a4b3c1de4015805e4a647bb8407041a08ea002c01b207a006c9a4800900323e3c01c801b004e139c29b804d08ee112c020864d08b211c40178087005a001488e86010aca160400a82ff0dd61c2c02180cf0e02013c0a680ab085e00f2027c63f154d010e0b7823d0421005632684590896001430086db223a15f42b28477008214dc02184e7005e403c3b087630fca3de42928abf02820054139805d02f900560558263098a063a002c4e7009e129c23b84490082193411c900f0ec63de400286cb0db6149409c826123160c12002c7631ef21d843f287650f3a1ec43b3875d094e139c01785650b0217ec0028525157e04e40a0801504e605f407b839526a900563b087e50156098c340818e800b08e4238802f010e1a0c02883f3002a02ac46884a9057a090408d814d0b9a198410180b9135e1d44901800480a308e4043814b042205bc991820301720014130837302f9013e22580410c9a11640179349009e08e418a900f0ec21d8c3f28f790a4614840a086db0bfa159420682730d0205f2027c44b005e447430085650b021b6c290881510361f943b3840d042244d40b7404d8082193401c80090afe461c253903d0d96447436d823902d61482020c07f2079009e00d80190012009c020804d22360572026d34902d20134326842f150a18fc023404d818240f2020d34f0035009e9a793d102d9006e00d92990525006e16b8f8f007200640048027024e006c5ef829d01ba006c4e0876108ee1d643ae88010eca1ec43b38203047a0ba4172808709ce11c446880e5009a01042638427084a013c2c781c100a215140518275034e07b2028c6110c123e02020c04d08e227043b3808711a2139c3ae88010082150c3088f80809b0b5c044404188e20fcc16b80870112217a00dc2a12256006a013c0271f1e00e400482d7035a3dac14e8041095e1f5402882a101ba3e3c026803880a300bc04887610fca01e482180aa80833dac14e81ad00a20a84217939d1eea15940fd804080a311dc0d6829905a60b5c9ce8f7502b616148b98425099e415a013c25900123e3c01c802f047202443b18f79004d01365a48034804f12bc01a83c1004b000c0a9401b97be0a7200cc0a100324a640dc40198032000c0de40198362002401281451fd21d8c7bc8245003609dc14c8bdf02e6006422b819d04aa177200dc01b000606f400c8457033a155c0d8402588b2006200dc009005e000c0de801908ae11640ce814509ce071200cc1b10006) (ReplayFast.packedGroup 6 0x3cc07d80f5144e019c164858f15723ca409386bb055e0f843464013804e000c009402b8146014c03a401580f201ec0184013802a004c03c83f30262013400580e50c7200cc0158d751ae6359c2e3803d01c603ec08182710b1e11a4690403380f2360c6b78d810b8e00f407180fb020609c42c784691a5100ae00a84e7001601e409880130aae00ac01940398dbe155c27383f308e22fdc38085c7125a478a019cd7f1ad6038c07d809701e500ae00a85570016010403c80110262004c36f802b0dda01e4005812100d635b406d80e300aa024c01d402b8aae039489f40158026048403c806b1ad200f402780db01c630cc07081031ae2015401d8d791af6348c276804d0d7604a427184a7043634d400a84f913ae18da009c00b085e01e4035804100262cd46bd812d1aea04c46bf8d830aae1b7c54486fb00ce1e6c1f6810701cd004e03c80e5026210bc01580131ae62c9403c8041002235dc380890d151600e415a8032807313c429c8d2100ba27ca019c07909321fbc42383810226131c13891c700ed004e098842f00f20fcc5ef804109ce013424c863900222fdc01c8d8100fa004c04588fd1a5214fc02e889a8027171c0d684e708da00cc1f99193215e1f8400980ab04b2113a03ec46d121a0ad48578847002607648554039885e105c01c835b1a7500ae098842f00f235c46bc8b2906b634d424c8047005610bc0198839107a1fb43f280ff070100ae03c806700d601049d1931d26da13e411c8565022e00ac073407780ce010403a932d01b1019e03180ad00c90026033803f001100e60008d811e0e3c6c8958e86801300e4004403f807e0022033c07f0011016602c800880c303ac006405f80d601da02dc1410f1d010e0218382800f001c1ba40518e5e0012027c079044d013603c84968097010424a403980b201f2013c079001b00040918039004e000445d8227026600f402080f501c603ec0fc806b01e613541908093014a003424b80ed01b61aec1e283bd144e1aba01ccc330001009e0008c33000200f402080f501c61f64056806b01b603cc164821d02164b1409980ed044e133c35d83bd144e047c37d8497004e04a48e580c880033e3c00040078102019a000c00b00020014026800300a210bc03c8041009e0ef400892e68003001404380790066000c09680070122031c060842f00020354276813d2192032c04d82331d8e1d743f0809501563ddc08d85651e860212003c131025a0014043807907e600bc00380d30142033409e809b013e0ef486a88d8800f00bc002808700660104035842f000e02fc06880af09e200e4029805b009604ec18180a9021202ec03183bd056a019442382710225012e02d80bf008201ac025810900c601da025c0d1011a021c025405b81a20234043813902ae012e181888500621d7476380ba80730104002806b00e201d40cd81a1003e005c03093b905aa04e40ab833702361e0407c402f80ba0eea003c003011a010400380b1027a00bc01880d7077a155c1fe87010df60044556402f8186000c03581570f3602a485280d7171e0ef2003c4e7011a010403580070272041409e81a3018a0fa41de80a90212155c15380630b8e18ec38080de800f00142178033000e437c253802f0606046c5a483bc805f055c3cd80f7074a2632003c7e71ef2001a008ca27260e01d2002cbdf00f2001407280b6800b000c03c8005007a038c99984970022189405a40059f1e012c05e80870172139c002806b011204c40678ec7025e02d2003c5dd07790016408800300f202e400380051e92033c1de805f0335001e1de80070262033c05a801700b6002400180b900f221bc408875d1072155c2ee86df0e024c7431d81390e82080404e83e10606012c0148124800f01e402080710206059c002808f016a022c0088089000e4ae40674007800602e427382b5103e001c1de4011800602e42388103011e022c03c806504e20104038816709ce040445d9333092e1164025858f0c72033c09e90630b8e00443c28618800b1d740178005009500be2f18009005e01e402e808f1e9204f40678095007203f2022c4590baa0112098c079219104be05480308047016c004400180460002014c0290001019e033800080f701ec0004045808a0002049c093000101de03b8000815302a4000412d8d160002095c371000100c60009299006104a60e58000824f4a6445b4125a53222aa091cfcd000104862168000823f0cbc000411d8912000208dd29908c104668178000822f07940004115a5321832087d29913f104264f88000820f08bc0004105a5322782081c36300010406982800081fb4a649d940fba222000207ac6c5000103ce93d800081df30bc00040eda3560002074cfeb0001039e567800081cb1ecc00040e3a40a0002070d2d10001037e669800081bb10ac00040db90e2000206cc8410001035e94c8ebc81ab4a64705406380c60002030c0610001034e94c8e0681a34a6475840cfa5323a7a066d2991d51032e94c8eb6818f4a6475740c5a5322dfa061d29917b9030694c8bd4817f4a645e640bda5322f0a05dd2991d6502e694c8e9c816f4a6474d40b5a5323a82058d2991c1902be94c8e08815b0a2400040a7a5320fc2052d29904dd028e146800081434a64752409fa5323aaa048d2991d4d022694c8e9880b3))) (q (q (ReplayFast.packedGroup 5 0x266200fc12d073e357468e813f1a990066038801f0031001e01a8041000e1c2402582e70c52152403a400f825a01ac5ef80410006006c002800f12ca1ab47d68011006a037408e845923fa258c4dd83ed076a256419c833b0e5a01ca007c12d0036000c5ef895d0e46003c4af8ef70c8e1c0477d400f825a006c0018bdf0e461c7c2ab895f12c204c408086470b7216b4011800f08b6256c780895101f6357c03680991ddd00b6016802101d1009e00280511ac208f4735401d825a006e098801d0046006c03c800300823c7c005804d1e4a00447938701131610bc78680fb0b5e255c0378946803b008c013801b00f201ac020801d007a22ec06d80e301f603cc24b84d501ea00e4098827103f227dc31c803100f2068c01985af01e24842018c3e107da016c257401d801601e401780310046006c03c81310202390c78c845b085e007401c40318046006c03c8003008204c4080845b002200e4018842f1e3602cc78940318006007471e8bf71c8900764c3813d0872252428c89890df60eac3cd401b8bc200c40a18039003600dc00a801c806f008c0138fe90eca15543ae8245010e000c1f990d500a5007600d8031007615940a18039003a129c202911900f201341e293c71311007603c8023004e3fa43b087e50ec63de401b800321be125c00e8f15042a3c7200ec04900d6010401e806901f603d402181ad0b5e16b4176801c8077008c0a18039004e3fa43b28555048a06d403c87c1092e18e48ec91810a3225744c981d712de1d242d989968073004c0114031807200c40114039807600e40818059008201e402e807504e20914026863900c100e600d803b00f2000c0278139027a018c2b68dfb0016068c6ff90a500723802031c01b048a01e43e0851f092e18e48ec404f803600ec1228037012a1d843f28023009e04442538245011a178403c84970c72020c36d8519042e25740ab80a4809f00dc00d803b048a02543b18f790eca15543ae808700060fcc2b6800b009e3a04029d31d008d013e86a85dd1d1100ee03c800d0045006e011801b00633e3c009401b8046009c03c80031fd209143b2875d0f6221343f6801b0076013400589870c72259c98382af13161c9c0238f29006214ec1c08f108077008c0138245003649642538079008209c4032807500c600ce03584df09c61aec06c401b804601e4001806b008210bc077801b04e2038c0328075002e008403187b901b1006e011842f004e3fa43b2884d0f62155412280030036011c0058f0b0c8203ec79082af0b1e48ec2e3871b0c2d006e0138bdf00623c440058113003500c603c800300d6010401e80db01c2) (ReplayFast.packedGroup 4 0x11642ea8224800b0024007823900d60104033802b000a1aac00a80e70682076a002c00f047206b40038011000a0432004c00f047200440d68007000a002401f81d5001a00842d9810c802b1aac19d80e68013003c11c8015000a06b400380110d1a4854004802100190056002800f047206b400380110b6e0432002c12d00ce003c11c811900d62f7c02081070092005419e80030036039c0538005163a19b43378dc7048a14240228c1e802b0104083800f047206b481f833718ce029a003c02d000e469c9754011801e00443cd812d0082004400a800307560e9407b805700be19b401990950089005602e801900510046096801b000608e45ef80411f7e1bec22c812b04ce17dc2f98fb305f23e3c08192130229003e00780150022005c1d48036802f00540078041020e043c001806b002e055c1f6819b01ee015c02a84b300ca27dc07d84d709c21aac02f4017825a00540208107005e3e3c00d800317be029c00f833f0c56064c06d801700e10056007879b0029001e0208006804300e401d4015806e00c4008c003008200d4008845908b6005200bc01700421a7201dc3a712aa0aa44c14039874e1cc438b8984806f04b42fc86fb08b2012a019c12d0cc619b437a4031806226144c1871912f900c601889ad0e66266a018c71b0e4e)) (q (ReplayFast.packedGroup 2 0x4f40124011803a0042004c0792192002200acbdf024900160028bdf1de900465ef812d000a3bf2007cbdf000a3c22006c00517be38a2005cbdf000a3592004c01d000a2f7c7834003825a001400d8bdf1dfa000c02384e7010e3b1c0058f08800f011c002c079001e0044002812d04722f7c00d8f8f004e) (q (ReplayFast.packedGroup 1 0xc7c7800a80073fa43ae801d00060012005c0130015001e07688bb01c200f40048011000e01e400e810301b6003c0058015001a059c2e384710eba) (ReplayFast.packedGroup 0 0x8c00480070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29952 : (runProg 6 (evenMask 217) (s29952,get4 s29952 0) p29952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h74 h80 h85 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u76 := (R u108 (R u80 (R u74 Z604 74) 80) 108)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u108 (R u104 (R u80 Z2479 80) 104) 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s29952 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1000,(R Z5366 u112 112),Z1000,Z1000⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6524,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2803,(R Z7319 u128 128),Z2803,Z2803⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4096 u76 76) u112 112),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u85 Z1176 85),(R Z5759 u100 100),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1996 101),(R Z6730 u128 128),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2950 57),Z7559,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4568 u100 100),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1374 27),Z6022,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2316 101),(R Z6883 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3219,Z7761,Z3219,Z3219⟩⟩,⟨⟨(R u80 Z757 80),(R Z4856 u8 8),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1521,Z6249,Z1521,Z1521⟩,⟨(R u116 Z2580 116),(R Z7035 u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3754,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,Z5431,Z1032,Z1032⟩,⟨Z1789,Z6561,Z1789,Z1789⟩,⟨Z2834,Z7356,Z2834,Z2834⟩⟩,⟨⟨(R Z297 u69 69),Z4248,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1208,(R Z5846 u112 112),Z1208,Z1208⟩,⟨(R u121 Z2106 121),Z6770,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2998,Z7650,Z2998,Z2998⟩⟩,⟨⟨Z621,Z4648,Z621,Z621⟩,⟨(R u91 Z1393 91),Z6068,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2350 u38 38),Z6926,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3271,Z7835,Z3271,Z3271⟩⟩,⟨⟨(R (R u80 (R Z828 u76 76) 80) u112 112),(R Z4893 u8 8),(R (R u80 (R Z828 u76 76) 80) u112 112),(R (R u80 (R Z828 u76 76) 80) u112 112)⟩,⟨Z1537,Z6366,Z1537,Z1537⟩,⟨(R u116 Z2630 116),Z7089,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1109,(R (R Z5544 u100 100) u112 112),Z1109,Z1109⟩,⟨(R u101 Z1890 101),Z6664,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2874,(R Z7391 u128 128),Z2874,Z2874⟩⟩,⟨⟨(R Z352 u69 69),Z4356,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1242,Z5958,Z1242,Z1242⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6823,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u57 Z3112 57),(R Z7687 u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z691,Z4724,Z691,Z691⟩,⟨(R u91 Z1429 91),Z6114,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2401,Z6973,Z2401,Z2401⟩,Z3288⟩,⟨⟨Z905,Z5073,Z905,Z905⟩,⟨(R u27 Z1558 27),Z6454,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z7123,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3860,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1130 85),(R Z5691 u112 112),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1938 101),Z6703,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2929 57),Z7519,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z406,(R Z4488 u112 112),Z406,Z406⟩,⟨(R Z1328 u10 10),Z5993,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R (R u108 (R (R Z2274 u76 76) u100 100) 108) u112 112),Z6846,(R (R u108 (R (R Z2274 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2274 u76 76) u100 100) 108) u112 112)⟩,⟨Z3173,Z7724,Z3173,Z3173⟩⟩,⟨⟨(R u74 Z714 74),(R Z4810 u8 8),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1502,Z6150,Z1502,Z1502⟩,⟨(R u121 Z2516 121),Z6998,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3375⟩,⟨⟨Z934,(R Z5165 u112 112),Z934,Z934⟩,⟨Z1606,Z6486,Z1606,Z1606⟩,⟨Z2753,Z7160,Z2753,Z2753⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3708,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1013 u52 52),(R Z5397 u112 112),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1735 u38 38),(R Z6530 u128 128),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2808,Z7337,Z2808,Z2808⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4132,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1186 85),(R (R Z5772 u100 100) u112 112),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z2000 101),Z6737,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2955 57),(R Z7566 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4581 u100 100),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1380 91),(R Z6026 u128 128),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2325,Z6890,Z2325,Z2325⟩,⟨Z3257,(R Z7768 u128 128),Z3257,Z3257⟩⟩,⟨⟨Z765,(R (R Z4866 u8 8) u100 100),Z765,Z765⟩,⟨Z1525,Z6269,Z1525,Z1525⟩,⟨Z2585,Z7057,Z2585,Z2585⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1036,Z5452,Z1036,Z1036⟩,⟨(R Z1814 u100 100),(R Z6566 u128 128),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2841,(R Z7361 u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z322 u8 8),(R Z4276 u100 100),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1219,(R Z5850 u112 112),Z1219,Z1219⟩,⟨Z2122,(R Z6778 u128 128),Z2122,Z2122⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7657,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z643,(R Z4664 u112 112),Z643,Z643⟩,⟨(R u27 Z1398 27),Z6084,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2355 u38 38),(R Z6931 u128 128),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3275,(R Z7842 u128 128),Z3275,Z3275⟩⟩,⟨⟨(R Z852 u21 21),(R Z4901 u8 8),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1541,Z6380,Z1541,Z1541⟩,⟨(R u116 Z2675 116),(R Z7094 u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3515⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3822,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1113,Z5587,Z1113,Z1113⟩,⟨(R u101 Z1895 101),(R Z6670 u128 128),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u116 Z2892 116),Z7501,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4384 u100 100),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1251,Z5968,Z1251,Z1251⟩,⟨Z2181,(R Z6828 u128 128),Z2181,Z2181⟩,⟨(R u121 Z3132 121),Z7694,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z700 80),(R (R Z4758 u8 8) u100 100),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1470,Z6125,Z1470,Z1470⟩,⟨Z2424,Z6980,Z2424,Z2424⟩,Z3321⟩,⟨⟨Z909,(R Z5095 u112 112),Z909,Z909⟩,⟨(R u27 Z1570 27),Z6470,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 Z2706 37),Z7128,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,(R Z5733 u112 112),Z1139,Z1139⟩,⟨Z1958,(R Z6710 u128 128),Z1958,Z1958⟩,⟨(R u121 Z2933 121),Z7525,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4520,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1344,Z6005,Z1344,Z1344⟩,⟨(R u37 Z2281 37),Z6853,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3192,(R Z7731 u128 128),Z3192,Z3192⟩⟩,⟨⟨Z735,(R (R Z4819 u8 8) u112 112),Z735,Z735⟩,⟨Z1507,Z6159,Z1507,Z1507⟩,⟨Z2548,Z7004,Z2548,Z2548⟩,Z3382⟩,⟨⟨(R u27 Z951 27),(R Z5177 u112 112),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u80 Z1635 80),(R Z6491 u128 128),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2774 u38 38),Z7165,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3742,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1021,(R Z5402 u112 112),Z1021,Z1021⟩,⟨(R Z1760 u100 100),Z6545,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2821,(R Z7342 u128 128),Z2821,Z2821⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4176,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1190 85),(R Z5785 u100 100),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R u104 (R Z2059 u100 100) 104) u112 112),Z6743,(R (R u104 (R Z2059 u100 100) 104) u112 112),(R (R u104 (R Z2059 u100 100) 104) u112 112)⟩,⟨(R u121 Z2975 121),Z7638,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R Z4596 u112 112),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R u91 Z1384 91),Z6045,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2333,Z6896,Z2333,Z2333⟩,⟨(R Z3262 u128 128),(R Z7786 u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u80 Z805 80),(R Z4882 u8 8),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1529,Z6287,Z1529,Z1529⟩,⟨(R Z2616 u52 52),Z7063,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3786,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5472 u100 100),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z6590,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨Z2855,Z7368,Z2855,Z2855⟩⟩,⟨⟨Z332,Z4308,Z332,Z332⟩,⟨(R Z1226 u8 8),Z5872,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2145 108),Z6800,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7675,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4680,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1402 27),Z6094,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2379 u112 112),Z6950,(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3279⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4972 u76 76) u112 112),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1546,Z6394,Z1546,Z1546⟩,⟨(R u116 Z2682 116),Z7112,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1122 85),Z5606,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1901 101),Z6683,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u104 Z2901 104),Z7507,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u80 Z390 80),(R Z4444 u112 112),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5982,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2201 108),Z6834,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3142 121),Z7700,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4784 u8 8),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u85 Z1481 85),Z6130,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2431 u112 112),Z6986,(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3339⟩,⟨⟨Z921,Z5100,Z921,Z921⟩,⟨(R u91 Z1585 91),Z6474,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2722 u21 21),Z7135,(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3595⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3890,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1148,(R Z5737 u112 112),Z1148,Z1148⟩,⟨(R u37 Z1972 37),Z6719,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2938 121),Z7534,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4536,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u74 Z1350 74),Z6009,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u37 Z2291 37),Z6871,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3203,Z7738,Z3203,Z3203⟩⟩,⟨⟨Z744,(R Z4832 u8 8),Z744,Z744⟩,⟨Z1511,(R Z6166 u128 128),Z1511,Z1511⟩,⟨(R Z2563 u52 52),Z7022,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3388⟩,⟨⟨(R u91 Z971 91),Z5192,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1654 u128 128),Z6498,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2779 u38 38),(R Z7172 u128 128),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3747,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1028 116),Z5414,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1773,Z6557,Z1773,Z1773⟩,⟨Z2829,Z7350,Z2829,Z2829⟩⟩,⟨⟨Z287,Z4212,Z287,Z287⟩,⟨Z1201,(R Z5841 u112 112),Z1201,Z1201⟩,⟨(R (R u104 (R Z2063 u100 100) 104) u112 112),Z6765,(R (R u104 (R Z2063 u100 100) 104) u112 112),(R (R u104 (R Z2063 u100 100) 104) u112 112)⟩,⟨(R u121 Z2979 121),Z7643,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4620,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1389 91),Z6059,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2341,Z6918,Z2341,Z2341⟩,⟨Z3267,Z7794,Z3267,Z3267⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R (R Z4887 u8 8) u112 112),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨Z1533,Z6358,Z1533,Z1533⟩,⟨(R u116 Z2623 116),Z7083,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,Z5497,Z1095,Z1095⟩,⟨(R u37 Z1883 37),(R Z6600 u128 128),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2859,Z7386,Z2859,Z2859⟩⟩,⟨⟨(R Z347 u69 69),Z4328,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1234,Z5946,Z1234,Z1234⟩,⟨(R u108 Z2154 108),(R Z6805 u128 128),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u108 Z3094 108),Z7680,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z671,Z4704,Z671,Z671⟩,⟨(R u91 Z1422 91),Z6105,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2386,Z6957,Z2386,Z2386⟩,Z3283⟩,⟨⟨Z896,(R (R Z5040 u76 76) u112 112),Z896,Z896⟩,⟨Z1550,Z6449,Z1550,Z1550⟩,⟨(R u116 Z2691 116),(R Z7117 u128 128),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3840,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1126 85),(R Z5656 u112 112),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R Z6687 u128 128),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u57 Z2919 57),Z7512,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u80 Z396 80),Z4464,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5989,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2252 108),Z6839,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3155,Z7718,Z3155,Z3155⟩⟩,⟨⟨(R u80 (R u74 Z710 74) 80),(R Z4802 u8 8),(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨(R u85 Z1493 85),Z6145,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),(R Z6991 u128 128),(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,Z3353⟩,⟨⟨Z930,(R (R Z5150 u100 100) u112 112),Z930,Z930⟩,⟨(R u91 Z1592 91),Z6482,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2740 101),Z7142,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3613⟩⟩,⟨⟨⟨Z179,(R (R Z4024 u8 8) u112 112),Z179,Z179⟩,⟨Z1157,Z5750,Z1157,Z1157⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6725,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2943 121),Z7554,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u74 Z509 74) u76 76),Z4552,(R (R u74 Z509 74) u76 76),(R (R u74 Z509 74) u76 76)⟩,⟨Z1355,Z6017,Z1355,Z1355⟩,⟨(R u101 Z2307 101),Z6876,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3207 u128 128),Z7756,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 Z752 80),(R Z4847 u8 8),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1516,Z6245,Z1516,Z1516⟩,⟨(R u116 Z2571 116),Z7028,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3436⟩,⟨⟨(R u91 Z980 91),Z5339,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6515,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2794,Z7311,Z2794,Z2794⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1001,Z5371,Z1001,Z1001⟩,⟨Z1712,Z6525,Z1712,Z1712⟩,⟨Z2804,Z7332,Z2804,Z2804⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4112 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u85 Z1177 85),(R Z5767 u100 100),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1997 101),Z6732,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2952 57),(R Z7560 u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4572 u100 100),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1377 27),Z6023,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2317 101),Z6885,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3221,(R Z7762 u128 128),Z3221,Z3221⟩⟩,⟨⟨(R u80 Z758 80),(R Z4857 u8 8),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1522,Z6254,Z1522,Z1522⟩,⟨(R u116 Z2581 116),(R Z7036 u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1033 116),Z5432,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1791,Z6562,Z1791,Z1791⟩,⟨Z2837,Z7357,Z2837,Z2837⟩⟩,⟨⟨(R Z298 u69 69),Z4252,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1212,(R Z5847 u112 112),Z1212,Z1212⟩,⟨(R u121 Z2109 121),Z6773,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7651 u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z639,(R Z4652 u112 112),Z639,Z639⟩,⟨Z1394,Z6078,Z1394,Z1394⟩,⟨(R Z2351 u38 38),Z6927,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3272,(R Z7836 u128 128),Z3272,Z3272⟩⟩,⟨⟨(R (R u80 (R Z829 u76 76) 80) u112 112),(R Z4897 u8 8),(R (R u80 (R Z829 u76 76) 80) u112 112),(R (R u80 (R Z829 u76 76) 80) u112 112)⟩,⟨Z1538,Z6377,Z1538,Z1538⟩,⟨Z2639,Z7090,Z2639,Z2639⟩,Z3508⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3817,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1110,(R Z5547 u100 100),Z1110,Z1110⟩,⟨(R u101 Z1891 101),Z6665,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u116 Z2886 116),Z7395,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u80 Z381 80),Z4360,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1244,Z5960,Z1244,Z1244⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6824,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 Z3117 57),Z7688,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4728,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R Z1446 u76 76),Z6121,(R Z1446 u76 76),(R Z1446 u76 76)⟩,⟨Z2403,Z6976,Z2403,Z2403⟩,Z3290⟩,⟨⟨Z906,Z5077,Z906,Z906⟩,⟨(R u27 Z1559 27),Z6456,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z7125,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1131 85),Z5696,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1939 101),Z6704,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2930 121),Z7520,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4508,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1329,Z5994,Z1329,Z1329⟩,⟨(R (R u108 (R (R Z2275 u76 76) u100 100) 108) u112 112),(R Z6847 u128 128),(R (R u108 (R (R Z2275 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2275 u76 76) u100 100) 108) u112 112)⟩,⟨Z3174,Z7725,Z3174,Z3174⟩⟩,⟨⟨(R u74 Z715 74),(R Z4811 u8 8),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1504,Z6152,Z1504,Z1504⟩,⟨Z2537,Z6999,Z2537,Z2537⟩,Z3376⟩,⟨⟨Z935,Z5171,Z935,Z935⟩,⟨Z1615,Z6487,Z1615,Z1615⟩,⟨Z2760,Z7161,Z2760,Z2760⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3713,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1014 u52 52),(R Z5399 u112 112),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1736,(R Z6531 u128 128),Z1736,Z1736⟩,⟨Z2810,Z7338,Z2810,Z2810⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4148,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1187 85),(R (R Z5773 u100 100) u112 112),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u104 Z2047 104),Z6738,(R u104 Z2047 104),(R u104 Z2047 104)⟩,⟨(R u57 Z2956 57),Z7633,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4584 u100 100),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),(R Z6028 u128 128),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2329,Z6891,Z2329,Z2329⟩,⟨(R Z3258 u128 128),Z7782,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z768,(R (R Z4867 u8 8) u100 100),Z768,Z768⟩,⟨Z1526,Z6282,Z1526,Z1526⟩,⟨Z2586,Z7058,Z2586,Z2586⟩,Z3460⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3775,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1070 85),(R Z5457 u112 112),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1815 u100 100),(R Z6568 u128 128),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2850,Z7364,Z2850,Z2850⟩⟩,⟨⟨(R Z323 u8 8),(R Z4288 u112 112),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1222 u8 8),(R Z5851 u112 112),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2134,Z6794,Z2134,Z2134⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7658,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z644,(R Z4668 u112 112),Z644,Z644⟩,⟨(R u27 Z1399 27),Z6089,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2376 u112 112),Z6947,(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3276,Z7846,Z3276,Z3276⟩⟩,⟨⟨(R u65 Z859 65),(R Z4902 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1542,Z6390,Z1542,Z1542⟩,⟨(R u116 Z2677 116),Z7107,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3528⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3823,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1114,(R Z5591 u112 112),Z1114,Z1114⟩,⟨(R u101 Z1896 101),Z6678,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u104 Z2895 104),Z7502,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u80 Z387 80),(R Z4396 u112 112),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1253,Z5973,Z1253,Z1253⟩,⟨(R Z2193 u44 44),Z6829,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3136 121),Z7695,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z701 80),(R Z4759 u8 8),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R Z1473 u21 21),Z6126,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2427,(R Z6981 u128 128),Z2427,Z2427⟩,Z3322⟩,⟨⟨Z910,Z5096,Z910,Z910⟩,⟨(R u27 Z1572 27),Z6471,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2708 37),Z7131,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3589⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,⟨Z1140,(R Z5734 u112 112),Z1140,Z1140⟩,⟨(R u37 Z1969 37),Z6713,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2934 121),Z7528,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4524,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u74 Z1345 74),Z6006,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u37 Z2284 37),Z6854,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3193,(R Z7732 u128 128),Z3193,Z3193⟩⟩,⟨⟨Z738,(R Z4820 u8 8),Z738,Z738⟩,⟨Z1508,Z6160,Z1508,Z1508⟩,⟨Z2558,Z7006,Z2558,Z2558⟩,Z3384⟩,⟨⟨(R u27 Z954 27),Z5189,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u80 Z1640 80),(R Z6492 u128 128),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2776 u38 38),(R Z7166 u128 128),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3743,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 Z1022 116),Z5405,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1761 u100 100),Z6547,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2824,Z7343,Z2824,Z2824⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4180,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1193,(R Z5788 u100 100),Z1193,Z1193⟩,⟨(R u104 (R Z2060 u100 100) 104),Z6745,(R u104 (R Z2060 u100 100) 104),(R u104 (R Z2060 u100 100) 104)⟩,⟨(R u121 Z2976 121),Z7640,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R (R Z587 u10 10) u16 16) u44 44),Z4612,(R (R (R Z587 u10 10) u16 16) u44 44),(R (R (R Z587 u10 10) u16 16) u44 44)⟩,⟨(R u91 Z1385 91),Z6046,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2335,Z6898,Z2335,Z2335⟩,⟨Z3263,Z7788,Z3263,Z3263⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4883 u8 8) u112 112),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1530,Z6353,Z1530,Z1530⟩,⟨(R Z2618 u52 52),Z7065,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3483⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5492 u112 112),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1879 37),Z6593,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2856,(R Z7369 u128 128),Z2856,Z2856⟩⟩,⟨⟨Z334,Z4312,Z334,Z334⟩,⟨(R Z1227 u8 8),Z5882,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6801,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨Z3052,Z7676,Z3052,Z3052⟩⟩,⟨⟨(R Z668 u69 69),Z4684,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1403 27),Z6095,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2380,Z6953,Z2380,Z2380⟩,Z3280⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4978 u76 76),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1547,Z6395,Z1547,Z1547⟩,⟨(R u116 Z2684 116),Z7113,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3833,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1123 85),(R Z5616 u100 100),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6684,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u116 (R u104 Z2904 104) 116),Z7509,(R u116 (R u104 Z2904 104) 116),(R u116 (R u104 Z2904 104) 116)⟩⟩,⟨⟨(R u104 Z392 104),Z4448,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5984,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2203 108),Z6836,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3143 121),Z7702,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z707,(R Z4796 u8 8),Z707,Z707⟩,⟨(R u85 Z1482 85),Z6132,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2432 u112 112),Z6987,(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3341⟩,⟨⟨Z922,Z5101,Z922,Z922⟩,⟨(R u91 Z1586 91),Z6475,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2729 101),(R Z7136 u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3596⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3891,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1154,Z5741,Z1154,Z1154⟩,⟨(R u37 Z1973 37),Z6720,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2939 121),Z7536,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u74 Z506 74) u76 76),Z4540,(R (R u74 Z506 74) u76 76),(R (R u74 Z506 74) u76 76)⟩,⟨Z1351,Z6010,Z1351,Z1351⟩,⟨(R u37 Z2294 37),Z6872,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3204,Z7739,Z3204,Z3204⟩⟩,⟨⟨(R Z747 u16 16),(R Z4836 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1513,(R Z6167 u128 128),Z1513,Z1513⟩,⟨(R Z2565 u52 52),Z7024,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3390⟩,⟨⟨(R u91 Z973 91),(R Z5276 u100 100),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6509,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2781,Z7308,Z2781,Z2781⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3749,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1029,Z5415,Z1029,Z1029⟩,⟨Z1786,Z6558,Z1786,Z1786⟩,⟨Z2830,Z7351,Z2830,Z2830⟩⟩,⟨⟨(R Z294 u69 69),(R Z4213 u100 100),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1202,(R Z5843 u112 112),Z1202,Z1202⟩,⟨(R u57 Z2067 57),Z6767,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2980 121),Z7646,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R (R Z591 u10 10) u16 16) u44 44),(R Z4624 u112 112),(R (R (R Z591 u10 10) u16 16) u44 44),(R (R (R Z591 u10 10) u16 16) u44 44)⟩,⟨(R u91 Z1390 91),Z6062,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2342,Z6920,Z2342,Z2342⟩,⟨Z3268,(R Z7795 u128 128),Z3268,Z3268⟩⟩,⟨⟨(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R Z4888 u8 8) u112 112),(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R u80 (R Z825 u76 76) 80) u112 112)⟩,⟨Z1534,Z6361,Z1534,Z1534⟩,⟨(R u116 Z2624 116),Z7084,(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1106,Z5504,Z1106,Z1106⟩,⟨(R u37 Z1885 37),Z6653,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2861,(R Z7387 u128 128),Z2861,Z2861⟩⟩,⟨⟨(R Z348 u69 69),(R Z4332 u100 100),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1235,Z5954,Z1235,Z1235⟩,⟨(R u108 Z2155 108),Z6818,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7681 u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z679,Z4712,Z679,Z679⟩,⟨(R u91 Z1424 91),Z6106,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2388,(R Z6958 u128 128),Z2388,Z2388⟩,Z3284⟩,⟨⟨Z898,Z5065,Z898,Z898⟩,⟨Z1551,Z6450,Z1551,Z1551⟩,⟨(R u116 (R Z2694 u100 100) 116),Z7118,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3841,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1127 85),Z5661,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 (R u101 Z1935 101) 104),(R Z6688 u128 128),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u57 Z2924 57),Z7513,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z4468,(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5990,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u112 112),Z6842,(R (R u108 (R Z2270 u100 100) 108) u112 112),(R (R u108 (R Z2270 u100 100) 108) u112 112)⟩,⟨Z3158,Z7720,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4803 u8 8) u100 100),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1496,Z6146,Z1496,Z1496⟩,⟨(R u57 Z2490 57),Z6992,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3359⟩,⟨⟨Z931,(R Z5153 u100 100),Z931,Z931⟩,⟨(R u91 Z1596 91),Z6483,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7143,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3614⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4040 u8 8),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1158,Z5751,Z1158,Z1158⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6726,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z2944 121),Z7555,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4556 u100 100),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u27 Z1362 27),Z6018,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u101 Z2310 101),(R Z6877 u128 128),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3208 u128 128),Z7757,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 Z753 80),(R (R Z4849 u8 8) u100 100),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1518,Z6246,Z1518,Z1518⟩,⟨Z2574,Z7029,Z2574,Z2574⟩,Z3437⟩,⟨⟨Z989,Z5341,Z989,Z989⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6521,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2797,Z7315,Z2797,Z2797⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1006,(R Z5376 u100 100),Z1006,Z1006⟩,⟨Z1726,Z6526,Z1726,Z1726⟩,⟨Z2806,Z7333,Z2806,Z2806⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4116 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u85 Z1178 85),(R (R Z5770 u100 100) u112 112),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1998 101),Z6734,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2953 57),Z7564,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4576 u100 100),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1378 91),Z6024,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2320 101),Z6887,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3233,Z7766,Z3233,Z3233⟩⟩,⟨⟨(R u80 Z759 80),(R Z4858 u8 8),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1523,Z6256,Z1523,Z1523⟩,⟨(R u116 Z2582 116),Z7054,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1034 116),Z5441,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1812 u100 100),Z6563,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2839,Z7359,Z2839,Z2839⟩⟩,⟨⟨Z300,Z4256,Z300,Z300⟩,⟨Z1214,(R Z5848 u112 112),Z1214,Z1214⟩,⟨Z2112,Z6776,Z2112,Z2112⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7654,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z640,(R Z4656 u112 112),Z640,Z640⟩,⟨(R u27 Z1395 27),Z6080,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2353 u38 38),Z6929,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3273,Z7840,Z3273,Z3273⟩⟩,⟨⟨Z830,(R Z4899 u8 8),Z830,Z830⟩,⟨Z1539,Z6378,Z1539,Z1539⟩,⟨Z2646,Z7092,Z2646,Z2646⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1111,(R Z5550 u100 100),Z1111,Z1111⟩,⟨(R u101 Z1892 101),Z6666,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u104 Z2888 104),(R Z7396 u128 128),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u104 Z383 104),Z4364,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1245,Z5965,Z1245,Z1245⟩,⟨(R u74 Z2161 74),Z6826,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z3118 57),Z7691,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z4732,(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨Z1447,Z6122,Z1447,Z1447⟩,⟨Z2406,Z6977,Z2406,Z2406⟩,Z3317⟩,⟨⟨Z907,Z5088,Z907,Z907⟩,⟨(R u27 Z1565 27),Z6458,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2700,Z7126,Z2700,Z2700⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1134,(R Z5713 u100 100),Z1134,Z1134⟩,⟨(R u101 Z1940 101),(R Z6706 u128 128),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2931 121),(R Z7521 u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4512,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1330 u10 10),Z5995,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2276,Z6850,Z2276,Z2276⟩,⟨Z3175,(R Z7726 u128 128),Z3175,Z3175⟩⟩,⟨⟨(R u74 Z716 74),(R Z4812 u8 8),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1505,Z6157,Z1505,Z1505⟩,⟨Z2541,(R Z7000 u128 128),Z2541,Z2541⟩,Z3378⟩,⟨⟨(R u27 Z941 27),(R Z5175 u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1621,(R Z6489 u128 128),Z1621,Z1621⟩,⟨Z2766,(R Z7162 u128 128),Z2766,Z2766⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3718,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1016,(R Z5400 u112 112),Z1016,Z1016⟩,⟨(R Z1737 u38 38),(R Z6532 u128 128),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2813,Z7340,Z2813,Z2813⟩⟩,⟨⟨Z247,(R Z4152 u100 100),Z247,Z247⟩,⟨(R u85 Z1188 85),(R Z5778 u100 100),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u104 Z2053 104),Z6739,(R u104 Z2053 104),(R u104 Z2053 104)⟩,⟨(R u121 Z2973 121),Z7634,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4585 u100 100),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1382 91),Z6030,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2330,Z6892,Z2330,Z2330⟩,⟨(R Z3259 u128 128),Z7784,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z770,(R (R Z4869 u8 8) u112 112),Z770,Z770⟩,⟨Z1527,Z6284,Z1527,Z1527⟩,⟨Z2592,Z7059,Z2592,Z2592⟩,Z3462⟩⟩,⟨⟨⟨Z35,Z3776,Z35,Z35⟩,⟨(R u85 Z1072 85),Z5462,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1817,Z6577,Z1817,Z1817⟩,⟨Z2853,Z7365,Z2853,Z2853⟩⟩,⟨⟨(R Z324 u8 8),Z4292,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1224 u8 8),(R Z5852 u112 112),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2140 u10 10) u44 44),Z6796,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7659 u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z660,(R Z4669 u112 112),Z660,Z660⟩,⟨(R u27 Z1400 27),Z6090,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2377 u112 112),Z6948,(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3277,(R Z7847 u128 128),Z3277,Z3277⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4903 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1543,Z6392,Z1543,Z1543⟩,⟨(R u116 Z2678 116),Z7108,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1115,Z5596,Z1115,Z1115⟩,⟨(R u101 Z1898 101),Z6681,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u116 (R u104 Z2897 104) 116),Z7503,(R u116 (R u104 Z2897 104) 116),(R u116 (R u104 Z2897 104) 116)⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z4428,(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨Z1254,Z5974,Z1254,Z1254⟩,⟨(R u108 Z2197 108),Z6830,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3137 121),(R Z7696 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4761 u8 8) u112 112),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u85 Z1475 85),Z6128,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2429 u112 112),Z6982,(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3327⟩,⟨⟨Z911,Z5097,Z911,Z911⟩,⟨(R u91 Z1580 91),Z6472,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2712 37),Z7132,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3591⟩⟩,⟨⟨⟨Z157,Z3886,Z157,Z157⟩,⟨Z1141,(R Z5735 u112 112),Z1141,Z1141⟩,⟨(R u37 Z1970 37),Z6715,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2935 121),Z7529,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4528 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u74 Z1347 74),Z6007,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u37 Z2285 37),(R Z6855 u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3194,Z7735,Z3194,Z3194⟩⟩,⟨⟨Z739,(R Z4827 u8 8),Z739,Z739⟩,⟨Z1509,Z6162,Z1509,Z1509⟩,⟨Z2560,Z7007,Z2560,Z2560⟩,Z3385⟩,⟨⟨Z959,Z5190,Z959,Z959⟩,⟨(R u80 Z1644 80),Z6494,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2777 u38 38),Z7170,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3745,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1025 116),Z5407,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1763,Z6550,Z1763,Z1763⟩,⟨Z2827,Z7344,Z2827,Z2827⟩⟩,⟨⟨(R Z272 u38 38),Z4184,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1194,(R Z5796 u112 112),Z1194,Z1194⟩,⟨(R (R u104 Z2061 104) u112 112),Z6746,(R (R u104 Z2061 104) u112 112),(R (R u104 Z2061 104) u112 112)⟩,⟨(R u121 Z2977 121),Z7641,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u44 44),Z4616,(R (R (R Z588 u10 10) u16 16) u44 44),(R (R (R Z588 u10 10) u16 16) u44 44)⟩,⟨(R u91 Z1387 91),Z6054,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2336,Z6899,Z2336,Z2336⟩,⟨Z3265,Z7789,Z3265,Z3265⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4884 u8 8) u112 112),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1531,Z6354,Z1531,Z1531⟩,⟨(R Z2619 u52 52),Z7066,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3792,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5493 u112 112),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1880 37),Z6595,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2857,Z7383,Z2857,Z2857⟩⟩,⟨⟨Z336,Z4320,Z336,Z336⟩,⟨Z1229,Z5898,Z1229,Z1229⟩,⟨(R u74 Z2150 74),Z6803,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7677 u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z669 u69 69),Z4688,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1404 27),Z6096,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2381 u112 112),Z6954,(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3281⟩,⟨⟨Z883,(R Z5008 u76 76),Z883,Z883⟩,⟨Z1548,(R Z6398 u128 128),Z1548,Z1548⟩,⟨(R u116 Z2686 116),Z7115,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3835,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1124 85),(R Z5636 u112 112),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u104 (R u101 Z1932 101) 104),(R Z6685 u128 128),(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u57 Z2914 57),Z7510,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z4456,(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5985,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2205 108),Z6837,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3144 121),Z7703,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 (R u74 Z708 74) 80),(R Z4797 u8 8),(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨Z1483,Z6134,Z1483,Z1483⟩,⟨(R Z2433 u112 112),Z6989,(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3351⟩,⟨⟨Z925,Z5144,Z925,Z925⟩,⟨(R u91 Z1590 91),Z6476,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7139,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3602⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z3980 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1155,Z5747,Z1155,Z1155⟩,⟨(R u37 Z1974 37),Z6721,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2940 121),Z7537,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R u74 Z507 74) u76 76),Z4544,(R (R u74 Z507 74) u76 76),(R (R u74 Z507 74) u76 76)⟩,⟨(R u74 Z1352 74),Z6011,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u37 Z2296 37),(R Z6873 u128 128),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3205 u128 128),(R Z7740 u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4838 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1514,(R Z6168 u128 128),Z1514,Z1514⟩,⟨(R u116 Z2568 116),Z7025,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3432⟩,⟨⟨(R u91 Z977 91),Z5329,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6511,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2784,Z7309,Z2784,Z2784⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3750,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1030 116),Z5416,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1787,Z6559,Z1787,Z1787⟩,⟨Z2831,(R Z7352 u128 128),Z2831,Z2831⟩⟩,⟨⟨(R Z295 u69 69),(R Z4228 u112 112),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1205,(R Z5844 u112 112),Z1205,Z1205⟩,⟨(R u121 Z2093 121),Z6768,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2981 121),Z7647,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z618,Z4640,Z618,Z618⟩,⟨(R u91 Z1391 91),Z6064,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2345,Z6922,Z2345,Z2345⟩,⟨Z3269,(R Z7796 u128 128),Z3269,Z3269⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R Z4889 u8 8),(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨Z1535,Z6363,Z1535,Z1535⟩,⟨(R u116 Z2626 116),Z7085,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3495⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3813,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1107,(R Z5532 u100 100),Z1107,Z1107⟩,⟨(R (R u37 Z1888 37) u38 38),Z6654,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2863,Z7389,Z2863,Z2863⟩⟩,⟨⟨(R Z349 u69 69),(R Z4344 u112 112),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1236,Z5956,Z1236,Z1236⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6819,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨Z3105,Z7685,Z3105,Z3105⟩⟩,⟨⟨Z680,Z4716,Z680,Z680⟩,⟨(R u91 Z1425 91),Z6108,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2389,Z6971,Z2389,Z2389⟩,Z3285⟩,⟨⟨Z901,(R Z5066 u112 112),Z901,Z901⟩,⟨Z1553,Z6451,Z1553,Z1553⟩,⟨(R u116 (R Z2696 u100 100) 116),Z7119,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1128 85),(R Z5668 u100 100),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1936 101),Z6701,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2925 57),Z7516,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u104 Z398 104),Z4472,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5991,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R u108 (R (R Z2271 u76 76) u100 100) 108) u112 112),Z6843,(R (R u108 (R (R Z2271 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2271 u76 76) u100 100) 108) u112 112)⟩,⟨Z3166,Z7721,Z3166,Z3166⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4806 u8 8) u112 112),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1500,Z6148,Z1500,Z1500⟩,⟨(R u57 Z2499 57),Z6995,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3372⟩,⟨⟨Z932,(R Z5155 u100 100),Z932,Z932⟩,⟨(R u91 Z1597 91),Z6484,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7144 u128 128),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4064 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1167,Z5752,Z1167,Z1167⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6728,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z2945 121),(R Z7556 u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R u74 Z511 74) u76 76),(R (R Z4561 u100 100) u112 112),(R (R u74 Z511 74) u76 76),(R (R u74 Z511 74) u76 76)⟩,⟨(R u27 Z1365 27),Z6020,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2311 101),Z6881,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3210 u128 128),(R Z7758 u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u80 Z754 80),(R (R Z4852 u8 8) u112 112),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1519,Z6247,Z1519,Z1519⟩,⟨(R u116 Z2578 116),(R Z7030 u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3441⟩,⟨⟨Z990,Z5352,Z990,Z990⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6522,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2800,Z7317,Z2800,Z2800⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1011 u52 52),(R Z5381 u100 100),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1734 u38 38),(R Z6529 u128 128),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2807,Z7334,Z2807,Z2807⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4120 u76 76),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1183,(R (R Z5771 u100 100) u112 112),Z1183,Z1183⟩,⟨(R u101 Z1999 101),Z6736,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2954 57),(R Z7565 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4580 u100 100),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),(R Z6025 u128 128),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2322 101),Z6889,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3251,(R Z7767 u128 128),Z3251,Z3251⟩⟩,⟨⟨(R u80 Z760 80),(R (R (R Z4861 u8 8) u100 100) u112 112),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1524,Z6257,Z1524,Z1524⟩,⟨(R u116 Z2583 116),Z7056,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1035 116),Z5443,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1813 u100 100),Z6564,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2840,Z7360,Z2840,Z2840⟩⟩,⟨⟨(R Z321 u8 8),Z4272,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1216,(R Z5849 u112 112),Z1216,Z1216⟩,⟨Z2117,Z6777,Z2117,Z2117⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7655,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z642,(R Z4660 u112 112),Z642,Z642⟩,⟨(R u27 Z1397 27),Z6082,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2354 u38 38),Z6930,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3274,(R Z7841 u128 128),Z3274,Z3274⟩⟩,⟨⟨(R u1 Z833 1),(R Z4900 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1540,Z6379,Z1540,Z1540⟩,⟨(R u116 Z2674 116),Z7093,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3820,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1112,(R Z5568 u112 112),Z1112,Z1112⟩,⟨(R u101 Z1894 101),Z6668,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u116 (R u104 Z2891 104) 116),(R Z7397 u128 128),(R u116 (R u104 Z2891 104) 116),(R u116 (R u104 Z2891 104) 116)⟩⟩,⟨⟨(R u80 Z384 80),Z4368,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1247,Z5966,Z1247,Z1247⟩,⟨Z2170,Z6827,Z2170,Z2170⟩,⟨(R u57 Z3123 57),Z7692,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u80 Z699 80),(R (R Z4750 u8 8) u76 76),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R Z1469 u21 21),Z6124,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2408,Z6979,Z2408,Z2408⟩,Z3319⟩,⟨⟨Z908,Z5090,Z908,Z908⟩,⟨(R u27 Z1566 27),Z6469,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 Z2703 37),(R Z7127 u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1138,(R Z5716 u100 100),Z1138,Z1138⟩,⟨(R u101 Z1941 101),(R Z6709 u128 128),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2932 121),Z7522,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4516 u100 100),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1331 u10 10),Z5996,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u37 Z2278 37),Z6851,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3178,Z7730,Z3178,Z3178⟩⟩,⟨⟨Z724,(R (R Z4816 u8 8) u100 100),Z724,Z724⟩,⟨Z1506,Z6158,Z1506,Z1506⟩,⟨Z2547,Z7003,Z2547,Z2547⟩,Z3380⟩,⟨⟨(R u27 Z945 27),(R Z5176 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1629 u16 16),(R Z6490 u128 128),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2771,Z7164,Z2771,Z2771⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 Z1019 116),(R Z5401 u112 112),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1759 u100 100),Z6534,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2819,Z7341,Z2819,Z2819⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4164 u112 112),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1189 85),(R Z5784 u100 100),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R u104 (R Z2058 u100 100) 104) u112 112),Z6742,(R (R u104 (R Z2058 u100 100) 104) u112 112),(R (R u104 (R Z2058 u100 100) 104) u112 112)⟩,⟨(R u121 Z2974 121),Z7637,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4588 u100 100),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u91 Z1383 91),Z6032,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2332,Z6895,Z2332,Z2332⟩,⟨(R Z3260 u128 128),Z7785,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z776,(R Z4874 u8 8),Z776,Z776⟩,⟨Z1528,Z6285,Z1528,Z1528⟩,⟨Z2594,Z7062,Z2594,Z2594⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3780,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5471 u100 100),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1822,Z6580,Z1822,Z1822⟩,⟨Z2854,Z7367,Z2854,Z2854⟩⟩,⟨⟨Z326,Z4300,Z326,Z326⟩,⟨(R Z1225 u8 8),Z5870,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2144 108),Z6797,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7673,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4672 u112 112),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1401 27),Z6093,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2378 u112 112),Z6949,(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3278,(R Z7848 u128 128),Z3278,Z3278⟩⟩,⟨⟨(R u65 Z866 65),(R Z4968 u76 76),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1544,Z6393,Z1544,Z1544⟩,⟨(R u116 Z2680 116),Z7109,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3546⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,⟨(R Z1117 u21 21),(R Z5601 u112 112),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u101 Z1899 101),Z6682,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u116 Z2898 116),Z7506,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u104 Z389 104),(R Z4432 u100 100),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5981,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2198 108),Z6833,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3138 121),Z7699,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4766 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1476,Z6129,Z1476,Z1476⟩,⟨(R Z2430 u112 112),Z6983,(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3337⟩,⟨⟨Z920,Z5099,Z920,Z920⟩,⟨(R u91 Z1584 91),Z6473,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2714 37),Z7134,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3593⟩⟩,⟨⟨⟨Z161,Z3887,Z161,Z161⟩,⟨Z1147,(R Z5736 u112 112),Z1147,Z1147⟩,⟨(R u37 Z1971 37),Z6717,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2937 121),Z7533,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z495 74),Z4532,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1348,Z6008,Z1348,Z1348⟩,⟨(R u37 Z2290 37),Z6869,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3202,Z7736,Z3202,Z3202⟩⟩,⟨⟨Z742,(R (R Z4831 u8 8) u112 112),Z742,Z742⟩,⟨Z1510,(R Z6165 u128 128),Z1510,Z1510⟩,⟨(R Z2562 u52 52),(R Z7008 u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3386⟩,⟨⟨(R u91 Z967 91),Z5191,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u80 Z1646 80),Z6497,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2778 u38 38),(R Z7171 u128 128),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1026,Z5413,Z1026,Z1026⟩,⟨Z1765,Z6552,Z1765,Z1765⟩,⟨Z2828,Z7348,Z2828,Z2828⟩⟩,⟨⟨Z285,Z4188,Z285,Z285⟩,⟨Z1199,Z5805,Z1199,Z1199⟩,⟨(R (R u104 (R Z2062 u100 100) 104) u112 112),(R Z6747 u128 128),(R (R u104 (R Z2062 u100 100) 104) u112 112),(R (R u104 (R Z2062 u100 100) 104) u112 112)⟩,⟨(R u121 Z2978 121),(R Z7642 u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4617,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1388 91),Z6057,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2339,(R Z6900 u128 128),Z2339,Z2339⟩,⟨Z3266,(R Z7790 u128 128),Z3266,Z3266⟩⟩,⟨⟨(R u80 Z817 80),(R (R Z4886 u8 8) u112 112),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1532,Z6357,Z1532,Z1532⟩,⟨(R u116 Z2621 116),(R Z7067 u128 128),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3803,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5495,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1882 37),(R Z6598 u128 128),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2858,Z7385,Z2858,Z2858⟩⟩,⟨⟨Z343,Z4324,Z343,Z343⟩,⟨Z1232,Z5910,Z1232,Z1232⟩,⟨(R u74 Z2152 74),Z6804,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7679,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R Z670 u69 69),Z4692,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1421 91),(R Z6098 u128 128),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2382,Z6956,Z2382,Z2382⟩,Z3282⟩,⟨⟨Z894,(R (R Z5020 u76 76) u100 100),Z894,Z894⟩,⟨Z1549,(R Z6400 u128 128),Z1549,Z1549⟩,⟨(R u116 Z2688 116),Z7116,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3839,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1125 85),Z5641,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u104 (R u101 Z1933 101) 104),(R Z6686 u128 128),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u57 Z2915 57),(R Z7511 u128 128),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u104 Z395 104),Z4460,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5986,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2222,(R Z6838 u128 128),Z2222,Z2222⟩,⟨(R u121 Z3150 121),(R Z7704 u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 (R u74 Z709 74) 80),(R Z4798 u8 8),(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨(R u85 Z1487 85),Z6135,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2438,Z6990,Z2438,Z2438⟩,Z3352⟩,⟨⟨Z927,(R Z5148 u100 100),Z927,Z927⟩,⟨(R u91 Z1591 91),Z6481,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2738 101),Z7140,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3603⟩⟩,⟨⟨⟨Z173,(R Z3992 u8 8),Z173,Z173⟩,⟨Z1156,Z5749,Z1156,Z1156⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6722,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u121 Z2941 121),Z7552,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R u74 Z508 74) u76 76),Z4548,(R (R u74 Z508 74) u76 76),(R (R u74 Z508 74) u76 76)⟩,⟨(R u74 Z1353 74),Z6012,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u101 Z2304 101),Z6875,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3206 u128 128),Z7754,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 Z751 80),(R Z4843 u8 8),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1515,Z6237,Z1515,Z1515⟩,⟨(R u116 Z2570 116),(R Z7026 u128 128),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3433⟩,⟨⟨(R u91 Z979 91),(R Z5333 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6513,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2790,Z7310,Z2790,Z2790⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1031 116),Z5417,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1788,Z6560,Z1788,Z1788⟩,⟨Z2832,Z7353,Z2832,Z2832⟩⟩,⟨⟨(R Z296 u69 69),Z4244,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1206,(R Z5845 u112 112),Z1206,Z1206⟩,⟨(R u121 Z2096 121),Z6769,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2982 121),Z7649,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z619,Z4644,Z619,Z619⟩,⟨(R u91 Z1392 91),Z6066,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2348,Z6923,Z2348,Z2348⟩,⟨Z3270,Z7834,Z3270,Z3270⟩⟩,⟨⟨(R (R u80 Z827 80) u112 112),(R Z4891 u8 8),(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,⟨Z1536,Z6365,Z1536,Z1536⟩,⟨(R u116 Z2627 116),Z7086,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3814,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,Z5540,Z1108,Z1108⟩,⟨(R u101 Z1889 101),Z6662,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2868,Z7390,Z2868,Z2868⟩⟩,⟨⟨(R Z350 u69 69),Z4348,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1241,Z5957,Z1241,Z1241⟩,⟨(R u108 Z2157 108),Z6820,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z3111 57),(R Z7686 u128 128),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z681,Z4720,Z681,Z681⟩,⟨(R u91 Z1427 91),Z6113,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2392,Z6972,Z2392,Z2392⟩,Z3287⟩,⟨⟨Z904,Z5072,Z904,Z904⟩,⟨(R u27 Z1554 27),Z6452,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z7122,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1129 85),(R Z5671 u100 100),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1937 101),Z6702,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2927 57),Z7517,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u104 (R u80 Z399 80) 104),(R Z4476 u100 100),(R u104 (R u80 Z399 80) 104),(R u104 (R u80 Z399 80) 104)⟩,⟨Z1307,Z5992,Z1307,Z1307⟩,⟨(R (R u108 (R Z2272 u76 76) 108) u112 112),Z6845,(R (R u108 (R Z2272 u76 76) 108) u112 112),(R (R u108 (R Z2272 u76 76) 108) u112 112)⟩,⟨Z3172,(R Z7722 u128 128),Z3172,Z3172⟩⟩,⟨⟨(R u80 Z713 80),(R Z4809 u8 8),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1501,Z6149,Z1501,Z1501⟩,⟨(R u57 Z2503 57),Z6996,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3373⟩,⟨⟨Z933,(R Z5156 u100 100),Z933,Z933⟩,⟨(R u91 Z1598 91),Z6485,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7158,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3620⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4080 u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u85 Z1175 85),(R (R Z5754 u100 100) u112 112),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1995 101),Z6729,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2948 57),Z7558,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4564 u100 100) u112 112),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1368 27),Z6021,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2313 101),(R Z6882 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3211,Z7760,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z755 80),(R Z4855 u8 8),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1520,Z6248,Z1520,Z1520⟩,⟨(R u116 Z2579 116),Z7034,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3443⟩,⟨⟨Z995,Z5357,Z995,Z995⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6523,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2802,Z7318,Z2802,Z2802⟩,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29952 ok29952)
