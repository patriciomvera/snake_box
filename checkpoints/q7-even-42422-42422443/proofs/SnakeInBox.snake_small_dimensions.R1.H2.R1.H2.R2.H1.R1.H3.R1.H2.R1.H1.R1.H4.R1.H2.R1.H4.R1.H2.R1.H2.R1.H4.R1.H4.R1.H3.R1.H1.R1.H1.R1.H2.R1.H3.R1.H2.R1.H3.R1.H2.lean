import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s25230 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342675) (lf 57349) (lf 57349)) (node (lf 1017911383462019235) (lf 1135039057962696732) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 70922862469153) (lf 16577839214) (lf 70922862469153) (lf 70922862469153)) (node (lf 16846266603) (lf 8117360113933724549152) (lf 16846266603) (lf 16846266603))) (node (node (lf 756688309476966532) (lf 12886040640) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59927477723173) (lf 783720897994670124) (lf 59927477723173) (lf 59927477723173)) (node (lf 6375989263) (lf 6493992579054663139336) (lf 6375989263) (lf 6375989263)) (node (lf 2056403) (lf 129755526299716) (lf 2056403) (lf 2056403))) (node (node (lf 10671562903) (lf 105563719991326) (lf 10671562903) (lf 10671562903)) (node (lf 417811) (lf 1080989267780206656) (lf 417811) (lf 417811)) (node (lf 6107586587) (lf 8117306059743079727116) (lf 6107586587) (lf 6107586587)) (lf 141304224653501)) (node (node (lf 14832345229) (lf 139652339056726) (lf 14832345229) (lf 14832345229)) (node (lf 35738222026781) (lf 1112479277309526028) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025212065) (lf 8781442890692871716878) (lf 123710025212065) (lf 123710025212065)) (lf 3383707))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 1080958479843557416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197695649) (lf 1071964475467087940) (lf 141300197695649) (lf 141300197695649)) (node (lf 132507057823917) (lf 8781641058972081029152) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 918828891447050372) (lf 1144000076588236828) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062952877965025420) (lf 1026915279751938092) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1531274456545771588) (lf 8117360100739585015816) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 16712114389) (lf 8191237171017337569328) (lf 16712114389) (lf 16712114389))) (node (node (lf 1253513) (lf 139649252048936) (lf 1253513) (lf 1253513)) (node (lf 516153) (lf 139654083887176) (lf 516153) (lf 516153)) (node (lf 68725987057749) (lf 7231970430594467725324) (lf 68725987057749) (lf 68725987057749)) (lf 141304358985967)) (node (node (lf 105014166282395) (lf 139654889193596) (lf 105014166282395) (lf 105014166282395)) (node (lf 95509714830349899516968988) (lf 12013649934) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15504023779) (lf 90170288537626) (lf 15504023779) (lf 15504023779)) (lf 3293455))) (node (node (node (lf 11074117765) (lf 3359091) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 8265006128515753967656) (lf 15503581351) (lf 15503581351)) (node (lf 125358017388676) (lf 8190984947447971807240) (lf 125358017388676) (lf 125358017388676)) (node (lf 13503584176538449985582) (lf 8707655926492527198244) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10109185075051814371347) (lf 1008922874092453972) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 855780697969049742) (lf 9372080991117006307372) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832804037) (lf 9445723832432693313544) (lf 14832804037) (lf 14832804037)) (node (lf 2039929) (lf 8781641078763290329156) (lf 2039929) (lf 2039929))) (node (node (lf 6862900449933387776138) (lf 125356003328046) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653869361316282518) (lf 9372081019704308629600) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298154428528259072156) (lf 9445804899425009385484) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023611969)) (node (node (lf 8191210140627843072142) (lf 7822194192156302082076) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7084401006900703232156) (lf 1071955127940530202) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 125909316706469) (lf 8191147086930162090010) (lf 125909316706469) (lf 125909316706469)) (lf 3309861))) (node (node (node (lf 1171591) (lf 3359103) (lf 1171591) (lf 1171591)) (node (lf 101716168319113) (lf 9371954888128416448552) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679499) (lf 84671522357256) (lf 1679499) (lf 1679499)) (node (lf 17248952557) (lf 9445804912619148918820) (lf 17248952557) (lf 17248952557))) (node (node (lf 12147990661) (lf 94568200896536) (lf 12147990661) (lf 12147990661)) (node (lf 106114751783081) (lf 1080980471284400186) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101255833) (lf 8191048000041778364428) (lf 15101255833) (lf 15101255833)) (lf 16846119099)) (node (node (lf 10805813403) (lf 125357211287616) (lf 10805813403) (lf 10805813403)) (node (lf 16711622809) (lf 1112466082901360648) (lf 16711622809) (lf 16711622809)) (node (lf 122610245099679) (lf 7231862345302922264590) (lf 122610245099679) (lf 122610245099679)) (lf 141304224751841)) (node (node (lf 106113677910173) (lf 9298023790048298139676) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575583) (lf 1062947929356861476) (lf 12953575583) (lf 12953575583)) (node (lf 6913040457) (lf 9445804907121590779930) (lf 6913040457) (lf 6913040457)) (lf 3522875)))) (node (node (node (node (lf 286727) (lf 3490133) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 7822194193255813709854) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744829) (lf 1112518862144634928) (lf 141300197744829) (lf 141300197744829)) (node (lf 68726792429613) (lf 7231970441589584003104) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 122891) (lf 15301959780) (lf 122891) (lf 122891)) (node (lf 97318390243469) (lf 7084360466799689891884) (lf 97318390243469) (lf 97318390243469)) (node (lf 1835212) (lf 8191093033839028895752) (lf 1835212) (lf 1835212)) (node (lf 1728691) (lf 129757136912476) (lf 1728691) (lf 1728691))) (node (node (lf 14429708439) (lf 16107421726) (lf 14429708439) (lf 14429708439)) (node (lf 1466515) (lf 1144046259633373248) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 103363488743436) (lf 16846135515) (lf 16846135515)) (lf 139104127525053)) (node (node (lf 1302559) (lf 139653010145376) (lf 1302559) (lf 1302559)) (node (lf 68723570860085) (lf 1112492471449255948) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248821471) (lf 8117450176030667472910) (lf 17248821471) (lf 17248821471)) (lf 3293449))) (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 6641611585233067819048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545760) (lf 1153029265337278532) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9298240007368016167084) (lf 96768029491236) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9961448981879698046982) (lf 1134993976845107230) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 61026184060967) (lf 1144008871808401452) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832804051) (lf 7231970428395444469768) (lf 14832804051) (lf 14832804051)) (node (lf 16980549813) (lf 8707854091473201627184) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393353) (lf 11543314476) (lf 12416393353) (lf 12416393353)) (node (lf 1515687) (lf 9298185950421209350228) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861204) (lf 8191237151226128269324) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 140203773386943)) (node (node (lf 122606352326799) (lf 1080950782456741916) (lf 122606352326799) (lf 122606352326799)) (node (lf 103916399665325) (lf 1112492471583473678) (lf 103916399665325) (lf 103916399665325)) (node (lf 1053968771944571042) (lf 8191093043734633545754) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3408153))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 1008898681950765096) (lf 26940786663433) (lf 26940786663433)) (node (lf 1884374) (lf 5903597689503081414664) (lf 1884374) (lf 1884374)) (node (lf 132507192058031) (lf 8707709969688055742500) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10403111059) (lf 1035945571368353878) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 1080980470479093806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104422856248672278) (lf 8781713103371979554824) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153058410315284664) (lf 9445732872617296904260) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043618172539877081226) (lf 102266661453876) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120705081) (lf 9371981942711529554020) (lf 8120705081) (lf 8120705081)) (node (lf 53332690001951) (lf 8117261024846317568014) (lf 53332690001951) (lf 53332690001951)) (lf 70926620958785)) (node (node (lf 35736342749213) (lf 9297933718055750565916) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298010295745849426076) (lf 1112492472791433248) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134705543946405) (lf 8707709964190497603610) (lf 134705543946405) (lf 134705543946405)) (lf 3309873))) (node (node (node (lf 40133852209159) (lf 3539327) (lf 40133852209159) (lf 40133852209159)) (node (lf 792726454291169416) (lf 9298185926231953539112) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128657491853450) (lf 8707556831907562078216) (lf 128657491853450) (lf 128657491853450)) (node (lf 1153054011731837104) (lf 122057602613296) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 810733705035399300) (lf 94568469331996) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 132503030833321) (lf 1080990366889197626) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711852185) (lf 6051252709085342334988) (lf 16711852185) (lf 16711852185)) (lf 68727732019293)) (node (node (lf 12684861595) (lf 139650862661696) (lf 12684861595) (lf 12684861595)) (node (lf 67624193450011) (lf 12013600776) (lf 67624193450011) (lf 67624193450011)) (node (lf 1008928926708973726) (lf 96766553096206) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 141303956250817)) (node (node (lf 123708011454621) (lf 131951864905756) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325179) (lf 16577331248) (lf 17114325179) (lf 17114325179)) (node (lf 6912811049) (lf 8117306070738196004896) (lf 6912811049) (lf 6912811049)) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517145063587) (lf 1117024659587399710) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557171377) (lf 1071960077420576828) (lf 106115557171377) (lf 106115557171377)) (node (lf 13429788191944845590572) (lf 8781496943784004911136) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1269899) (lf 17046790270) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 9150422824656682041388) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 103363220307976) (lf 5839167571) (lf 5839167571)) (node (lf 8121131061) (lf 130856782774366) (lf 8121131061) (lf 8121131061))) (node (node (lf 1261038683667218440) (lf 98967321215016) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 103916265447589) (lf 1117015860944044104) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967070875) (lf 129751768203276) (lf 14967070875) (lf 14967070875)) (lf 9445872513899808129212)) (node (node (lf 34636831121423) (lf 139653278580836) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738221977645) (lf 999897532962947084) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101304993) (lf 8781713106670514438158) (lf 15101304993) (lf 15101304993)) (lf 3244301))) (node (node (node (lf 2483134469) (lf 3309933) (lf 2483134469) (lf 2483134469)) (node (lf 3154436131) (lf 8486285992607378423848) (lf 3154436131) (lf 3154436131)) (node (lf 565315) (lf 5239505895649074839560) (lf 565315) (lf 565315)) (node (lf 9298240007367613317292) (lf 122056797306916) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 96217938911367) (lf 131952939196460) (lf 96217938911367) (lf 96217938911367)) (node (lf 11142328850567594819598) (lf 8412724198492798189612) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832804051) (lf 8117450172732132589576) (lf 14832804051) (lf 14832804051)) (node (lf 991351) (lf 8781713125362212110384) (lf 991351) (lf 991351))) (node (node (lf 85232590831888008332066826) (lf 125355869110316) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466535) (lf 1144046260975550548) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441811996) (lf 8191345237617185357836) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445881518900173848766)) (node (node (lf 122606218076303) (lf 8486258964412544385052) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557138589) (lf 1062947927880466446) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930162520101) (lf 103364428267546) (lf 59930162520101) (lf 59930162520101)) (lf 3326235))) (node (node (node (lf 2617319431) (lf 3539321) (lf 2617319431) (lf 2617319431)) (node (lf 2751766537) (lf 1116985074618269736) (lf 2751766537) (lf 2751766537)) (node (lf 4899512329) (lf 6936615357632695353352) (lf 4899512329) (lf 4899512329)) (node (lf 1144046262788374758) (lf 8781532974780047196196) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12147990675) (lf 1135030260728823904) (lf 12147990675) (lf 12147990675)) (node (lf 35737416622121) (lf 9150620984139798331438) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761491) (lf 7231763265011608305676) (lf 1761491) (lf 1761491)) (node (lf 17114833147) (lf 9445795936206219739228) (lf 17114833147) (lf 17114833147))) (node (node (lf 51129505521691) (lf 138550545711156) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622761) (lf 9372063007504822370404) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664186958) (lf 6493974567954688507918) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304359002361)) (node (node (lf 53330676293663) (lf 6862999529118679597084) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523358271) (lf 1062937480237834272) (lf 8523358271) (lf 8523358271)) (node (lf 1099004218327990436) (lf 8707745992987516633114) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359031))) (node (node (node (lf 9740205152082650513412) (lf 10201686040) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1417261) (lf 9298194933431208296488) (lf 1417261) (lf 1417261)) (node (lf 1679501) (lf 6493974564656153624584) (lf 1679501) (lf 1679501)) (node (lf 2056437) (lf 107764756545596) (lf 2056437) (lf 2056437))) (node (node (lf 954862087519223940) (lf 123155772080156) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8855301943827497320616) (lf 1008911876090298432) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 136354475983000) (lf 8117288045344570212364) (lf 136354475983000) (lf 136354475983000)) (lf 68727329366109)) (node (node (lf 121508719730843) (lf 1966152) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001394393243) (lf 846775145363636232) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 122055320911886) (lf 1843297) (lf 1843297)) (lf 9482770506747171569856)) (node (node (lf 8265006124671624773784) (lf 1080980469271134236) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1581121) (lf 16577495108) (lf 1581121) (lf 1581121)) (node (lf 8120770601) (lf 103364830920736) (lf 8120770601) (lf 8120770601)) (lf 3260741)))) (node (node (node (node (lf 1335429) (lf 3342685) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 774711499716657192) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197728433) (lf 999906875724562483) (lf 141300197728433) (lf 141300197728433)) (node (lf 132507057873069) (lf 8781532972581023940640) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1206988891270258698) (lf 954848892238331932) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 130304812884109) (lf 9150449846254446313516) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698602707) (lf 129751499767816) (lf 14698602707) (lf 14698602707)) (node (lf 7852564533) (lf 140753461313646) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780617) (lf 126455112319016) (lf 10805780617) (lf 10805780617)) (node (lf 134702859460773) (lf 1135032458745249864) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810525) (lf 8117360102938608271372) (lf 1810525) (lf 1810525)) (lf 70927023726687)) (node (node (lf 52228882915343) (lf 16913399932) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311917) (lf 1153019920293822476) (lf 68723839311917) (lf 68723839311917)) (node (lf 2105569) (lf 6936696432321592819738) (lf 2105569) (lf 2105569)) (lf 3162383))) (node (node (node (lf 1122437) (lf 3260783) (lf 1122437) (lf 1122437)) (node (lf 15503532199) (lf 8412553059507934543912) (lf 15503532199) (lf 15503532199)) (node (lf 11953868501719538221060) (lf 6493884492663606050824) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029808201775) (lf 6936768495413189017636) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 783713206178758790) (lf 963875882702389312) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131404458762415) (lf 9150611975841031946284) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443416773) (lf 9445615746041636225032) (lf 16443416773) (lf 16443416773)) (node (lf 2040055) (lf 8707854098070271393852) (lf 2040055) (lf 2040055))) (node (node (lf 102815008792731) (lf 139649520484396) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023615) (lf 9298185957018279116896) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811344076) (lf 8707863078881247084556) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023841377)) (node (node (lf 7010483411371519295630) (lf 6641602571436743295004) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472861) (lf 882790193923776538) (lf 139101174472861) (lf 139101174472861)) (node (lf 6778560549) (lf 129752707727386) (lf 6778560549) (lf 6778560549)) (lf 3277089))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 92919941079177) (lf 8412724196293774934056) (lf 92919941079177) (lf 92919941079177)) (node (lf 876635) (lf 8707502788712033533960) (lf 876635) (lf 876635)) (node (lf 16175194349) (lf 9445723847825856102436) (lf 16175194349) (lf 16175194349))) (node (node (lf 12147990681) (lf 1144039659006836836) (lf 12147990681) (lf 12147990681)) (node (lf 1369129474381430828) (lf 9298023803242437673012) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101255893) (lf 6493947545257412608012) (lf 15101255893) (lf 15101255893)) (node (lf 17114816747) (lf 9445804952201567518828) (lf 17114816747) (lf 17114816747))) (node (node (lf 33537319477261) (lf 136351925076026) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526425) (lf 1135043461646352504) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862875) (lf 9445453619753585475598) (lf 140202833862875) (lf 140202833862875)) (lf 141304358904033)) (node (node (lf 10625756967207516225564) (lf 8412553052910864777244) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228243487) (lf 806241101328810020) (lf 4228243487) (lf 4228243487)) (node (lf 16040911075) (lf 8707854079378573721626) (lf 16040911075) (lf 16040911075)) (lf 3522871))) (node (node (node (lf 92919001325701) (lf 11543863340) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538393350157) (lf 1144046258022760488) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906611405) (lf 8191075019440519381000) (lf 15906611405) (lf 15906611405)) (node (lf 2056439) (lf 130854501072956) (lf 2056439) (lf 2056439))) (node (node (lf 1677910023) (lf 138548935098396) (lf 1677910023) (lf 1677910023)) (node (lf 1080969475564863656) (lf 8412724209487914467392) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6241869907) (lf 90169349013516) (lf 6241869907) (lf 6241869907)) (lf 139105067180253)) (node (node (lf 103914654638221) (lf 123159530176596) (lf 103914654638221) (lf 103914654638221)) (node (lf 1126004372998078618) (lf 1071955126732570632) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010313249) (lf 7231916388498450808846) (lf 70925010313249) (lf 70925010313249)) (lf 3162371)) (node (node (lf 2617548835) (lf 9298185919634883772444) (lf 2617548835) (lf 2617548835)) (node (lf 35738221944865) (lf 15839158380) (lf 35738221944865) (lf 35738221944865)) (node (lf 1925227) (lf 129753110380576) (lf 1925227) (lf 1925227)) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 1144046257217454108) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241712) (lf 17181335680) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040943843) (lf 8191147090228696973344) (lf 16040943843) (lf 16040943843))) (node (node (lf 92369178402950) (lf 1138760) (lf 92369178402950) (lf 92369178402950)) (node (lf 59926403915789) (lf 8486285994806401679404) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731087) (lf 6936714436824497684488) (lf 7449731087) (lf 7449731087)) (node (lf 2056371) (lf 130855037943876) (lf 2056371) (lf 2056371))) (node (node (lf 10268893319) (lf 117658348077086) (lf 10268893319) (lf 10268893319)) (node (lf 1482931) (lf 9298185939426093072448) (lf 1482931) (lf 1482931)) (node (lf 8255135771) (lf 8191093036038052151308) (lf 8255135771) (lf 8255135771)) (lf 141304224522429)) (node (node (lf 14832607389) (lf 125359358771296) (lf 14832607389) (lf 14832607389)) (node (lf 68723839311931) (lf 12013633548) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843423) (lf 7231970431693979353102) (lf 1843423) (lf 1843423)) (lf 3178761))) (node (node (node (lf 1335435) (lf 3342687) (lf 1335435) (lf 1335435)) (node (lf 8412526040113757855906) (lf 9150359772062875484200) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197630113) (lf 1112519962998456388) (lf 141300197630113) (lf 141300197630113)) (node (lf 139104396091565) (lf 8707863089876363362336) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918828892453707914) (lf 864777999202385950) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1062952877763625100) (lf 131952938647596) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1531287651155091538) (lf 8191147077034557440008) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16712114357) (lf 8707746005082144538672) (lf 16712114357) (lf 16712114357))) (node (node (lf 1515673) (lf 98967589650476) (lf 1515673) (lf 1515673)) (node (lf 93696104730989123072213014) (lf 1135043453861691464) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332555767837) (lf 8117414146134136815628) (lf 53332555767837) (lf 53332555767837)) (lf 141304358985951)) (node (node (lf 122606352326811) (lf 7084261378811794538524) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557187765) (lf 9530433550) (lf 106115557187765) (lf 106115557187765)) (node (lf 15369789603) (lf 6493992588950267789338) (lf 15369789603) (lf 15369789603)) (lf 3326223))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (node (lf 15503515783) (lf 9298023796645367906344) (lf 15503515783) (lf 15503515783)) (node (lf 125358554259588) (lf 8781280757807751200776) (lf 125358554259588) (lf 125358554259588)) (node (lf 13503584176538181550126) (lf 8781442902787499622436) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1237139) (lf 1135023663659057236) (lf 1237139) (lf 1237139)) (node (lf 1071961176731410598) (lf 1026916379263565870) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16443482325) (lf 8707863076682223829000) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259515448) (lf 9445723865418042146884) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8043492070650799079562) (lf 16107552814) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543157) (lf 1080990369707769956) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976408625308) (lf 84671925010446) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70926889590881)) (node (node (lf 8191210140077751713934) (lf 8264916049926136627228) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808194401697964) (lf 1112519960179884058) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134706081079493) (lf 8707655920994969059354) (lf 134706081079493) (lf 134706081079493)) (lf 3440943))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 101716705222793) (lf 8486529186987256873000) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925339) (lf 6493947543058389352456) (lf 1925339) (lf 1925339)) (node (lf 141303419347121) (lf 103365904662576) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14295474309) (lf 105563317338136) (lf 14295474309) (lf 14295474309)) (node (lf 132503030849705) (lf 8486529196882861523002) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711868569) (lf 8707556834106585333772) (lf 16711868569) (lf 16711868569)) (lf 9372081034554964132026)) (node (node (lf 88521223397517) (lf 16107700288) (lf 88521223397517) (lf 88521223397517)) (node (lf 9150449853405299277976) (lf 806222407751811080) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699612319) (lf 8117306060842591354894) (lf 140202699612319) (lf 140202699612319)) (lf 141304224751809)) (node (node (lf 123705863954589) (lf 9371810766343270563868) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114341567) (lf 1062939679999754276) (lf 17114341567) (lf 17114341567)) (node (lf 6913040425) (lf 90170691190816) (lf 6913040425) (lf 6913040425)) (lf 3309885)))) (node (node (node (node (lf 548871) (lf 3408215) (lf 548871) (lf 548871)) (node (lf 88255274414894044227608610) (lf 1080980469405351966) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115691323553) (lf 1112496872717058108) (lf 106115691323553) (lf 106115691323553)) (node (lf 1639378441399517284) (lf 8117414157129253093408) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 221195) (lf 1966219) (lf 221195) (lf 221195)) (node (lf 130304007577765) (lf 9297969755648862617644) (lf 130304007577765) (lf 130304007577765)) (node (lf 1966284) (lf 8707601867903835865096) (lf 1966284) (lf 1966284)) (node (lf 9224480056518695862450) (lf 130856648556636) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 139648580960286) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 131955623100488) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 107761535320076) (lf 14832853147) (lf 14832853147)) (lf 9445872513900345131228)) (node (node (lf 18144022454287) (lf 16107995236) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064438813) (lf 882803942651101196) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101321377) (lf 8191237152325639897102) (lf 15101321377) (lf 15101321377)) (lf 3326217))) (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 8412526040113757855876) (lf 6862972514117985091624) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9445602264933595480224) (lf 1071977669606621276) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8855504637150434525356) (lf 103365099356196) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961593097067773902854) (lf 1144001176099864606) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 34637904994319) (lf 7896161321232462676012) (lf 34637904994319) (lf 34637904994319)) (node (lf 14295916741) (lf 8117414143935113560072) (lf 14295916741) (lf 14295916741)) (node (lf 16443547861) (lf 8781641067768174051376) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269787) (lf 116559775957036) (lf 1269787) (lf 1269787)) (node (lf 1515671) (lf 1080990368634028116) (lf 1515671) (lf 1515671)) (node (lf 12839366271999406669852) (lf 8707745985290935238668) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445881521099734106334)) (node (node (lf 122608365609119) (lf 6862945485923151052828) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021037) (lf 882803942785318926) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 8707601877799440515098) (lf 1876069) (lf 1876069)) (lf 3162395))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 2751782921) (lf 1026913080728682536) (lf 2751782921) (lf 2751782921)) (node (lf 1753222) (lf 6051171642093026263048) (lf 1753222) (lf 1753222)) (node (lf 140203907735727) (lf 8117450188125295378468) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161240211) (lf 131955757768790) (lf 14161240211) (lf 14161240211)) (node (lf 1071961176664227982) (lf 1080987067548958766) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1540295949585891350) (lf 9445795890026731372552) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 8523849851) (lf 8781713136357328388164) (lf 8523849851) (lf 8523849851))) (node (node (lf 1286173) (lf 105565196386356) (lf 1286173) (lf 1286173)) (node (lf 3825541145) (lf 1117024664285020260) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701855) (lf 8781343811501069385742) (lf 69825498701855) (lf 69825498701855)) (lf 14167680482238421467232)) (node (node (lf 53328528793629) (lf 783712101901647900) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808193998979228) (lf 882803943993278496) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099008066820260036) (lf 8781496940485470027802) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3326257))) (node (node (node (lf 40134926082057) (lf 3178881) (lf 40134926082057) (lf 40134926082057)) (node (lf 828755251310133384) (lf 9371972902526925963304) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679557) (lf 8781343808202534502408) (lf 1679557) (lf 1679557)) (node (lf 958547) (lf 129754184122416) (lf 958547) (lf 958547))) (node (node (lf 954848893111255172) (lf 10469572636) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 132504104607917) (lf 9298194943326812946490) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711950489) (lf 87970325725196) (lf 16711950489) (lf 16711950489)) (lf 70926889492573)) (node (node (lf 14832345243) (lf 15033172040) (lf 14832345243) (lf 14832345243)) (node (lf 11585104751533025091634) (lf 16577003528) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1144037465621479582) (lf 103363622961166) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 141303956119745)) (node (node (lf 123708011454617) (lf 1116978477548503068) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819226783) (lf 12617932860) (lf 12819226783) (lf 12819226783)) (node (lf 8121000009) (lf 8707601881097975398432) (lf 8121000009) (lf 8121000009)) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3195229) (lf 1106053) (lf 1106053)) (node (lf 99517413499043) (lf 1135039058096914462) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557171361) (lf 1112519962461585468) (lf 106115557171361) (lf 106115557171361)) (node (lf 1639378441399468076) (lf 8117450185926272122912) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1155085) (lf 1134990678310223896) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 9297996777246626889772) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704933395) (lf 107761266884616) (lf 5704933395) (lf 5704933395)) (node (lf 8389566565) (lf 140752387571806) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780631) (lf 105564391079976) (lf 10805780631) (lf 10805780631)) (node (lf 12685090997) (lf 1035953265466703944) (lf 12685090997) (lf 12685090997)) (node (lf 14698569883) (lf 130851279847436) (lf 14698569883) (lf 14698569883)) (lf 9335178535360133824700)) (node (node (lf 52229017165839) (lf 16108011622) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221977629) (lf 1062947927746248716) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248821469) (lf 9445795893325266255886) (lf 17248821469) (lf 17248821469)) (lf 3260685))) (node (node (node (lf 4630618117) (lf 3342701) (lf 4630618117) (lf 4630618117)) (node (lf 11342766243) (lf 1080959579355201576) (lf 11342766243) (lf 11342766243)) (node (lf 680003) (lf 5682227753418909384712) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 129753378816036) (lf 1957999) (lf 1957999))) (node (node (lf 86871016292486) (lf 1144008872681259052) (lf 86871016292486) (lf 86871016292486)) (node (lf 97318524477583) (lf 9298167914032467279916) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832804037) (lf 8191237149027105013768) (lf 14832804037) (lf 14832804037)) (node (lf 1040503) (lf 8117450201319434911804) (lf 1040503) (lf 1040503))) (node (node (lf 85232590957989897477251082) (lf 16107536428) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466519) (lf 9371954913417183887446) (lf 1466519) (lf 1466519)) (node (lf 139103322218709) (lf 8707854071681992327180) (lf 139103322218709) (lf 139103322218709)) (lf 9408965512754617893054)) (node (node (lf 122608365592731) (lf 1080956280014962716) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472885) (lf 1071955127135223822) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315693637) (lf 107762474844186) (lf 7315693637) (lf 7315693637)) (lf 3440927))) (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (node (lf 3288670217) (lf 1134999473396187176) (lf 3288670217) (lf 3288670217)) (node (lf 745551) (lf 7231763262812585050120) (lf 745551) (lf 745551)) (node (lf 1080995317913796782) (lf 8191345250811324891172) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14295474323) (lf 1144037459110920203) (lf 14295474323) (lf 14295474323)) (node (lf 35737416605737) (lf 1135039059170656302) (lf 35737416605737) (lf 35737416605737)) (node (lf 1827031) (lf 5903651734897633214476) (lf 1827031) (lf 1827031)) (node (lf 16980599019) (lf 8781713150650979549278) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537051025421) (lf 105565599039546) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622745) (lf 9372081021903331885156) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 6936696425724523053070) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304359002353)) (node (node (lf 35736342732825) (lf 7084360458003596869660) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228341807) (lf 1062937480976498720) (lf 4228341807) (lf 4228341807)) (node (lf 9003074083391570215076) (lf 8781532969282489057306) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408183))) (node (node (node (lf 9740205152083657170950) (lf 10470121500) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 33538393350181) (lf 9371981909726180720680) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832738501) (lf 6936696422425988169736) (lf 14832738501) (lf 14832738501)) (node (lf 2007267) (lf 120958896275516) (lf 2007267) (lf 2007267))) (node (node (lf 954862087519273092) (lf 125354795368476) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1080961229026328744) (lf 131954280824896) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 136354475966616) (lf 8707583855704349605900) (lf 136354475966616) (lf 136354475966616)) (lf 68726792364093)) (node (node (lf 10805813389) (lf 16643981384) (lf 10805813389) (lf 10805813389)) (node (lf 855787295844221082) (lf 882803942382665736) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010329693) (lf 129751902421006) (lf 70925010329693) (lf 70925010329693)) (lf 9482770506746634698944)) (node (node (lf 1008911880453079192) (lf 8412724189696705167388) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738356260913) (lf 14765416540) (lf 35738356260913) (lf 35738356260913)) (node (lf 1621361843396968488) (lf 107762877497376) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3293509)))) (node (node (node (node (lf 1138823) (lf 3162463) (lf 1138823) (lf 1138823)) (node (lf 125906229469349) (lf 7822194198753371848744) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197728417) (lf 999906881429028932) (lf 141300197728417) (lf 141300197728417)) (node (lf 139104127639781) (lf 9445615759235775758368) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 9887652997285959254020) (lf 131951865454620) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 846773498580074636) (lf 9298023798844391161900) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569875) (lf 130851011411976) (lf 14698569875) (lf 14698569875)) (node (lf 7852433461) (lf 7231970450385677025328) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416458905) (lf 16107503656) (lf 12416458905) (lf 12416458905)) (node (lf 16443220149) (lf 1117019159478976584) (lf 16443220149) (lf 16443220149)) (node (lf 68725718605909) (lf 8191147079233580695564) (lf 68725718605909) (lf 68725718605909)) (lf 115457138711704186634747966)) (node (node (lf 86441664369572064459407374) (lf 17047617662) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33538661785629) (lf 806232303759261710) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843361) (lf 7231844337501482516506) (lf 1843361) (lf 1843361)) (lf 3211535))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 11745419427) (lf 1080966176425066536) (lf 11745419427) (lf 11745419427)) (node (lf 11953940559313576148996) (lf 6936606350433440595976) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13503584176538450182222) (lf 7231916400593078714404) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1204243) (lf 1026926277485690944) (lf 1204243) (lf 1204243)) (node (lf 131403519221903) (lf 9150620983040286703660) (lf 131403519221903) (lf 131403519221903)) (node (lf 1745093) (lf 8191345235418162102280) (lf 1745093) (lf 1745093)) (node (lf 2089207) (lf 8707863105269526151228) (lf 2089207) (lf 2089207))) (node (node (lf 120407194837147) (lf 105564793733166) (lf 120407194837147) (lf 120407194837147)) (node (lf 1368215) (lf 9371972933313251541088) (lf 1368215) (lf 1368215)) (node (lf 8265136760400524181660) (lf 8781650055176219508748) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70927023841345)) (node (node (lf 8191075032088930599054) (lf 6862963500321660567580) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100905971885) (lf 882790197346467866) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930162274341) (lf 130852219371546) (lf 59930162274341) (lf 59930162274341)) (lf 3391779))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 97318121824393) (lf 1080987067146305576) (lf 97318121824393) (lf 97318121824393)) (node (lf 12175328519692063621130) (lf 8781289765007005958152) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132507192107185) (lf 8707863092075386617892) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295474329) (lf 1144052852273938499) (lf 14295474329) (lf 14295474329)) (node (lf 1369129474381430824) (lf 9298023806540972556346) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16711868629) (lf 6936669403027247153164) (lf 16711868629) (lf 16711868629)) (lf 17114816731)) (node (node (lf 51129505521677) (lf 138550948364346) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711688377) (lf 1144050660901109880) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195679) (lf 90169483231246) (lf 123710025195679) (lf 123710025195679)) (lf 141304358904001)) (node (node (lf 10625756967207516225560) (lf 1080966175619760156) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523341871) (lf 882803944261713956) (lf 8523341871) (lf 8523341871)) (node (lf 16040911015) (lf 8707863086577828479002) (lf 16040911015) (lf 16040911015)) (lf 3359035))) (node (node (node (lf 756688309476966532) (lf 11678081070) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59927477755949) (lf 9298275998224501112872) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832738445) (lf 8707583853505326350344) (lf 14832738445) (lf 14832738445)) (node (lf 2023651) (lf 140750105870396) (lf 2023651) (lf 2023651))) (node (node (lf 5838675991) (lf 139648446742556) (lf 5838675991) (lf 5838675991)) (node (lf 434227) (lf 9150593972437638709312) (lf 434227) (lf 434227)) (node (lf 8255152219) (lf 6493992581253686394892) (lf 8255152219) (lf 8255152219)) (lf 139105067180221)) (node (node (lf 121506840682637) (lf 125358553464916) (lf 121506840682637) (lf 121506840682637)) (node (lf 1548349) (lf 1153019920025387016) (lf 1548349) (lf 1548349)) (node (lf 15101321437) (lf 8117360104038119899150) (lf 15101321437) (lf 15101321437)) (lf 3227907)) (node (node (lf 10699552943005363372067) (lf 1080990364875931676) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 70922862567473) (lf 15838666860) (lf 70922862567473) (lf 70922862567473)) (node (lf 7449976939) (lf 130852622024736) (lf 7449976939) (lf 7449976939)) (lf 3260747))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 9298275991627431346204) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115691421873) (lf 846775148047990832) (lf 106115691421873) (lf 106115691421873)) (node (lf 16846282987) (lf 8707655924293503942688) (lf 16846282987) (lf 16846282987))) (node (node (lf 92369178402948) (lf 14228217940) (lf 92369178402948) (lf 92369178402948)) (node (lf 59927477723149) (lf 9150368781461153497132) (lf 59927477723149) (lf 59927477723149)) (node (lf 16175079629) (lf 7231862342004387381256) (lf 16175079629) (lf 16175079629)) (node (lf 1859795) (lf 140750642741316) (lf 1859795) (lf 1859795))) (node (node (lf 10671546515) (lf 123155906297886) (lf 10671546515) (lf 10671546515)) (node (lf 1532083) (lf 1117024661869101120) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 8707601870102859120652) (lf 14967087323) (lf 14967087323)) (lf 139104664527069)) (node (node (lf 121508719730829) (lf 136354475212896) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064504365) (lf 16577036300) (lf 33539064504365) (lf 33539064504365)) (node (lf 17248821471) (lf 8117414147233648443406) (lf 17248821471) (lf 17248821471)) (lf 3211529))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 9297933724652820332584) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7121298999747529801888) (lf 1153029265336860723) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104127590605) (lf 8781650066171335786528) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7527046286980775231620) (lf 963857191004717086) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 1116987273641525292) (lf 1433647) (lf 1433647)) (node (lf 1531287650685304900) (lf 8707655911099364409352) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16980549861) (lf 8781532981377116962864) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780617) (lf 102266124582956) (lf 10805780617) (lf 10805780617)) (node (lf 1515699) (lf 1144050653250650184) (lf 1515699) (lf 1515699)) (node (lf 68725987057693) (lf 8781496932788888633356) (lf 68725987057693) (lf 68725987057693)) (lf 141304358887647)) (node (node (lf 88521357582479) (lf 8264852999531353325596) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557187757) (lf 16577052686) (lf 106115557187757) (lf 106115557187757)) (node (lf 15772475619) (lf 7231862351899992031258) (lf 15772475619) (lf 15772475619)) (lf 3358995))) (node (node (node (lf 1351813) (lf 3424627) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 9371810772940340330536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026937276964839556) (lf 9445363544462503018504) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 140203907735787) (lf 7231970443788607258660) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269907) (lf 1008923973604081750) (lf 1269907) (lf 1269907)) (node (lf 1071953480082833550) (lf 1035923578652524590) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1761367) (lf 8781650052977196253192) (lf 1761367) (lf 1761367)) (node (lf 16712114361) (lf 8707863109667572662340) (lf 16712114361) (lf 16712114361))) (node (node (lf 8043618172539944263818) (lf 136351119769646) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3825639465) (lf 9150621013826612281444) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 6493947546356924235790) (lf 1826911) (lf 1826911)) (lf 70926889590849)) (node (node (lf 1318945) (lf 8412490002516081475612) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697948) (lf 12013797408) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134706081079461) (lf 8781442897289941483546) (lf 134706081079461) (lf 134706081079461)) (lf 3178801))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (node (lf 6789194545579406164104) (lf 1080989266169593896) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1794187) (lf 8117261021547782684680) (lf 1794187) (lf 1794187)) (node (lf 16175177905) (lf 107763951239216) (lf 16175177905) (lf 16175177905))) (node (node (lf 14295670941) (lf 86871887822876) (lf 14295670941) (lf 14295670941)) (node (lf 132504104607919) (lf 9150611983537613340730) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711950549) (lf 8781343810401557757964) (lf 16711950549) (lf 16711950549)) (lf 2072701)) (node (node (lf 103914654638235) (lf 136352327729216) (lf 103914654638235) (lf 103914654638235)) (node (lf 1531963) (lf 806232303356608520) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 8191093037137563779086) (lf 140202699579551) (lf 140202699579551)) (lf 141304224686273)) (node (node (lf 106113677910169) (lf 1026906483658915868) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325103) (lf 1071955128611618852) (lf 12819325103) (lf 12819325103)) (node (lf 8121016393) (lf 6936714450018637217824) (lf 8121016393) (lf 8121016393)) (lf 3350935)))) (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 1080987066475216926) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744817) (lf 1112510066856788028) (lf 141300197744817) (lf 141300197744817)) (node (lf 1639370194860933164) (lf 8191201133424225517600) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1155211) (lf 16644137080) (lf 1155211) (lf 1155211)) (node (lf 103915728511117) (lf 7084387488397454164012) (lf 103915728511117) (lf 103915728511117)) (node (lf 16107962572) (lf 8781388844198808289288) (lf 16107962572) (lf 16107962572)) (node (lf 8389599349) (lf 140752253354076) (lf 8389599349) (lf 8389599349))) (node (node (lf 18143619768329) (lf 94569274638376) (lf 18143619768329) (lf 18143619768329)) (node (lf 11363716799950966136882) (lf 1117009263874179144) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967070931) (lf 120955675049996) (lf 14967070931) (lf 14967070931)) (lf 9445872513900345131196)) (node (node (lf 52229017165851) (lf 136354743648356) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860077) (lf 1112496869495832588) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843421) (lf 8707745986390446866446) (lf 1843421) (lf 1843421)) (lf 3178765))) (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 783718698971414568) (lf 1368103) (lf 1368103)) (node (lf 9445602264933327044768) (lf 1112518865231642718) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9298240007368015970476) (lf 107763145932836) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9961593105863866925062) (lf 1144001175226966046) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 61027123601455) (lf 9150539918246993887276) (lf 61027123601455) (lf 61027123601455)) (node (lf 1745107) (lf 8707709954294892953608) (lf 1745107) (lf 1745107)) (node (lf 16443547829) (lf 8707863098672456384560) (lf 16443547829) (lf 16443547829))) (node (node (lf 32437673631771) (lf 117659287601196) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023609) (lf 1117024663211278420) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441861148) (lf 8781532961585907662860) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9445881521099734106302)) (node (node (lf 87421577519247) (lf 756690504137375772) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021021) (lf 1112496869630050318) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693667) (lf 8781388854094412939290) (lf 7315693667) (lf 7315693667)) (lf 3195163))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 26940786647049) (lf 1035920280117641256) (lf 26940786647049) (lf 26940786647049)) (node (lf 1884294) (lf 78074452492296) (lf 1884294) (lf 1884294)) (node (lf 140203773485231) (lf 8191237164420267802660) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10537345171) (lf 1135024763170685014) (lf 10537345171) (lf 10537345171)) (node (lf 1450033) (lf 8486529190285791756334) (lf 1450033) (lf 1450033)) (node (lf 1540295950055694358) (lf 9445804897225986129928) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 8389615675) (lf 9445804930211334963268) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143888236557) (lf 16107601972) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639529) (lf 1144046262049292388) (lf 8120639529) (lf 8120639529)) (node (lf 69825364451359) (lf 9445426598155821203470) (lf 69825364451359) (lf 69825364451359)) (lf 14167680482238421270592)) (node (node (lf 35736342749209) (lf 8412499009715336232988) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592315) (lf 1112510064977739808) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820260004) (lf 8117450182627737239578) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375413))) (node (node (node (lf 9740061028098481635332) (lf 3277185) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 828759099802173576) (lf 1080990365681238056) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1810637) (lf 6051252706886319079432) (lf 1810637) (lf 1810637)) (node (lf 111830139851395718072385586) (lf 130853695766576) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 954862087519273106) (lf 116558702215196) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 132504104607913) (lf 1117024661466447930) (lf 132504104607913) (lf 132504104607913)) (node (lf 136354475983060) (lf 6936696424625011425292) (lf 136354475983060) (lf 136354475983060)) (lf 70926889492541)) (node (node (lf 103914386186381) (lf 15301640264) (lf 103914386186381) (lf 103914386186381)) (node (lf 94905178124558541550665754) (lf 806241099449761800) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144037465621446814) (lf 107761669537806) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141303419248833)) (node (node (lf 864779649745649816) (lf 1134992876326420508) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325167) (lf 16577429564) (lf 17114325167) (lf 17114325167)) (node (lf 8120999977) (lf 8781388857392947822624) (lf 8120999977) (lf 8120999977)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3277149) (lf 1138821) (lf 1138821)) (node (lf 125906229436579) (lf 6420241649148895789096) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197728441) (lf 990899682174271556) (lf 141300197728441) (lf 141300197728441)) (node (lf 132507057873125) (lf 8191237162221244547104) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1206980094170578948) (lf 864776899690758172) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 130304812884133) (lf 8265006130714777223212) (lf 130304812884133) (lf 130304812884133)) (node (lf 102157552558725185994768402) (lf 120955406614536) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389566549) (lf 130857722298476) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893321) (lf 11274879016) (lf 10268893321) (lf 10268893321)) (node (lf 12416622757) (lf 131956696973384) (lf 12416622757) (lf 12416622757)) (node (lf 16846119067) (lf 140746884644876) (lf 16846119067) (lf 16846119067)) (lf 9445872510601273245884)) (node (node (lf 52228882915351) (lf 136354877866086) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723839311925) (lf 1112518859728715788) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101304993) (lf 6051252716781923729434) (lf 15101304993) (lf 15101304993)) (lf 3293453))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (node (lf 11745435815) (lf 9150368779262130241576) (lf 11745435815) (lf 11745435815)) (node (lf 1613893) (lf 6051162634893771505672) (lf 1613893) (lf 1613893)) (node (lf 69826438324271) (lf 130852890460196) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95667109314694) (lf 131953073414190) (lf 95667109314694) (lf 95667109314694)) (node (lf 131403519221927) (lf 9371954890327439704108) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443482325) (lf 8707745983091911983112) (lf 16443482325) (lf 16443482325)) (node (lf 974951) (lf 8781532987974186729532) (lf 974951) (lf 974951))) (node (node (lf 85232590957988797898440714) (lf 136350985551916) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564839) (lf 1080989269927690336) (lf 1564839) (lf 1564839)) (node (lf 139103322218653) (lf 8781641047976964751372) (lf 139103322218653) (lf 139103322218653)) (lf 2105473)) (node (node (lf 122606218043535) (lf 9150341751067296202780) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557073053) (lf 1153019920428040206) (lf 106115557073053) (lf 106115557073053)) (node (lf 7315693605) (lf 120956614574106) (lf 7315693605) (lf 7315693605)) (lf 3178785))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 3825541129) (lf 1144006672785145896) (lf 3825541129) (lf 3825541129)) (node (lf 876623) (lf 8117206978352254140424) (lf 876623) (lf 876623)) (node (lf 1144046262788374702) (lf 8707854084876131860516) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14295670931) (lf 1144037459983581280) (lf 14295670931) (lf 14295670931)) (node (lf 11215908654132681343016) (lf 7084387492795500675124) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967038103) (lf 6051225687487578062860) (lf 14967038103) (lf 14967038103)) (node (lf 16980599003) (lf 9445795937305731367006) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237069837) (lf 125356808634426) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622837) (lf 1117024664419237990) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664186910) (lf 7231844330904412749838) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 141304359002305)) (node (node (lf 53330676293657) (lf 7084387479601361141788) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228341791) (lf 1112518861070893088) (lf 4228341791) (lf 4228341791)) (node (lf 1099008066820014244) (lf 9445615755937240875034) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3424567))) (node (node (node (lf 9740205152083657170948) (lf 10604339230) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 26941055082509) (lf 1117024660258488360) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480325) (lf 7231844327605877866504) (lf 15906480325) (lf 15906480325)) (node (lf 2007251) (lf 122058407919676) (lf 2007251) (lf 2007251))) (node (node (lf 1677910035) (lf 16107405340) (lf 1677910035) (lf 1677910035)) (node (lf 1080969475564880044) (lf 1080980471687053376) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1794139) (lf 8781370831999322030092) (lf 1794139) (lf 1794139)) (lf 114852675792889672658288700)) (node (node (lf 12684894365) (lf 16912449608) (lf 12684894365) (lf 12684894365)) (node (lf 1126004373065261234) (lf 999897532694511624) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690051105) (lf 130851414065166) (lf 53332690051105) (lf 53332690051105)) (lf 9482770504547611443392)) (node (node (lf 1008911880453062808) (lf 8486529180390187106332) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35738356162593) (lf 14899634270) (lf 35738356162593) (lf 35738356162593)) (node (lf 1621351947657871400) (lf 120957017227296) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 8412490009113151242280) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115288670369) (lf 999906877402497092) (lf 106115288670369) (lf 106115288670369)) (node (lf 139104127639725) (lf 8191345248612301635616) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 774704907278172292) (lf 1116978478823964700) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062952877965025444) (lf 9371810775139363586092) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 981902380739747986) (lf 140746616209416) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16980582645) (lf 8707709976285125509168) (lf 16980582645) (lf 16980582645))) (node (node (lf 1319065) (lf 136350717116456) (lf 1319065) (lf 1319065)) (node (lf 16443154597) (lf 136355548954696) (lf 16443154597) (lf 16443154597)) (node (lf 51133398294557) (lf 8707655913298387664908) (lf 51133398294557) (lf 51133398294557)) (lf 115457138711704186634616894)) (node (node (lf 88521357615255) (lf 138555109113976) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570810925) (lf 806234502782550030) (lf 68723570810925) (lf 68723570810925)) (node (lf 17248821409) (lf 8117288053041151606810) (lf 17248821409) (lf 17248821409)) (lf 3244303))) (node (node (node (lf 13221568645) (lf 3309935) (lf 13221568645) (lf 13221568645)) (node (lf 15503515811) (lf 9150422822457658785832) (lf 15503515811) (lf 15503515811)) (node (lf 11953940565910645915652) (lf 7231754255613330292744) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13503584176538450182190) (lf 8117360116132747804708) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1812127763) (lf 1135012668542779456) (lf 1812127763) (lf 1812127763)) (node (lf 131403384938639) (lf 9298276000423524368428) (lf 131403384938639) (lf 131403384938639)) (node (lf 2007253) (lf 8707854069482969071624) (lf 2007253) (lf 2007253)) (node (lf 2023655) (lf 8191345268403510935620) (lf 2023655) (lf 2023655))) (node (node (lf 102814874558611) (lf 11677532206) (lf 102814874558611) (lf 102814874558611)) (node (lf 2023591) (lf 9298276029010826690656) (lf 2023591) (lf 2023591)) (node (lf 9298167940976811344028) (lf 9445732841830971326476) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70927023808609)) (node (node (lf 8191210140627843104918) (lf 7084324429206577840156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100905971869) (lf 1112496870435356698) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307497681093) (lf 7231916395095520575514) (lf 130307497681093) (lf 130307497681093)) (lf 3195173))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222821) (lf 9150593959243499175976) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794253) (lf 9445372551661757775880) (lf 1794253) (lf 1794253)) (node (lf 17248952559) (lf 8781650068370359042084) (lf 17248952559) (lf 17248952559))) (node (node (lf 12147957893) (lf 85772107743256) (lf 12147957893) (lf 12147957893)) (node (lf 1369129474381414440) (lf 1026922976333332538) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14430150809) (lf 7231817308207136849932) (lf 14430150809) (lf 14430150809)) (lf 17114816699)) (node (node (lf 51131384602653) (lf 12885491776) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416524441) (lf 1144052859924365436) (lf 12416524441) (lf 12416524441)) (node (lf 123710025162911) (lf 6493992582353198022670) (lf 123710025162911) (lf 123710025162911)) (lf 141304358772929)) (node (node (lf 10625756967207516209176) (lf 9150422815860589019164) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575611) (lf 1112510065246175268) (lf 12953575611) (lf 12953575611)) (node (lf 1108016365720846502) (lf 8781650062872800903194) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391803))) (node (node (node (lf 83572078723204) (lf 12080734260) (lf 83572078723204) (lf 83572078723204)) (node (lf 59926672416781) (lf 9372062974519473537064) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906480269) (lf 9445453616455050592264) (lf 15906480269) (lf 15906480269)) (node (lf 2023603) (lf 120959433146436) (lf 2023603) (lf 2023603))) (node (node (lf 5838725143) (lf 94568603549726) (lf 5838725143) (lf 5838725143)) (node (lf 483379) (lf 9298167925027583557696) (lf 483379) (lf 483379)) (node (lf 6241869851) (lf 6936714439023520940044) (lf 6241869851) (lf 6241869851)) (lf 141304224719037)) (node (node (lf 121508719763613) (lf 138552693194836) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026805) (lf 806222408020246540) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101321437) (lf 8191147080333092323342) (lf 15101321437) (lf 15101321437)) (lf 3252619)) (node (node (lf 11208532131) (lf 9150620974244193681436) (lf 11208532131) (lf 11208532131)) (node (lf 70922862567457) (lf 16577822828) (lf 70922862567457) (lf 70922862567457)) (node (lf 16040960235) (lf 140748226822176) (lf 16040960235) (lf 16040960235)) (lf 3293515))))) (node (node (node (node (node (lf 155655) (lf 3424597) (lf 155655) (lf 155655)) (node (lf 55528894341157) (lf 1080956280149180446) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691421857) (lf 1112510066051481648) (lf 106115691421857) (lf 106115691421857)) (node (lf 1941613) (lf 8781442900588476366880) (lf 1941613) (lf 1941613))) (node (node (lf 106507) (lf 15033524320) (lf 106507) (lf 106507)) (node (lf 103915728511141) (lf 6862999537914772619308) (lf 103915728511141) (lf 103915728511141)) (node (lf 16107962572) (lf 8117306057544056471560) (lf 16107962572) (lf 16107962572)) (node (lf 1859763) (lf 122060555403356) (lf 1859763) (lf 1859763))) (node (node (lf 10671546503) (lf 125354929586206) (lf 10671546503) (lf 10671546503)) (node (lf 1466531) (lf 1135039060378615872) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 96766418878476) (lf 14832853203) (lf 14832853203)) (lf 139104664527037)) (node (node (lf 8117414157133615939724) (lf 138553498501216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33539064504349) (lf 846775145632071692) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101321377) (lf 8781496933888400261134) (lf 15101321377) (lf 15101321377)) (lf 3227913))) (node (node (node (lf 729663413244969092) (lf 3309929) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 8412526037914533249156) (lf 9371720700947792756776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9445602264933595545776) (lf 1153029268759904324) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9298240007368016167116) (lf 9445804910420125663264) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1171471) (lf 1008893187278503966) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 1135001672419442732) (lf 26941189316623) (lf 26941189316623)) (node (lf 1531287651155091524) (lf 8781442887394336833544) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 16980549845) (lf 8191345257408394657840) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416458905) (lf 105564659515436) (lf 12416458905) (lf 12416458905)) (node (lf 1564857) (lf 8412724220483030745172) (lf 1564857) (lf 1564857)) (node (lf 68725718556701) (lf 8117450174931155845132) (lf 68725718556701) (lf 68725718556701)) (lf 141304358887615)) (node (node (lf 105014166282383) (lf 8412426952121298173980) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472891) (lf 846775145766289422) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504007331) (lf 8117306067439661121562) (lf 15504007331) (lf 15504007331)) (lf 3375385))) (node (node (node (lf 1613957) (lf 3506547) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 954855485617012776) (lf 1384489) (lf 1384489)) (node (lf 15503908999) (lf 5682236760618164142088) (lf 15503908999) (lf 15503908999)) (node (lf 140203907735783) (lf 8117414159328276348964) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1728659) (lf 1026938372113596502) (lf 1728659) (lf 1728659)) (node (lf 1071961176731410574) (lf 1116988373153153070) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1540295950055694418) (lf 9445732839631948070920) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 17249018041) (lf 8781650085962545086532) (lf 17249018041) (lf 17249018041))) (node (node (lf 8043618171440365453450) (lf 139649654702126) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362543129) (lf 9298194966416557129828) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 7231817309306648477710) (lf 69825498701911) (lf 69825498701911)) (lf 70926889394241)) (node (node (lf 18144022470681) (lf 9150359765465805717532) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808194401632412) (lf 16577200160) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307497435301) (lf 8117414153830718210074) (lf 130307497435301) (lf 130307497435301)) (lf 3211569))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 828759099802173604) (lf 9150611973642008690728) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925259) (lf 8191047997842755108872) (lf 1925259) (lf 1925259)) (node (lf 17248952497) (lf 120958090969136) (lf 17248952497) (lf 17248952497))) (node (node (lf 14295670917) (lf 92369446043676) (lf 14295670917) (lf 14295670917)) (node (lf 106114751766697) (lf 9298185936127558189114) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101239449) (lf 9445426597056309575692) (lf 15101239449) (lf 15101239449)) (lf 70926889607261)) (node (node (lf 10537361549) (lf 138551351017536) (lf 10537361549) (lf 10537361549)) (node (lf 67624059232283) (lf 806234502379896840) (lf 67624059232283) (lf 67624059232283)) (node (lf 1144037465621479638) (lf 8707601871202370748430) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304224555201)) (node (node (lf 123708011454623) (lf 1035913683047874588) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 12013928496) (lf 12819325087) (lf 12819325087)) (node (lf 8121016361) (lf 7231862355198526914592) (lf 8121016361) (lf 8121016361)) (lf 3408193)))) (node (node (node (node (lf 548883) (lf 3490135) (lf 548883) (lf 548883)) (node (lf 88255274414894044227608580) (lf 9298185920734395400222) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197744801) (lf 1062952874139287612) (lf 141300197744801) (lf 141300197744801)) (node (lf 1639378441399517228) (lf 8707709967489032486944) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1171595) (lf 16912572540) (lf 1171595) (lf 1171595)) (node (lf 130304812916909) (lf 7822257251347178405932) (lf 130304812916909) (lf 130304812916909)) (node (lf 1966304) (lf 96766150443016) (lf 1966304) (lf 1966304)) (node (lf 8121131093) (lf 129757271130206) (lf 8121131093) (lf 8121131093))) (node (node (lf 1261038684137005078) (lf 95668786282536) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 11363716797751741530148) (lf 1135023662652096584) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16846151899) (lf 122055186694156) (lf 16846151899) (lf 16846151899)) (lf 9445872513900345000124)) (node (node (lf 18144022421519) (lf 138553766936676) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860061) (lf 1112510063635562508) (lf 68723570860061) (lf 68723570860061)) (node (lf 17248821469) (lf 9445615749340171108366) (lf 17248821469) (lf 17248821469)) (lf 3195149))) (node (node (node (lf 4630585349) (lf 3260781) (lf 4630585349) (lf 4630585349)) (node (lf 3154452519) (lf 8412499016312405999656) (lf 3154452519) (lf 3154452519)) (node (lf 9445602263833815416992) (lf 1153043562411065438) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9298226494919463764140) (lf 120957285662756) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961593105864873598986) (lf 131952670761000) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 61026184060943) (lf 9371900847131911159852) (lf 61026184060943) (lf 61026184060943)) (node (lf 121510330785989) (lf 8781496930589865377800) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443416757) (lf 8781650074967428808752) (lf 16443416757) (lf 16443416757))) (node (node (lf 50029859676187) (lf 123156845821996) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564851) (lf 1135039061720793172) (lf 1564851) (lf 1564851)) (node (lf 12839492372788973043740) (lf 9445615748240659480588) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445881521099733975230)) (node (node (lf 105014032031887) (lf 8412471988117571960860) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138605) (lf 999897533097164814) (lf 106115557138605) (lf 106115557138605)) (node (lf 6778806341) (lf 96767358402586) (lf 6778806341) (lf 6778806341)) (lf 3277083))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1543577607) (lf 1543577607)) (node (lf 3288670245) (lf 131952670212136) (lf 3288670245) (lf 3288670245)) (node (lf 15436791942) (lf 6493893499862860808200) (lf 15436791942) (lf 15436791942)) (node (lf 140203773452463) (lf 8707745998485074772004) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12147957907) (lf 1144031962425442390) (lf 12147957907) (lf 12147957907)) (node (lf 26941189365801) (lf 9150611976940543574062) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967038163) (lf 78074720927756) (lf 14967038163) (lf 14967038163)) (node (lf 8523833403) (lf 8707863122861712195676) (lf 8523833403) (lf 8523833403))) (node (node (lf 33537319477275) (lf 136351522422836) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526453) (lf 9298276031209849946212) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 87970459942926) (lf 69825364418591) (lf 69825364418591)) (lf 14167680482238152835136)) (node (node (lf 53328528793625) (lf 1080959578549895196) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592287) (lf 999897534305124384) (lf 4362592287) (lf 4362592287)) (node (lf 1062975421309026468) (lf 8191237158922709663770) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3391797))) (node (node (node (lf 9740205143286557491204) (lf 3309953) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 828759099802157192) (lf 9150620980841263448104) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1941709) (lf 87970057289736) (lf 1941709) (lf 1941709)) (node (lf 2023669) (lf 140749300564016) (lf 2023669) (lf 2023669))) (node (node (lf 954862087250788484) (lf 117658213859356) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 864788446912544936) (lf 1135039059975962682) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123159665344664) (lf 7231844329804901122060) (lf 123159665344664) (lf 123159665344664)) (lf 70926889361469)) (node (node (lf 121506572230797) (lf 15435874376) (lf 121506572230797) (lf 121506572230797)) (node (lf 105016045559963) (lf 1112485874110955528) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144036915530088606) (lf 120955809267726) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 9482770506747171700960)) (node (node (lf 1008894837821505688) (lf 8412670146501176623132) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325151) (lf 13154803780) (lf 17114325151) (lf 17114325151)) (node (lf 6778593321) (lf 96767761055776) (lf 6778593321) (lf 6778593321)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3293533) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 7084324435803647606824) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557105825) (lf 1112510067393658948) (lf 106115557105825) (lf 106115557105825)) (node (lf 139104396091627) (lf 8707745996286051516448) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1206988890263601156) (lf 85771235688476) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130303739076749) (lf 8412580083304722071596) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 122054918258696) (lf 14698586323) (lf 14698586323)) (node (lf 8389566517) (lf 140753327095916) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253527) (lf 125355600674856) (lf 1253527) (lf 1253527)) (node (lf 12685058213) (lf 1117018059967332424) (lf 12685058213) (lf 12685058213)) (node (lf 9224371956933029675162) (lf 7231916387398939181068) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2089087)) (node (node (lf 34636696870927) (lf 16644964472) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738221912093) (lf 1071955127001006092) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345474209) (lf 87971265249306) (lf 141302345474209) (lf 141302345474209)) (lf 3326221))) (node (node (node (lf 9463472261) (lf 3211631) (lf 9463472261) (lf 9463472261)) (node (lf 11342766215) (lf 837761894499958824) (lf 11342766215) (lf 11342766215)) (node (lf 55531042054213) (lf 76974940848136) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438291503) (lf 140748495257636) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95668115988618) (lf 1144016569262653498) (lf 95668115988618) (lf 95668115988618)) (node (lf 105015240155279) (lf 8486529189186280128556) (lf 105015240155279) (lf 105015240155279)) (node (lf 1810645) (lf 8781532959386884407304) (lf 1810645) (lf 1810645)) (node (lf 974935) (lf 9445615774628938547260) (lf 974935) (lf 974935))) (node (node (lf 87421711769747) (lf 138550008840236) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564823) (lf 9150612004428334268512) (lf 1564823) (lf 1564823)) (node (lf 139103053717661) (lf 9445723834631716569100) (lf 139103053717661) (lf 139103053717661)) (lf 70927023841401)) (node (node (lf 122608365592719) (lf 9297915703657241051164) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472877) (lf 12013748250) (lf 139101174472877) (lf 139101174472877)) (node (lf 7852564549) (lf 122056126218266) (lf 7852564549) (lf 7852564549)) (lf 3211553))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824421) (lf 1080980470076440616) (lf 97318121824421) (lf 97318121824421)) (node (lf 745539) (lf 8190993954647226564616) (lf 745539) (lf 745539)) (node (lf 141303419363565) (lf 8781641061171104284708) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10537345157) (lf 1144037459110920259) (lf 10537345157) (lf 10537345157)) (node (lf 1369121227842879528) (lf 9297996781644673400884) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1761431) (lf 84671790792716) (lf 1761431) (lf 1761431)) (node (lf 16980598971) (lf 9445804944504986124382) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569883) (lf 16107651130) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526441) (lf 1135039062928752742) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664121374) (lf 8781370833098833657870) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358969537)) (node (node (lf 10625756950164884652056) (lf 837755297430192156) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523341883) (lf 12013830180) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 8191345245313766752282) (lf 1892455) (lf 1892455)) (lf 3506487))) (node (node (node (lf 92919001325703) (lf 11275427880) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926672416805) (lf 1135039058768003112) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758931085) (lf 8117288043145546956808) (lf 13758931085) (lf 13758931085)) (node (lf 2007219) (lf 129754989428796) (lf 2007219) (lf 2007219))) (node (node (lf 2080579607) (lf 136349911810076) (lf 2080579607) (lf 2080579607)) (node (lf 1080969475564880040) (lf 8265105220901695832128) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6376104027) (lf 9445453618654073847820) (lf 6376104027) (lf 6376104027)) (lf 141304224768189)) (node (node (lf 14832378013) (lf 17046683720) (lf 14832378013) (lf 14832378013)) (node (lf 1126003273486450842) (lf 1062947927477813256) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010329633) (lf 140747018862606) (lf 70925010329633) (lf 70925010329633)) (lf 9482761497348356702400)) (node (node (lf 1335331) (lf 9150611967044938924060) (lf 1335331) (lf 1335331)) (node (lf 35738222010417) (lf 16577708126) (lf 35738222010417) (lf 35738222010417)) (node (lf 1621361843396739112) (lf 122056528871456) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3277151) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 8486276985408123666472) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197695665) (lf 1062957276212330564) (lf 141300197695665) (lf 141300197695665)) (node (lf 139104396091621) (lf 8707854082677108604960) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918820095354028164) (lf 1134992877333479452) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1062946280693858444) (lf 963864884029227052) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 7231916385199915925512) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 8117450194722365145136) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416393353) (lf 138549740404776) (lf 12416393353) (lf 12416393353)) (node (lf 9002857885867424759972) (lf 138554572243016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725718605853) (lf 8781442889593360089100) (lf 68725718605853) (lf 68725718605853)) (lf 115457101795695841518534718)) (node (node (lf 88521357615247) (lf 139654620758136) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570745373) (lf 9529876494) (lf 68723570745373) (lf 68723570745373)) (node (lf 17248821409) (lf 8707583863400931000346) (lf 17248821409) (lf 17248821409)) (lf 3260687))) (node (node (node (lf 1155205) (lf 3342703) (lf 1155205) (lf 1155205)) (node (lf 11745419399) (lf 9297996775047603634216) (lf 11745419399) (lf 11745419399)) (node (lf 116561924366468) (lf 8117197971152999383048) (lf 116561924366468) (lf 116561924366468)) (node (lf 13503516619794991923246) (lf 8191147092427720228900) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5570256915) (lf 117657073008712) (lf 5570256915) (lf 5570256915)) (node (lf 131404458745999) (lf 9372062976718496792620) (lf 131404458745999) (lf 131404458745999)) (node (lf 134705007206597) (lf 8781641045777941495816) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023639) (lf 8707854102468317904964) (lf 2023639) (lf 2023639))) (node (node (lf 102815008776339) (lf 123156980039726) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023575) (lf 9372063005305799114848) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811278492) (lf 9445795892225754628108) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023808577)) (node (node (lf 8191210140627843104910) (lf 774704902646890524) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100905906333) (lf 1112518860668239898) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307497681061) (lf 8117360110635189665818) (lf 130307497681061) (lf 130307497681061)) (lf 3227941))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 97318121808009) (lf 9298167911833444024360) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925325) (lf 5903651732698609958920) (lf 1925325) (lf 1925325)) (node (lf 16175194289) (lf 8781713118765142343716) (lf 16175194289) (lf 16175194289))) (node (node (lf 14295670937) (lf 92369177608216) (lf 14295670937) (lf 14295670937)) (node (lf 132503030849709) (lf 1116994970222919738) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950551) (lf 8117261023746805940236) (lf 16711950551) (lf 16711950551)) (lf 16846250171)) (node (node (lf 51131384569869) (lf 123158187999296) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622825) (lf 806221308240166920) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862815) (lf 6936714440123032567822) (lf 140202833862815) (lf 140202833862815)) (lf 141304224751857)) (node (node (lf 88521357631641) (lf 9150449837458353291292) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575599) (lf 1062939679261089828) (lf 12953575599) (lf 12953575599)) (node (lf 8121016421) (lf 9445795899922336022554) (lf 8121016421) (lf 8121016421)) (lf 3440955))) (node (node (node (lf 92368171745412) (lf 12483387450) (lf 92368171745412) (lf 92368171745412)) (node (lf 33538124849165) (lf 9372080988917983051816) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449862223) (lf 90169080578056) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 122058944790596) (lf 2056419) (lf 2056419))) (node (node (lf 10268893331) (lf 95668115193886) (lf 10268893331) (lf 10268893331)) (node (lf 417827) (lf 9371954901322555981888) (lf 417827) (lf 417827)) (node (lf 6376087579) (lf 7231862344203410636812) (lf 6376087579) (lf 6376087579)) (lf 141304224653533)) (node (node (lf 12684861581) (lf 123159664394326) (lf 12684861581) (lf 12684861581)) (node (lf 35738222026797) (lf 1112477078286237708) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345490653) (lf 8707655914397899292686) (lf 141302345490653) (lf 141302345490653)) (lf 3318163)) (node (node (lf 15235063971) (lf 1117024659453181980) (lf 15235063971) (lf 15235063971)) (node (lf 35737953509409) (lf 15973376110) (lf 35737953509409) (lf 35737953509409)) (node (lf 15906726115) (lf 7231916398394055458848) (lf 15906726115) (lf 15906726115)) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p25230 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x100c4478585002a39ba00dc1c90806006c737857f0eb2005445e47599cde100c23287591efa15bc27088768eb30054454457f803639bc0e484650ad63df445388a30e8222aa00dc1c908ca006c2b58f468037220443b873508060714048808d1e8e21d400d888f0afe0f3c0c383ad0ec2036c06c837b10fe2234442887d06921a3c76d87538f9e0c320e4c88b08060714048808f1ee21d4c3ac88bd11a207440e48f4f11513dc67378403002a223a201c4031ee1135635086c8837f1194048808f0ad6159c26a81be9ebb0f8c3ad842c8047119401183e30acd3d1e0e28091011e06ec7bf487188ca1184439853f1e89100e20188811f063df47c08f5d038a11947c2842d07c615bc7c38871085621cc26c8f4690e3071c4384f879eba11947c18f7d1f0207147c2842d07c613842b74f859f0239bc1ab83609f073d7443a4f8188063e044404f45812202347a28cd902b636fa7c0c76d11150db617e812d06d93dee17e836c9ebb0714048808f037616140e28403112222027adc32b064e06e2448c091011e3d72201c1c51ef639bc39d84031eb62242201c40310e93dee20181c50122023c43a858503753d160a681511a312186431886088073dec1f881c5012202340c483cf1e8a1cd443b801b030e0dec06c80db10fa22141a1869b061a1f3c2014f459cde1d140c48f4510ed3dee2bd8f7b1eff21d47bec091011e3df46e0818b1af93df6048808f031a064c6a24f7b838a02440478f5b037615fc737873b11213de627f819902613dde44180968fdb21543f64f5d87c210b419581b891b33bac3c648939126025245dc4b70a75224e21c88838f2e1f943fa487790ea073443847db824201f23e8c8630fb5072646881d5112500564418f710b1a005200dc873039221d200ac3611ed222347bb8f71004200543e884e1003607a4075401b9ee21f442708f771eba3ddc00a8461087e222c00d8ef91175006e7b88f7711161cfc46c8587003621dc7af48bb8bd622ea62fc15518bd236600a8461087e3be42f588d89eef3dc426c87d09eeb008400a811d01d53dce270844a91671ae44594f7188c212227b7c4bb087d3db6254868a9ed71a9430f870a8d031a043874f698d720d7c459465387da194a7a9c6a51ea53d9e19a832704d91b2635c835f0d913d9635c86c89ec7134c2b44f6188c2005426e843e861b0bec1864f5f8d761b4439541c9839222027a5c67f0b9514d642d880483d314d40f48091011a3d2a7aec091011a008400a80eb01de0ef40c348778c8e11321b0c36110ee17c44414f5b8122023c2af81ba9eb333ac686815119ad3d5e3118710909b213c4264f558d4a1c3a463c091060a231a7a9c61f0e193d4635d83e30e593d3e08083ef037106fe1f081b8837706ec19b81be9e9b1e3c7a4c8550f6d3be6352861f0b963bde33f870a919b1aa438748cb8b1a14ea464c5a10b95231e1ee837286c30d8444648bf8d721a8c1aa86c89173216c3d448418f4e043a3c0c781108219b23f3c329064e1cb433f85dc86c30d8426287d18036112a3e7c7e710b61f3a1a2c6dd0e5d0c3e1a282fb04a2092c77c830e8d3f1e043e8832286c3006c1b084df08950d8635c869f0d920d6c193887706c2136c45c88c5117e1d1c3a088cd1196233c368872d0c8e17a446443618d720d84364469f8d46005435080210d3e138c077469f8d3e1a7433886b910ee231c4668ef7118a1d1c39c88b91196233c1f185e30e5a191c4644ef78d421a8c00a802109d603ba1b0c021002a0d541b080ee916f043c1918ef70f4d22ce34e86c89143024445088ab11663d2445b4f4b8772061a7a4c12d071636c207fc6830681008e2328091011e008c00d80150ad203fc0f281b89e8f008400a83b101dd3d16275888c858f0c141634f4386060c7a7a0c12101013cfe7148e6b0506341a79ec2851cc53b96366836b85fa0daa163c6dd1dc90b161628335058d3cee2c8811d1e7305dc0fa47158a16050a388c7150ce21c421bbc3050dae0dda79bc30506e5175635387128b9f1af411e85a70bb910be2e786730ba910ae217832708552c165828b590e762d6a355c6ab0b953cd61ae826c9e6701043df417382e63cc6046803f013d3cbe20f840d06813cb6269844a904f3c342d985f58fe617d43bfc77f104d3cae046829708fa01040504f29905a1fbe42487ee9e4f0cd421344cd8d6e1332792c47b007e060404f4ee380863b8a3e1c3230f86213c3ea4f23811a010c23b80a09e4316cc5a5426f85120282134c269065209ba07fc10101fe15a478fc465004d3c7604780b49e3709042d085dc9e3300c413a8f17812e3c5616b8f138f1e21543e34f1188e20234030844b004e122404f80b50166041409b83eb0aba078c0de47bf811a1efa787c25305ad3c3621885b3005e10ea3bec0970f221df43f7843a9e1716cc3064f098f263c1e41d88149e0b00b412880709e0717f42344f018cca12323e0c8210f813bfe32c85fd0c553bf615780ac9df714442344097810e025a056c08901593be619187cd1def218c3e84ef584be01fa779c46f1de319642454eef8f1a3bb642987989dd7214c3d54ee9906220843ca47bf88e2028206bc8490f7d033606680d7004d3b9e35e823906813b961f483789dc711dc2204ee196aa178c53a4edf8bc22c7276ec2390bb93b6e1a1837d0805) (q (ReplayFast.packedGroup 6 0x1340554edb84fa3e12442c11302360d02437c04d015921b606280ea90c71b741f48374904b0664412885b800e02aa42cc5fb055e190242ac25b04c60d02429c0610165213e20e8fb690930c147e545f5886217d2423c087110921162288f708efb00cc3be484388623eaa413c451104d20ee2188ff6906b05747e1482581163de23f3c6bb0fcd09be046826e887310c421c443d886210f221dc4310875131e35b84c689931adc26446c38d621b0a265c6b709951c76359871c8e3f1acc38f471b8d661c6a09ac08b026904ce04581329043177c76f4131811604c2057c089015d02a604480a8815702240554807879a3b6a04ac0870129026604380988137021c04d47e9860a3e623f0c7e90fc11f5e42787d68f4b213c3d247e5909e201a3d8c7e50f611e8e3f287a28fab21543ea47bd90aa1ef2407c825101d202641288089037216c42141fb90b607ea400c85b10b11f7642d87dc8183218c06047fd904221ba3f1c8210fc51fee41d886c8023212400847bb90a61eea3bcc8530ef11fe642988348fef214c40d466d908e19b23ebc8450cd91256400849488b71fec22d47d58ff2116a3e9c7fd08b51eee3fb845a86471f5c19147a58faa0c8a3bdc7d3064507ee3dd81fa81831e9406040118ef600423bcc77900213fce21884510b6600bc7f94f7f82c6027c22e8142807b00f4220472f811a1cba38ac0910e293c6e35e8f1a828b02440a24141812205020a3c091028d052604881489e1b114478640b9811e02e2395c6bb0e550de618283788e671aec399472d8d761cb20a1c0910285028e04680a2814b0234052409d811a0272398c6bb0e613b7635e8edc8bbb1af42ee4201860e0802059c08f0165028604680a0813f023404f467d8cfa3dfa7b4c75f1ed10d8639a83609e4b023479248399072207e41d881ea007016c08c803900f940061a0811b062a03a27ffc7ed0f09141e28485069ffb0acc1a0483d904220f27fdc4b308893fe638c8640898300f42604ff780660a0c2dd877c9feb02243c2879b00de02ac085818903dd016602b805906813fce21d8ff19e5218323c5c7e50f1502161418e2a8107020c00980849fdf11cc2598049087d3fb62368593091908ae379852c844708ac00c8222816b023c02f82bd01693fae0d683408a0f141c3454fd98f6a07623ecc3230fd21f627cdc7731f361dd23d6c8550f593d2601280ee90273d244094e0b88d610fa676c08f0a2206c47ec4cdb9c1633b466d81511a45382e705814d02b6371a705ce0b02aa36627f4c27d1a113f9e12980729fcb1e143c7c8550f1d3f8e20086eb12cd3f8613e8e769fbf01242204eb79d661bac75b4815902a20ec3f84fdd8a0a14ea7edc35703e93f660a1801d01653f5e36d831e9fab1bcc3074fd38056094c04b8f1305b91eae01587aa9fa329ec52f873d14fd3f3e78982d89f9b015401c807a9f973e6429f4fbd87c23ef40e04d9d9b3a05640a7815d19bd36766ce815f02ae334a6ceccf102a636727e4c6f312cd3f1e238848c9f8b25a44af873d12c93f0e22986ef1f8315e42964fbf8af22bf27dec32b08493eee1fc82d89f7304740f74fb7824e07ca3e5c7e50f953ed60098fac917715ec45d4843908619b27d9c03f02ce03140784fb182020fac0dc4faf803e08927d6c01f04413eae01985b30ef901d6023846b088901ce03a800100e53e460268f909f531e4c7d3c7b903b92036427880c9f4b08d41614375860a0dd27c7c7251f1d1e1e28287868c071814301868a816f023c05b4fa387f20762418c0331062025a45cc227062a0d02402c8b9100920c63ca882110623c2a7d0c09108d13e7e08580ea9f3b11b42ca84889f371a743894f998dae0dd27cbc5730a591e5e3f287969f2b015478e47b990761ee27c9c85510253e4612980709f1f16142b54f87811a3e1a7c6c15d0a593e2e04880c50e293e260478f8780aa02ca7c2c02b012d3e0e22a88bc8adf1afc35d856e9f031afc35d85669eff0cc434385dc9efb1aec36387e69ee300bc2dc82510beb17d421d47ab812a1e343c7885310aa1eac3c28131000e01c27a7c46101653d1e01580708f5f20ec3d746fd80c2112a37bc6f70dfa1a2a78cc24f1e313d1636384f09e2f09f445ec88d012d22a614382ee91471bcc142815f0c1e3ba404c48938c1e224643e8816881f103c2108340911f0c241838026911b3ba43074209849a0822445c27d110d1dc637283f10ee1221e01582531e2d1f2641087c8910b00cc4494881808e130623984c1087d21fe0d281a7068121f641088308e5f11dc052464588c615a21b9c64508d10d1635d83e906890c7e35d872e84270c141d4831f06e601141098877818a009a43ac35f04d907a618281e890e3197424647998f32214c3c1482b823a07d23ffc32b064e070a3c3c5810a7d100e3ff845a83d30f9c1b9401b88c2006c24441c98f2201c40dfc8490f0d006e2cd8def002b100c447801b002a07141dc81bf0855006e00d8015038a20ac0e481bf83d200540e28755037e3d1a415c87103d3100c447801b002a07143b381c9912221d200dcf7d003621cc0e58f450af6221a00dcf7d002a100c00d81c5037e223c1dc87550855006e00a840303d2223a00ac01b038a024404784650376072400a876189a6159a3acc79b0aff2154415401581220714047801b0376) (ReplayFast.packedGroup 6 0x3926019906a908b10c44224e39850a0a0c71c4b1396263a7413f8e40962709e413a8e4894eb013405448018d962c4c37a880110c9293e53a8a4ea2c7094c1278c8aa2c3179c4fd4ae98bce2ba28afc0331eee10e28aec6bd0d7619428adc04d00e145660a98098a2af018c2265155808a03a28a9c0c301d140a601790288efb10c43be4bdb8b6616d45ed50db808a03b4075830321b529d68a98a750bde2d2a8a9c5f10bd62992527ca4f162a17b458e5013809a404c3c6515184fa183a8a7c1890ad1106e0ba841b03e1216e42d8130a29b3c24295454389b6112a29ec53d08ba150a8a5c3eb05854526238809ea28f053413e8098a28b11c424541298066440203ec07d00fe08d40945143806e18c28a0c7190aad06160c2828d014520fe3cb883e911b223404d513f8b3a106c0fa513d833e02ca89dc19f1f1144e623e8f30a26f0c4c074513582aa42c601980948e2b004c00e850b02de051c38a80a50a7e0f9c1d587e88c6311f485846298c52117c31851338c9244c612085dc828b14440a246d5804e223c11d83408da71b4c36a8468a25f0f6c38d512d8026007c114512b857e44a60d380b6a1df00c42da90eea24f11b42ca848c9ef71b3c7bd4b1b8d2a149c37a4b1780c23c72589c6cb0e35294602d844b09c201f21b9c3730e5900f6235803c949b2c4c5288a4d0bbe292a589cb170bda179c5894b179636178c58b51258bfa18b2891c6d1063d4486009844ca23f11bc2434f9789ee3e5a86ec089033213fc86e80aaa23b1414234511b806244661418096a22f000404a5115893a4162889c53b0a8613d437291118f7620a4307426f808209ba322c6450ace0fbc39650b3a1663e62887c1a903e54436231862aa217118c29d5109807e06040525107895212d482c51058a22059c7cc5103805644060ad80948f07404c3c150ff82aa13f429550fd88b63c1c29450fb82c2068c7cc50578c6218ac3699056a1f30a0c73b401180221e4225fc1a9016512be30085ff097e12bc34550f7831602aa87ac5050acd43ce21181f4a1e315fc30650ef8c1a43b67748096a1d713f43ea50e985ae02bc873ceed0f8943963e482dca1c712040c980aea1c314440e041d3905a20cc0df80d70f96083416e800903a601b286fc5fd0ca943763d18402a18f1ab486350db81860d027e1cfc30fa54236152908ca1b3042c07750d784ee17ec86790a2a1ab094c41350d38f1601c20dac1b5016543462d0868aa19f21f43e950cd806a16ec21e50cb8f361fb478650c9805e10e4037849f1f3d22ee28281811175431e10e8f42a18b06dc7c350c38aa6131422550c1855e02ba85fc05b1e593bf62418efca17b0cec16150bb8b4a113a85cc7f7102142de29f853b0d4e1b4c34543e98dba0fa439650b588a201ba859c3e7028d42c614880a0a15f0194856c5dd089142ae28a85130b8716f42e1868aa153409483b87a31031429e31f883d0f41169e0c58ede840308f42d38200a14716ec83d485580aa3ff442a90a2a14b1e5c04d50a3823e3f3283dc5fb0c1904a6094907aa06f409c81b50a189fe427e23f87ba9ffb02cc7fe8f1ca13b417404d44b18962416284dc1b5036e0d027fec3eb1ff9426601d80551de940962ba9024a12f05ac84ac0c5028d424e23481470dbe0dd2848c5050a71423e3c2878f1ef142360c480b8a1171e443f78f0ca11308540135087824607f41a04feb831a13fc098480989ae0d02336c05d00be0d02281c1af1fd51406280850309462024336480ba0b211a2264c4910992128c29a880aa10b0a2c11247af89fa062c3d78130a107007c11341178246045c1a05081808a3d0a83fc189015541f63dc879e9e8300e47a0486d82d621b283dc115068141e60328340a0ef12040c980aa899f133c24e507581563bbc04a44c388f21c142618540a0e7024477d507187ce1fa2837c04d00dd41b601985b320d7417404a50698ae614a2833c037013d419623e829700820292831c275012d1abe07486af01d541860d48f88a0bf00cc13a85b9012e4176441843aa0b71e6c3c78096a0b3180482bc5ff0d1541562f589b4a0a711d4234505189a21272827c48110dd41361238070a09711447ff40f388ea03ca824d0070f3201b2823c26912294116012822481e7171c7ef40ed81e6005c0765043883a049e09381f49fff00ac128901d1ffe3d1a37cc4790b8a16fc37c50418a261a2a81fc19f200940f60228225004a03aa37cc5070a7e14ec37c8f6ca0770f943f4503982aa04ca81bc441087e11a42de85c3092e143c34550358b7210ea819c0490b8e1112818c7770eea1b44399502f87d21b74399502d8b421772815c0b300ba0d02803c483200d40a6129845100e23ffc21c50278c0217fc25584b90d15409627b852aa0471fd4810c7970129407e3c68094a03b16e4228843aa0371a9c387501980820a2404e501780b601f280ac105020e009a809ceed01551ebe3d7879f015540463758612a01f016c013500d8dd6183a805c4d308914026092808280b3016403d4f0f8f923c3a803c04d1df940160b08f98a0030adc1ba4ffb89ee100a7fbc1fd004d21a63f088688b93058443645c18b8217243454fcb808a40027e1c83d0c7d3eae01d8faa9f6f175c38b863a9f57097c03d4f99818a050a7bcc02b012911ce23980471ff53dc615d8f1c9dbf))) (q (ReplayFast.packedGroup 6 0x437624090dc8f5f05443d748d982aa236238ac481235d0e4e23d871487030e4c1c050ef850643ba451c087114508260168208a2ff05448e04899829622628b5c58322fd456614291589e7b0dec8b54e3984fa38e2180c27d1e790216142808485ff199c7f640c1860203020fdc2ff03f512562198494814311f405046cb88d6122a1e8c3d10d9523461eb88d0830b11ec0c251e988e2028a7bdc3d71ef5133e28684ce917711ec45d4f6f808e3dba7f8cff10875442623d9108a3130ecc8f4447780864622222c47708890e5e2ee8039072d48de4cf89690e8a268244fc479113d48d628584689deb016c77a523382020702918c58b1e0148be3849220a45b13dc2a9522b8c6a155a7dcc59b1f7148a62b9914097bf16cc2dc8bdea26f048c89b41a182c2068470683dd03e1489e20981f480230c0417f8033002242c2329c6530ca148962d08edca447221489b45818b0214ea8ddc04523753e2e218884684df11dc137472f80861cba17dc16b1f15082617f82fb0411428e13b90a2a443142c0b8854082cb05941b781a10281028614c80a0909311b42be8848a43f11b48cd521d88de486e332848a9deb00ec77a52198cbe47c290bcf8922963e5290ac7ed106d484e14e8f229e0311bc78052119dde45b28c1c53d0a76142438686a92305483e0678026a41b013483b520b89ee14b2904c16b2191481e228920584fa210a901c45124053e462288f90a407094c8698f0c9e2311c40508061162e3c44429848b089a08ec1f582df0c920b0a900c04b21913ede269900b1f6e15b28ffc65f0915400628a80b72002383287dc51121f547f627b852ea06f40dc21f51fb8902430a819c475206547e602184b32311470e0c984810aea13dc8e151f7818a05228fac4d309dd47ce24080aaa1a7434c3fa51f18b36123a84fc4f7213d47be02a8f709fef09d404d407d80aa3e2403e8f9490d30f5c367836b10d21c6a706c0c5028136660328ff68c9b193423446f59b32066470646998d9a1bd2186c69906193676048808d19b7367466d51ed909a1b0a8f5c59b09191a5e34b830ca3d30d3c87cc6a91e8538ae71590f91a113ec6048808f1f61478e12f82a28e3b0fb439846cb8e761b2c38e51b787ca0de288cc3bb0e21404e8098f7881530544054464189061902847c0332232220c8664f7f87da448a46cc4fd236e236404c4f4f8e0614fa468c6cf0e392306015804d211e01c207cc0f911811a8e1aa86a31e85230607b91e308a602aa44cc89911a2149c46048c38cc61c04316489f8e1218b244cc8990a46149446148999132148444f48a58a8e152c4524163833e058c7bf809f003a3d3a03ec3eb00f91f6e01c87da9e270b7478980989073190c41c8550a387470c2a948238f46208a1dac3b50855439e05790e705b1479e0ad8098a0c700c483151e5829a02528f1c0bd01ee04c28c0c04f23014786027806ca3bf135c2ed8340a3bb059c79851dba00e0abc8ec516d890245b28ecd0e705ad474e02091d282e711c40b951d780820a4c05051d5835e031484951d3852602928e8c59b0911473e2c58488a39b177c48e46418c8202b287ac4d321e901fe02d807ea397042c0ee418f85762c5a029c053031e02aa8e4c12101053ebe0098fae8c831e8441e8640a38f007c2e7844ca38b016c22651c390461e8c05551c189fa062c09951bf806e1efa0ced1a509a6160c22e84490ad2159c76e83ef0cfe1cb2054c18b03b21edc3da87ad1dda02bc0548453000e04c2064c0c9033a050a8dec15d1f4546ee18b8220a37305a467651b782aa04c28dacf09013146ce2e285bf0d15443622e910ca3631bcc2fd888ca35f064c3c1419183223b7a8d6c0610bb211327efc46b1fbd46ae112822303fe0c6434551a988fa0a6405151a788e209ba8d2c5830911294601b8a512329468e27e8151026146860ae857509ee08aa861c4f70fee3bb42ba90770326012c861519f88da16342434fff88a201347ff519d88f2118c30b8540a3371634244519984fa025a7c1c27d1f05205678685b3233114a621c88150a5146663f9887d0c15465e2cc848ea32b11c4244519382b6408629690211031464623785890cc2121a8c7c1a910a545360308f2c8823104412e82f88cd7056c253d14d01311286253866b094146362908695094d462e2389066a0f3018c83c508181da03143518355210203aa8c4c477087d461e412878ca30b054c4124445808611128c1c11d01d94606028869e9e9301147a48228a2ff134c27650b5809a42d28bec14d216110a61ac8428a2f723dc47985ed11cd45e63f38566a107004c84151778f221fbc80ec035203945d602280ef22e70094113517183163b7c2298130a2df0dfc4a5516d83323b7a6b3c8eb11da10dc4794a9392d625e421b8982951b060c0764a898d1e1b0a299c5330d4e1c2a4dec55f13730fbc398439b873635842d98d66873716e42da8d8c872f08e403f4393872e0e6c1c58ad4870f0e4c1c089b906fa26f21c0c39307020e1c5444a87850a2a4a3c1c04d0f0601c24ddccd7050a36e21c9c9bb150e0e4c546516b84f23cf47354a9384fe38ca545d16b15362a2c1be8a92a2d745ac5468389151145ae1c18395150d45a60198096a2cf19242265165973a01345b3506b8e0614f274ec24f14c920967758eed0902209232bc6572249) (q (ReplayFast.packedGroup 6 0x449c38893211ce5016673d8a752646107420580330b6610ec3f9887d0fd601140438431025e079c6088c13195e046412f805883cf2cd43728ba4825f00cc2d9843b0fe621f43f687eb010e10c48368e79009a3bb42fd8483166a1eec7fa80ab0dd613d40f38595025e40146e34a75806616cc21d87f50f161fac3f9887d1cf610c49918eed010e29d479c8ba5262e32ba5d2c5fb09062cd43dd86eb09ea2e9477a8caa9e73181c3728711166a165479c8cae9e432d34138896d261e181c20b8175062e49841e086d71e42197c17a912705721c2c1bc86a724993c862d98271062e05d493086e5006610ec3f9887d166a1fd43c587eb1dda105c53a8c9b008a046412f8fad1f552d361428b4d1ad52e962ca846d0a7d2d36019896d0b6610ec3f9887d04e201149878607082e05d418b926107821b9436b8305166a35d45d2865f260e104417a912704ae0ae43858341110a030c3574b358bf6182a580c61316021b943a387450e762cd47908b4d0b1622fc1a283c4a64b1b9454b92610e8a22fc55c5323829641b253ac04d20de3d1c085824703da29d4177496d8b66181c21a842f12d94ae618b92b88033009400c80f0a5db164497653218dd6266298fc45d09154afe08e8177096e4afc3f44fcb818a3f2a95cd2b923754c761428d6aa6373e147f2906ea3630a1c8d85307882e4c1a98cc17503e94c5e12f9008a62b1ae435d8774a62719ec2e548318bf620c2876c03321d9477e3bb87730d8e1c9c83c844b23be1132988d0791e594c3e3339308a61b17ec7f95263850e498a308c83b1ab5147e04387f30fd61fd443e87bb0f2e184428f809aa6170a0c63f53098b3e123a79cc1191e714c1e14382f8a35f057c8d753058506356a53ac189054a29d2981c123097a13ca7b6c4b51ed94c06236859310e14bfe0ad8fc0a17b05347f5c18d25213f063758fc08d6b3fac0c690bc8d671acc35a863aa5fb142c0b8853ea5f700e403e5283862e4a0a945c16b25154246236857d2121480604d85ab20b918f600e920087a3178c1e8863c8aa711fc2a9520b8aea482a97cc1830a794bde0a9814d1c1d41ae0c1906a9e1717ec785450189fa14023f4c591096e14f21d3c3dd074e1fa297ac1770a794bce08e859102ee14f40f8918901d94b1e08e84b7258d4bc60ff802683b715dc20081daa5df0c0c0774feb829a3faa78acf1523314bb60be853ca5d716ac7a452e9869e0d02973c4b724951df62d5877ca5cb09d471952e380c24b8622692d3962e09048a54163a5a6058a96fc47f24b14b7623f925925654b6e25e831d01dd3f0e2fd8fc2a5b317ec31f52d79122184a96ac4c5031248b2969c01322794b46059801d01d20d3c0f652cf862a03b22b6c6bf0d7615b2966c27b0de6184a965c49f0a794b2627f87d5106d4b1e0bb80eaa58b04740ba831701d94b0e20781f0a5831ae427852bfa1f203b295ec3df05854aee2fd909ea57300948aa511184f61bcc88852b787c61cc295ac06f00e2042c1239174899f12b42674a8d896e2a32959c7eb1e19133e06384cea03b1e143f6901c8b5307fc2d452b1844e009407852af81e20094114509582ce425286cc31522e942f60eb80bb21b10cde19b90bca55b21f430952ab86060c1c1134e6d8bf639b2001c00323454aa62d98612a06b00d481a52a782fe02724c9c5e713254a9618183070cee1a1c2e58226a5470cd40de52a182d2051a94fc10106813eee13d8fbaa53b063494a529b8a060bea7f8c5fb1fe14a661f282c2a52f00941104a8d862e2a3294ac14f1f453f5613d8fd4a22317ec8885293a512184a86bc43121ad4a46200857703b14a3e062816901d54a3614991baa517142c2a04553831a13fc2a95289a5120b72449d1a10de6224a944c57f0f8d4a1e3ee877aa50b1c645845283818a05a48aa5259811649628fbc51123ed4a062dd82770c19452e429914b162d49fe1f08424a4fb059c706527b88020b7293cc15d0aea46844098fa2a12f142c84b52778af249d61fe81d8a4e7023c02a803b111d49c615b80b707c20bd2844c21f2111411600b9044a4df0974936c31504454136025904d1f5d42866fb8dfb2142365a935c1490612032c82c5269a3ee061a932c03302aa4994933cf090135499627e81550a59498e18b817524c3105c1e5525f88ba118c3164ffd80be3ff292ec06110a606947fe525b8d7a1afc030844ea33b11e4314919d0c5d220e04d888308714926092925d0105215627e84f718cd06d602e81b4823f11e4384924924b5045692e8b17056e0acc4298055011e00e408a8fcd111e047c42a92390d7a113a92ecb17056e214c8f7805504c61134225867d02123b9a92dc28f113d40960ad9024a4b313fc3dd4f49862e3d24111810b048e01ca920c25d2481495e27f818d0265495618183050791494e1848305028d0416082810122a936566f481551b2949460d880b2a3ab142c8ea524f8e1211bc0b8850b0b1a14fa925c0c502d2492a926c0c52497011418b80f0a0831454820524988c614fa923c61708d1491622e84630c5d475604782fb02d64752921c1a9016d49061888222a47f1ab47a1523d8ce219fc2e8523b80c248ec429502b90fe40aa91dc44f24731afc0848340a3830f0c09c83ca8f0f11e4384817d0f0d3fe623f8ff8822b04547e651b1862e088a8d7c2852361) (ReplayFast.packedGroup 6 0x36840398c9900e63ffc7194ff182ea3fc2840c4fd0a5d41c62c68f00a0c3016c22550578daa08fc1a050398b363c02165c32905950f660aa8824869713ec296408180b6020436484f285970c9c165422f8696013443780ab045e0f623d4c28f0c521c1c82b45818a0a05dc2c047a78066057c93385008a6b05d420b81f48a031bbc7cb43698b0e47d20cbc4630a81030624987a70f521a7c06087810a6a065c28083692072128a45bc5831ec50f6607b83d9116d3f762be8fdca07b05346ec500982c203a215cc7ed05713fc620b812e9f9705546cb4f499c3e05546cf4f398316468a790c121250520c60198831048e456a71ac70908f218ba62fcc5f18ed36860398d729a93120c27f81992281300638c855092db1c248ce407380e63bd44b6484387c6195215cc43b087216ac24f903c856b0ad415c483b86124bba308c287006610d43be91b1029648022b6c1691f311476181830704410bbe333919685730ae41a0407380e6210a0e3c43b087216ac24f851c80e70bbc01985b308761fd43cb8073038e04a464a41c7850a01cc64882ef038e01cc836814d25ce318228ec045050e0c5c0c192ae85df01cc0f341c790864c2c039c607006610d478687f50f2e1e2c039896d038e440c8368843029605640a682710a3a02dc78e8013003e012c02f805d209a3d1c12382ef04420f8443f86ad262514761388607086a0aec159851d180236ec5ff8e8b1cf21df412e929a8a3b09c478687f310fa16cc3038435166a1b9428e8db11ce611b48ea451d856e0acc15d92550a3a262c2088f1b24751476171877c838f3c34039896d038e00cc2b687f50f2e026c02c86111e3a017c05b8bc5178e37ec32f919f1bea05540af8d971be2147412e85028c2315b430841c780b209c414281c70c223c7402f805d178a2f1c6f88dfb0cbe104493883408c230aec6fd41c7850a09c478687eb0fe621f42d98059010e10c459a8b170bf618cc1598bc5178e37c442981c70822140c84d90a0838f199c6fe86eb243e37d2039cf0d0fea1e2c3cb87eb1dda181c019843520da210c0a58271050a184441d9103029a01cc026906f1e8e071c1238edf090620c47398a971cf101ce0398d6a90773c343f587f50f2e1e2c8368843050a184402c8d4f1be23c343fa878b009a3d1c123884304e241b40a58607086a1df2039c77d062e091c039810b250603b425b8d488c2320ec77680591bc6440c41d80330c2241bc0e38edf0906368432f921f1cad36868cf8e2e91730114955801f00ba22e2666c583091d31ae17d909720e24a2a558c58323e92a5e32f919e8c7b134c79684ef01b218f2454c0c5241121fe18192e8906300cc8d88317237616ac012843b22aa1fd4085878b20dd1f4e1438f488efb011418b91b1237600940ff86ab01e114763be91b083cf016463741a988320bc20d3c5d72015067638b8fc50e7e1d044c2405980b22c5c02c819d0b36123c16f82b705760acc92d885300c211340d2867d1e3649bc1a0419d833a181c21a842f261e16cc0d3859b091e0b7c49841a7850638da0cec0592492067402c81a708a214720d3c059033a3e742288b69192a06a40d1c1e7192d06760ce8059213201640ce8f95054a44ec8f790610c0e00cc21a8431085e068c3e985b308761fcc3fa887d0f2e026c0a588a90c25068e0438283034638c46d085fb1061067602c818f00b200cc0d3819d152e16cc21d87f310fa184c376887f0dda0acc15b8c0117fe39e48158417050e0c445584b0182c23f2a54bc19d0fa521fe78e80b700be30045ff8e79152e21fa558c6e50dd60f2c0be8e8a952f0974092419d850a09c40d3805924b62c5c03082b3033a2ffc73c925d248240b4226419d80b22c5c152918f006617ec2d9843b033a1fcc375883d1ff2487c743483188fe4b247fc41a79062181c21a842f00b200cc3e985b308761fcc3fa887d0f2e184c04d86ed029622a478e80b7003a004c02f805d034e30045ff8e7924460d02454c6ed0e6a39e420b8b0105be4c92418c28300b2463c58b81a318fe38c415285fb1ff2485478647d3806615b62d98ff08a3b2c5c15d8c9a897f0a1c92041a9a4860adc2c381a90ada12fc02f88852056107488741a3850638d20cec03308763ca459a4125882e22a202cd21900b20494987819d08a2400c666419d833a20c2092c19d00b200cc2cd848f0cbe049498b921f152e1bac2d984510c2620b4419887d0fde1e5c21e809b093e14740a5815f02aa068c635924d195d068e2cd8087086217ec3e9848309123c84623845d03463d8a54bd21f00b2049498b8451192904960ce8f39033a166c2478607086a10bc0199081024a402417482ed03ea052c04d879510fa16cc54b8ab10e8e184a840c059033a166c247865f1f3a11444188cbe9e731bac79c4fada1da184a7d5cb39169e1d245814f39a1da4aa25e1cbc117860d02790cc5b18ae079c62a4c1389021eea0f3c47f03cd2e969568794969b4204279419da43201642288271261e2d3498b8c9b189a3274241921f192a079c64b8f2d20160674032902d1f5d2d3602c845105064c3c71a8c7f1c6e4c142418f9d217e38bc0f38e3094eb116c783852e83cf1bac2fd8087086215cc27b909f21fa20a421b8b3480b30164421412f8b3620aa02cc96d261e181c1388285169a3c8473d80590cbe)))) (q (q (ReplayFast.packedGroup 6 0x2340b7850b0b1a0ae42348393216e1694226526f8976382a934c50b02d614ea854d02502b642a440c800124cf1e5c88043718a2a0dc2926cf3b02ee460c8c487e8a4930abc16c4145a4d20512921c01300ca40b4220524182da33b291dc17f1e61485602f9299016d3f562fd8fd4a41306c42b55201823a0da28e9c0370141403613e91e70f2a1e4c43e8f07201a116497f5167a2ce122a74dc65909192756015809a93a705b48e949d18ed23d921c3c38704f209d472243879d3609fc71d4381870e0e044ea89d106fe274a4eac391070a27528fbc27f1cc508a602283170451040e0808103016547d639b8966a3e706744c451ef9e3a0fac05951e382aa02528eac15304f2026a8d8c04d23e5468e030844ca30705dc08e9182a01300e4804519d860a0c240cf8161028140261818309023240228a0c331064a09b48a05183896e03b28b8c307060601141134b6d84a22db28a0c3070606010414b8220a23b05e48d4483b823220ea870c24f16cd2db61278b6ca1932f9c13a8bd697432ffc1578ba0a14b0a541e15099811e447284bcef504f22faa826c03f014141161398bea92970c1418182899296254c1c4896684df1a1c33b830706060a24020826f0b9608a2447c08d0086223a81ec28317f140d620c87129d77023401b8ebaa01f0cbc19983050612050487092528d030a2c3404ff5a12e2eda7b7c3070606171c1144f0b88fa3dba340c25f0d013bd6198832f064a0ccc3be44cb901a132a75dc3070612403a707c16f1c1d3ae618383090072403a3a9c37d0ea6201a711c039024220ea190c32106d5383e28592529bd703ac1a980f09b933ba483d4da18f1a04a2656c03301361e5443e8f0a98bf1ed40eb4371818a0dc49504c0f8b56182a5fdc5a50bb92f8e22880728573134415c4847829a37323bbc03f108d107e20f87768573032c15c46118c221e42117c479045d2f7e0d891f697ab031495041a383463272558c4fd02a23f02543d0a5106526ee71682831a1522a61418e2c909339c413f8e2c908f0a34953477d970a2e0c1a046818076147231ec4590aad18463f7843c8b6f2adc50e85e7157116be31686290bfe1742251c15b20790d9e0ad8d9484ab19d4340411f8306047a117c70925f907de1d5814681ff19e407f4085810a1df2087c175062e0f02060c317018103d662f815b029a3192060c04503ed0046060810f0022024c49491e3239100466d0810f018201cc308836701ea326403982550066025c3c887ef087616ac0df878d1dda457c24f8093009a4c6c8ad92b506060c54251801120ee00cc04b87910fde10ec2d581bf22be127c02692b5062a0c0c0398e8f17fa06ca008c087086201340088bd517a608bc0d984811c45128e0c388ea81eb0d9c308807319320114019915f093e01cc98d810b0b92128c6dc80332636042c04b878d22be127c03980f48947128c0a9815f1bb1128e6e481551d710d9e3088073108e32640228033012e1e443f7843b0b6e16bc2d581bf0f1a3bb48af849f00e610c4043804d256a22a442480111cee0d9c6cf90771bb6163431e43678a323bac7768df90b4e45c40c58453092604cc251836710062fec3c04849a5ee37240ac8d9e908f11b48af849f224e05dc2ca86672305184601980970f221fbc81a843b037e1e34776915f00e6322c5ef8be32636456c5588deb045e166c24784830cbe397a0d9c511116e3cb40d99078821f030484c8611108e42641438ff1021d211e84c80c1108e184612f8610908f01cc0609099050e3164019809722be1e4424f81bf0fde4bac21d4831a1c2051a3e9c175025d1df65438e76857312a424e424b8a0a3d8a0e3c25d04ae0d02060d0991dea030484c8da100e6071c64c8033012a1e440df878d1dda39242d5827100e601348268df920ee3cb474741c784e2368484c80c1021e01cc12581c704ab09540ac815f1c3d0956707815b1d71092e63d81591959071e03980c125ee052c84c8da104e200cc0e381591bf1071e0268e0f1b92425c28582fb07ce212475d81c10e2a41dc080824705721e6a087c073006610c418b810f038e392404a88470b561e343c8849f225a06fc92587d318d220947968cc2838f0c5c02280730066052c0e388310f0a1fb40fbc43b087216ac24f92ae838f31ec0ad8cbc821f01cc01984350306071c3be87f5048e1e5c3c5915b012a31ec0a692e718d1030684c93171b4242647f8807321923fd464c8033012a1e440df878d0862211c24f8e490b6e16bc2d582711fe2071402280730126021c0269045118241bc0b0824704aa092c085822503ee1de406089bb01eb20941b48e8e818300cc04a8791037e41bc07a808708620134008878d1dd6211c60780c1021d3fd60398ff5197a057c6564ff5829601140398033009a450475c8155023a166c6e485c921f6127c75d843909021fb47fa514180e6057c74450c9a13201140bb846d023a12dc7dc812f258e17242c0840b0186070a822c04d008a00cc7248095118216ac3c88247037e1fbc82290c89563127c019804d1561443e25b906aa13301cc6d09099221e44ee02d87daa21f443c7ff8c98a21f00cc2188c8b1bd601348878095108e1e343c8849f1dda06fc558d07720de396c0858ab0a21f052c0ad814d1caa36ac876c46d0a16232e25b88caa14316e472a5099a006) (q (ReplayFast.packedGroup 6 0x80423080d908ca150408e8d9d10e508061a98f430ce619bc06c80dd23121a8c91f80ff01be0c0c1a4887f1e5e0f8c2db8271040220842ee8a4f0886196c04e8e2b010a49c411e48219042231c57189f5168a2d1c5a4838b0e6e39ea463c8c7131920864d58e7b1042178c8e64821932a17b4538873714e5200640085e10bde17ac5374801900217942f48a669003298c2f88b4484030d4c351923f05da0804348c691162a2d0c2f28b4a8d2320844b785eb16a916de1a986a3247e16dc17682e71546080455b88210bd62aea100c35304d601dc10045b786a61a8c91f85b7149d080610091668b6f0bac2db8ab9143a17c455045b7925217bc486434986a6036406780dd23121a8c91f80ff01be0cd4119813f06920bac04e8801136e1a442db49b79c5626ac11e4801936e0d22348c34905d61a444e085df0bda20024e0cabd138e0e3c5484691823a0bac214876d0cc614f473b85b50d22391c67e815b138126de08e8663085126ae4db838d073e26ac2f689dc936f27641c589b70bda28124eccaeb0bc628fa11ec23d073e0e2c57349c596a22d3c39c8b36918f179c48b48319062050211ec9f913b20e344e2413f847a04fa1eec11d085103fe1a983dd01fe483c7a1434986923b845a5413f8486459a07fc3dd118e0d4c06c905b06ea3cdc07f813f01ba36624bcc5270a4a25e2400c9b1143e0e7c53843db948e29542f485e713d62b1c5928b0d16222a94591852507b618dc34a880094ab25bc2f88994948f247448c85e5145a29244d68a5314aa286452383db0c6e148c3468801873e20025c4cbc916fe2e3c0ae8b8897932f24606815917992f260ad815f1791416e1ee905b1f323cda923c05f01650ace02f82b30171483e3388374a387270c478852111d9270e47c897d0a46261a4e0c9c3139214844e05089a11248fa8b3c0dd241d08ce11b8232a29f01048a44c5f8316209462f510b8c960b0a848d267103141763758f968c0b1814234505b88ba4caa7d4c06122ce2c5a746c04d238502ae0448eed0f7602ac27a914e9bcb1e8c9064a6d8066416c83b4a658cc239da4abc505248e42424a7c02f20ba3e124a6d10302b63ea2458c1932181201e10b88b0846708cc01346d98db21caa3e7c53f093e052c7c5420f8066057c84e420b88be442a002c20f000a082a3a9c7531c7a094c6434753849e094465046f58b321222186c17308e200fc8d386311e4a477418687530f9e1bd437686f3100e25344a78d6f1d1a062c33386cb265a10bc73e81bb0b76241a4a7d1a71c5d253601f84710f7e2c5c16f848a900f1d4c18686f50de63c9423891dd1b691bd601f86311e4a0c343a984711d121bbc37a8e968f9f37e43798df48ea700fc31887771cee0c347928e730dd639ec33385991f8d1c4e0c689068deb199c24546918b6a37922e9c6850cfe145a1bbc6710cfe174a1a4c34914ca177c53643498bda179c5a143438dea354a186c47123ba00fc79287770c620234997837726620d2416687110e6a1a44352869d0e2625644c6834306191c4e34e86a9129d0c36403837d0f9e0c321a4d3311e4a1ddc01f86310e22199c23891dd06ee0b3404687110e6a255c1a4894d0d521a46369871286930d243488752a6633c943bb803f0c621c4433389631e4a1ddc01f86310e22199c238876709194cbe01f87bf0c62469c99889750bde4cba998c91f05d22662997c98f24de10ba996c5891f8d4cae79b8375018a14548495329866a0c9c1325327853a1efa992c04d240700bc901532388e246922c0c4b70b014c0e24f84511f15430e240815b2185422e8459102a53347ec3c69102a03b00fc7884ee5829a20943c6917c9d3722fc2794b0788d6469256bcf0309a611a4300864495ab11bc74d48d58b661842467d1e302aa461a462d01d22b522d615e850291630d4487c48ab86060d441a048a787aa3b921cec39d071a2b52452c8a511aa23142a788a6914b22944678549115522be45888af059e22d21bfc37f07320e4456b4b05960e2c1494c8b08a5df094c1278c82824f16740934f3d9e7a4bba583c717160d4a2e39f928aa3ef09d48fb46c58d8a4c0a96dc04525b54bce25b92f288230a1c208525da4b6497242cc48310b127461ad89d0a64311c48ff50b3818a42ca7b7c0491edd09be795826e907700e441d42b98a260ae23f4c1770fd1424e04890928f57022c3d5483988fe20e28d5d2ab235542de23190b6a6371b6423449bd937a1c7405b531788a20042323c48f0c8e159a989c59910e14c2e0df804d04a611447a35307809a40a288bcf4d2161430e86191c30f1a445a982c19f10a54bfe08e84bb06d14bf624080891dda1eec0059076a5ef02d4895902a824f10840934ba98bf611fc31f4ba79abe2ea45d385c0a5df0c0473b49a583162692867c5fb219e41ea975c2770419194e32886531fad4ba626c86fca5cf100473d51518bf64542972c2af1e314b263308599223d49be023926ea56b11ac8e850c1890643027f3c4511fcd4abe3248f1aa55b10044b152a78dd61bcc73d52a184fa4b9271cc3ed0e592c4e71c8b12a53747bc1614b07960a2c1c94cc73f25312c1e39b8b06a5331d145ae528b8e6e1cf457e46118066184404d50238066408c21e52719a0a3a042da8cfe9a0b16cc2dc8d04956f2adc55085e5157147668ec80ac8b4b) (ReplayFast.packedGroup 6 0x24ac49786b709221a4c17e86cd086e46347258ebf100616c43c044458cae16dc74482830889151e159853b0439111603c83170cae38ba09fc92d126e24944978821027e24e442b85470bd90856222821490431d0c39c8abe827f24dc49289350d1a1a6200dc079075e1af44b7887f027e22bc00d480792fa263c21b89748edf1ae435e848b05da08f23b2c9bb1d011cbe9508f3e8caf163432b449d8a0e1272331d3290859195e03c83b10766037c29e425984b208922dbc1210cae01e41a983170cc609941d983af0c5216dc314865908de18bc5fd823c8cc701e41d78657076618a420282ed10fe16dc35e823c8caf01e41d783b30c5216dc10b836d027e08f229dc33d1ff914964238e12859f017c16743dd9872094467d438f8ad6470a1b6c46108ce18ba167c335067a0b3a1a1ce1d1a6205346eb42cf811e08de36a8f1c842f08dc11c844c842b27e44f7852113e50846230823284030f541b640ffa3da217206cc38f0d3101e61a9820100f20cd43b74079842e036403c85b711e901e61a980df01fe26dc44d8339042e033c06c872f040201dc32b846108ba117c03c834306a6037c07f89b711360ce410b80cf01b21cbc10080770cae118422e845f00f220c486389ad07ba272c4df82cf1cc501e618185250a761ab484485a1042901de1a982671e6a01e403b821b0422198c3b285eb113a009a3b2c889004d198e44b80268caf036410b917b06a61ab491f821f218e080439780d9042e037c21f853b119240b432b86628e5f037c418889b0672085c06780d90d520d4c87c82010eca1cbc52781211e691cbe4db830304360f6c2d0872e8ecb08043b286628ed7398c7f48e768bdb2184468438d8ed6201c2f585ed14a628dc1c68a18900f201c2f78adf16460e345524807944628f41c68a7a8ed71dac40385f115722d3c1c68ae4900f2c6456e838d15411dae5348a39071a28723b3c34d15111cbe41085dc8cc70474215453b8cc626aa292c5250bde4152292c9f70be226ba291c929126a17ac4984349931e26742f5897486870d244f2421791360f8407f814b0686085c0a084e1003a112a10bc34303d6052c10b845f1e62149210bc35304020d0c0f5842b0eda1d9c29282170a76431c2a7858f0a45153e23e8626842f0d0c0f58525042e14ee0a580dd0139085e100853b06a6431c100834303d610ac3b6876b042e293a29dc60705390d0e0a5889b07c203fc08e8e0d06861496292814f8a76053c0a98cea8a77335c0ac8d968a4b34246d8814d1be1119623084650a750d0e07f889b07c2047441889b7100e02dc1a145238e5e39dc0ae81571b3d111622285230a4a2ca2222cb270a4e2ce21a1c14b1c1a037c29e8353088a228406e856b1e6244e404e854f218e1cbc2d9834313051cbe73b8e1f029e37621a1c955120e263c1c781cb0685111622290c70e5d201e100811d08561d943b18806914339c473e815d02ae366a403c14b06a6037404e90c7100e293a2b5c14b12f2270a2a7c45d0ad5152e2a7854b1216151c481454b8a92152c4c0489b86a608043b7483184020d4c1ef876f823a10923adc1e507c206f211fc3df047e21fa10ec1e504391be60ac81531b3508960fe82248bd3302c0af8c168b6f1da445f419788be065a2a7c98912fe153c48244478d721aec3b7440d881a3adc73b440d8dde1bb475f440b850a3a0210ac4470939080607f80df06a60c0c10082150d7222fc27580d9081a108c79787690ec614f406781c72032102c2db8cdb1ffa20c22dbc9e9136604fc2f489fa8817367444d43dd93da275c1c689be87b727fc8b089b2871718b492f9114843b0f844da42158b6e08041c586ad01b2087c07f8993043a0bac4ac88c701be0c0c3ad8717042a102c1ee87350eca0f6a205c66320320ce41f0840b081a38347058cdb0a7a1be47a58f528cc727042f285f1136108562db838b0d5a080410a821d01be16844c88663066a17748b3865b138e112a331c20101be16dc1c586bd0d5a033c10f866304391d6e2db820107161ab406c80cf043e085407f821d05d6256446380df0eb61af44c888a10cc721fc2d0811d09da10a43318d99138f3d842e548a187c20f8c45091669323111c276475b93220f8c3ad83dc938326b42f389e68b6f08041c586ad043e087406f81eb0eda10a419a85b6932325dc2f285f114e516de2708e0b0b6e1b8e2d084488b6f172c32d90ac893b1274371868a871703fc1008993043a0bac4ac88c70b6e037c1818faf01ba0364112901903fa26dc4c88f731306255439e86cf071626bc4e689ef069a179c34786c313ea212c2e788610c6644ba1c5c2eb138239ec1c589309383108c79787650a7a2e224dbc6bb07c621fa4cac73d0e862d4a10ec9930402231c17985b7043a262a4c9c959118e0b944b78993123525be1ef86bd048221fa4acc0ff12b225bc4ca8934936b20c40dc4995824226524d5c9eb136a17a44fe499581fe08042db80d9131a033c10f901901be265444089aa932b26544d5c8f707163244738845112e5265621f845d028e23dc1c58d091b620554739496f918e080410e82eb149d231e100821b05da262c2dbc5b705da265c2f589709043195423190510c0516de41085b690e71cdc53048218bde17ac48e45b792e617b448a4349935a17b44f5423d90022932100c0df2312))) (q (q (ReplayFast.packedGroup 6 0x4b44db84e1045a1e9407e8a9e825b01e41d78aa880ef139c03c83af07660dec03b812d127101de00d8079075e01dc47e412d8d9a1cdc0968b1a81ff006c0f584e7004601e41d783a307660dec1a98a1b155a2a3c1a686cd04222abc39b819501fe08047bd8a0902a205541f08cf70eee10b207fc0ff0fbd0846273807907460ebc54782fd00462ab4358801b06f626dc2708077045a2aac50483d5040203f4943419589ce01e41d183af151e008c556868d07660364096c85d01ff213407f407787c6157c18f83710eb5006e03b801b0eba1db439a84e7004601e41d183b306f60654096884b0fa22184108852716ba148c577421196622b843678f7b11a2080409585450eb6282a0cacb590a4e2cb2096c07700361d743b6807908121cd427383a307660dec1a98303025a06544b782110a4e2cac2f28b0a84231db45ab85e5163d0656108852714ee2b4c5ae8aef1dce06545ab421194ae2b245988ae11dce2cac0cac63710d104b603c83b309ce1cd407fc34d0d861a3c34685f1161d01de3ae876d00f2102420c873500460ec41d183b306f60d4c18189db13fe2804501868d0d9a03fc4258077139e21a431b89fb1dce0e2c4d9407780f20ec420c876d004627fc4b79161136608d4067807681ff0f5c35882fd0fa221841e98f7b11a21c6c4e7812b0a8a18cc3ad82c3135208b411a819513660d3434f401b8eda01e41d883a30036276c00d876d00f21cd4273802307620ecc1bd80ff0fc2217c4ff89f114021a3c34c40ff803608443b6802300f20ec41d9837b14021b341e989cf12de0f6a00dc0790e6a0dec09680ff088a1a5400d86cd0d32217442b884d0fa22184100875d0eda1cd4011807906f6149450884c916b5149639a838a87a70f4c1b5401b825a08443b680790812106401183a300362ba457644458eda01e41d183b315de1db439a84450fa22184291807907661d743b68b5c8a4701e41d9837b0d9e08047bd88d1025615143ad8a12888b03fc096876d00f21cd401183b310961d9c5ac438b869a1b0a07fc76d00f2139c1d98b2f0eda139c03c83a315c204b43b684e700462cb403c873506f60d3434680ff0d3104b6108876d09ce04b452b4211871601e420c81cb075e0ec41a9821b01ba033c2c7844504ca08440528376825b01e41d183b306f604b2222c44506ed13267bd88d1025615143ad412d8eba1db439a858514761324095812d0eb6281a264ca791ef61b3c3f0885f163629da1c5c58f00f20c5c06780dd08320ebc1a9838b0242099443c8232871701e418b8419075e04843a9890c804713ac01143779a1a0d0e73382751c5d008e03c80df07620ecc1c78022843b056c7e5402380f21ae406783b101ba0e8c1a9821d00450b3e07a8c3e847f14946934023804601e41d983af03961ab44e880df019e0c5c271811d076214f406e8353047e118422e85691d0e152c4db852304660bca11fc3b30d5a274435c83af06060e2c21f842e80470b3c181807907660ebc0e586ad0d72274406f80cf062e138c08e83b10a7a03741a983df047e02340488461004622647d88343071610fc45283770eae0c7a167c07901be138c167854707620ecc47288ed11f223bc47880fd0a921a54264454780f20ecc1d880df071d08fe1ef823f0da90b3e03c83a30762033c06e86b906a608761f0887f059e0872291c3e30eae10b2221c27d1ccd072e06f81ca84b300ec12c43218e8624ba10ac1511349072e06e8079075e0ec404e81cb08860c5c19085b707660854291854703d60e3a2a3ccf319de16ec674452380f20ec40e583b3071e16641a9807907660e8c1d883af0b6e0c8418b80dd0886072c04e82150a460e3c2b88303019e16c408585ed080a21fc2a385831a0a33746688d2902a2317a2f6c5ed19fe33746958d2f1a2e054413b86eb139117b66b3815119c616ec66a4523972a2e042dd8b8c842b037403c83af076202740e58443019e0c842db83a307660d4c181821503d6160c2cc85230bda0f843ad842d17aa16c422e876e8bdb38342f68ce319ba339c37588068bdb05444fc89a7031a34e43758d3c8a4733cc5bf8cf70b621bac3ad8cd3141e27e40968ae68397037403c80cf0642195c1d783b107460d4c1818523013a0474678809d171e072c2d8ce0d043a0b3c28141cb813a2e3c2218d2719be072c3ad821d059e426a0e5c1cb1526160c3898d308a4703742218079062e0c8432b85b7075e0ec404e8522886f10dc75f45239a66349c2dd8d008397241c0e588f289473cfc13b8cf8888b00dc04e44378b6a392a1b3c4a31e910c8632b85b700f20ebc1d883a307660fc408583210ae207ac21b844509c2037406783170886148c1b38e0d0dfa0872291c8f911e6359c29186090062393a291c8f911e6359c04a86090f263e9c70b436782b60d9c1418f48888b24dc4748527125510de21b8079075e11142914321886e01e41d7852300f20ec41d9838f0b6210dc32b85b700f20ec41d183b306f60c8475f80dd08850c862f6832111e517b630483488643260c4c6897b12aa0c844c745b1886e01e41d883a307660dec5498d67100e16c4304898d12f62554190c7430d1a1b3406c885d10ae21343e88321151116c632b85b71d1110de03c83b3076213ac1c784e30cae16dc1d783a301ba0c5c2218445125224b44988937124a) (ReplayFast.packedGroup 6 0x16143b04183802247c209fc0110d9501e6198832504da4a92008c1830cb219f48e2801104e2060c09f807921923dbc0cb8bef0126425c1988325060609b45b4822308a216ac30f8e49029649520c1c13f17ce01e4008827d17f101e6198832f064a0ccc03c81830efa004409f827106620c948df826d03d62f5a0cbc13f17cd060e03c801104e204fc5eb8b83237e450203cc079027e00448228be680f3060c77a911d064a060c330832f0cb204fc008827106620b0c33e820304ce0c14181842d0786187c03c8197045901e61818079040a081c51441978306196433e813f064a0cc410182670cee19847b2832f05863e545b6819483072fe409f801104ee2f9a09fc19717060044332903d0cca2fe433386650d0619dc100870b04021994008827117ae07ac176813f002209c4182830303060f02100c1970cca0044138830506062f5c0f582ed07862e0c1428bea83d71a1c33b83070606088411180490b95065e19286770cce3d9432f867d0cca00441388687066246fc8d3826b0b9a08f209fc6830cee1994333870c807b0b7c58b4011802200f433e91a2802300f40cb801080473eac09f802280f30c9433b8f65145e2b3c2f38acc80230844008804908d600f433e843f08921364244401180f2199412280111d02080498b8b92802307ac2fd80111fe62fba008c67700f2199434385cb064a199c7b2803d0cfa09145b98b5f0b66004440082e9156d08461988079064a09ac33286770d0e17343338210848b01e43438677048a09bc77186650b99091603c803d0d0e19dc19883250cfa199433391a70b963d94135823c84233d9401e867d047908063328b7683d700f45ff407980f22c5c198832f007a0b0a0e5c575245904fe4ca89c480f32f9c12291c5048a0cc4197803d059219dc1928079027e2ec43308f65045a080209fc1cb06620cbc01e82c9027e094c116890e827f01e41228331065e00f41648677064a2de45bb82af0cc23d941004079839600f403c813f04222de40f58b5f043717ec306882910663bb43cb8efd0002025a108c253009a033c5cb8ba1110d04fe5d98b6304222df406fcdc91f0901e6122803d0c0e19a40e58331065e0b2434386830cee1a241828303027e080c06f80410b56172c116851d111e0a4c025821b16c62e9c1298a31145a28a451585e507120df403c8a3484372da4129821a827f00f409f82cf05fa16d45f29165019d0bf601e86070cee1a1c2e6813f174228ba167c6070cee1a1c2e68bb316c617ec7f98ee31755091601e867c845b2e845f34201840208b45408ac70c42177c561422d8bc217945428621159d08065628a8315a218842f58acc839700f4192833104da065e33e91c4823311c48eb40cf855e120c8ec40798ed21d7c521403d8cb22fe432f8079007a19742388325066209b43438677019e04648eb85cd17b22db42da8916823339bc3418677065e0c941828303084e1c3460286ed01ba252a067c3250cee3d94238833104da1a0c19783030232475c213870d019e094c48e89111226247c1ca87451cf504663438677027e173448e89170bd62452067cb7b019e2dc203ccebb007b197c5f381cb0cba196432f8bf9023200f41238ef5060a300c5e2900d08022fcc16e87c70f1e451c7fa403d8cbe196432e81cb02322fe4198832f064a0ccc01e803b254a1df46018bc5201a01e201ecbd70cb2072c5fc86770d0e173401e865f049e065a08ccbf90d0619dc197832506060c2401c883b2012046424f80e9029605dc0ba870b084e08045cc80cf170d080604c8793176e2fcc7838c030dd642020e5c65d0cb2197c0e58bf9064a0cc4136820116d20c9433b8f6504a6300c5c18edb1fa61e54200887d178a184c80887450e8e2fcc2ca8a5c8437476416b845521e21f1a0f5c5ab0b6a16cc5b381eb16e508462d585b50b662e740f58baa840316ac2da85b317ae2fbc0f5c0492555072e32f8be6832f2f6c14f8a1c832b247448c85df122d04fe12990e081bf010495540dd92a20df44ad40cf87f6252a03cc4c117e5008e57c8745166d006e00d81cb00f20c5c067802281b326144c387371311033e9378f01085d008e03c83af076204841a9811d01ba027418b80cf01be195c00d802307460ecc1bd8303071e04fc2d88377125623a449b8925126a065434782cf01b221743f284a108a224a209fc6bf0d76301c5c78bdd04ea04fa0cac937064224d207fce6504fa342a03bc0331eee10f200dc12106a601dc18180790396086c0f5801b0cc6101477384e1089103f62888bd480ef01dc06e84e71c1601e418b81cb0d5a0ebc1d9842f08de16ba03bc07900ee07ac1a980dd09ce006c0e580ff067a101418b80fd0d5a0c0c70585d10b42168c83c8244825b1cdc49040ff80f2101406e84e7062e072c356887f0cf6382c2e8407783d60d4c27080dd00f20ebc1d884e70036027418b80cf01fe01dc1d18303085a3d7419c85b1025a0ddc10e8f58825b033c0e586ad00f20ec41d183b30606065c371849c81ff008c03c83b111ce23dc2f888ea80ef01e41d783b100ee23a207ec3df05ca10b203bc02300f20ebc1d98077144a2af42f88aa680ef01dc0118079075e24d203bc079075e0e8c49280ff00f20ebc48686cd05fa1ac434a852700f20ebc1bd834d00ee0f5410087df0fc2217c06c87370be2)) (q (ReplayFast.packedGroup 6 0x11ac22592430891072601581c913a9065614081948d27056c3494761864a0cbc16782cd08591d7e1dd8f568ebb0efc7ab475b84f637e23abc3e1020226d2366c03321390f3636683cd07060daa322c4630c891cbe1f6910a846b045411a453d82fa14f21cec28f11850e661cc839c8e4300cc21d424b8af6092a389c46d1fb9186e34e861a8d6b053435a4703a62a477a380c11b25a11b8e02f88b88d9f117c85b46bf88c649aa35ec15d24ed1ade0cc8d968433188410c842e8abb15740de46b18d3a1b4438546ad87be210a351cd0b0817102c73840ff81fe3a02277c4ef1ad91a861948f26870f0e1c6908d1704e633fa34cc8491a151a4e0c9907485c30d5c17043d384a60f4a348c27d0d1f3bbc7c2468d850a1bcc04d8f090a5d1a2635285ca8c0b143c302425184a2114446246818e421dd2336c5831e01198e83e8fa28caf11bc33086568cb7094c46046578b3e1232328c01309a2112a321c50f236518de73d82791cdd189613e80cf055e000478a437786ba0dda29bc53720351296288920889230f841ef80b6879f03dc1e7869e81f7124407d880509490b861ef82e10859186e3b1838e85cf0d5c17384268a7f141429f45f5a0f2113a266c6a1071d0c8e35b8323101e13321b9d31b06e517b633680b88bd71af412083408bcb3d6c93f45e18ca2090432a45db806209fc04b45cd9046155a2e3c46b091116de0b590ec8b6311b446545afa00e0abc24190a68b470fe40ac8f128b2f09d468544ef89de399211acf95046a485a277c2af1d05119e233872f1a21128e3b58f3d04f6341a233c72f09451186233846089ab13bc26a84f08ad31afc960454b88ba122208fc58d023d0dde11a83768a93093c510454180664662284c5090da615022a3c4b325d914f62cb8f4e8a4f17648e245259dda17ec3dd800b1df9148e8158885244d1476228915e89931afc35e844889871c2438186688983016473b44b188de1222257cb3f16821d1457f44a18cb6449224ec32b064e070224bc61b0c4a11a2233c46715361cdc54c44678e7e1cec55e446195822a743a28abe888b0d3c1ab8226879719c42e543bd89ee1bac83443a388fa47721cbc5771a910db627b847f21f90c8627b83a28633004c16f8f1c84c31bac96b905c84b317ec877421b84fa086a117c557054a1c5c32a419584ee398a0b8c277049a476a082d03f033e058480040c7898a112203ec27d1bf2041413a8de30b8e16fc6f980c700fa114463791c500b60e5a03ecdfb0b56171c6f9803308761fac776807d18de401c1298d4f0bea01842eb844c80fb37ec5e38bc5059a00ec03e8d4f058a0abc49e40c7820a16ac13a8de30b8e37cc2378bc704f237c45e282710bfa196444f862d1bea1bec8d981711c92011418b80c682e3114463784d120c1031e063814b02aa03c46cb84971f41041613c827504e205c46f88de307b611bc6fa81050e0237f437d822f18de09643968261059a094c58b914b0652090411a88b3032909860158dfb059a353c16282af200e21ec4a189470f36185c38c878f08d237dc8f185111b2d096663783db1bf60b3419a832704b247bc6a782c5055e09b4129890e84b30c9c19a826d1f5d08be1ed8259045e0c9c2308dfb059a353c16282af128222cc4a285eb127908be6fe8dfb08de0b34161872d1f2a353c15789470e3246946fb410586da18a4922808708de0f6c330862f1bf617e40798df3086204143c6909f1bee160c56b410580662f1c5e28095226a052c6cb8f99250642cc18b8229020a421a0b8c3bd059a10c40198de31be238d438484670bf217f43148dfb04c231bc0b88d97045e052c04a878d25be0c846fb422f9c6a2f1c5e2849d12d905c638486291c6a2f1c5e2847902e208bc91083cb063212c21e5c3cb04460f243b68357095d09866f887090c5238d43008bc71bc60b3401d844502e208bc2508675063246ac1e583c904c21db4257c36f08591286384847924422f1c5e284b0893b118c24e44459be238d42318bc7178a365c222814b12da127626184b0888b37c471a85fd1bf617e40198431088a37dc96f901e88c301548f743bd978a378c6f88bc7077a37ca222c445178a378c6f88bc708ce1c2485f862918de0c846f984af20650c86282847908a20c842be87ce888b38d46f8441984a6476a202c481055e1c643214403a3de06f21edc46f1dfd0f5e19a81bd016d0f5603285db08990f4e026915b0f323bf21ded033095e38d21d9c2831f090ec67f9884504e2175c89087be87470224609438f86b63d921c5c317008a4ac21c4c0450d450dde1f5929e869b0ef446641e9827207a2088c2e7076903ee07d8110864311bc4ab430781d603bc18b818685fb0b3c5f7422d845a0b3e167801108a225c2174d1fb0f190b3e0a48b68859311c4137c011091508161028a4e848b17ec24184028423013486e4205802219dc19291971ec905260a48633002219f43438677027e08442e88325040a00448cb422d827e2fba0a4c149040f00446664149802247c45fa8149040e2f9a108c13f17ce1a0412f803b254905265e2833317ce045419781c1027e00440a48bab032624220a4c333022a0cbc0e08011060a0c2498f814904222ecc7728bc0842347fc2308eb8840f081c1868b96840f4c845c142059eca1a42100c58b091907ae3928f9a832f) (ReplayFast.packedGroup 6 0x2342698505067e092c4d584691eb60fbc2fa81b906762fea440c8811a15148e0be8522935715ec87a49a786764a8a440c8811a1926961f28374933f4b4c22749598ce63bda43cc3eb0385000e3c787ad0006440241cc71910710b2e16590568dcf1adc4ac46e1809641fa36fc6df0dc10f061e0835303e90dd61ba86df0dcd1946328887884570a14115499d848e4ae22c2c4d30b0a13b24cdcf2d1dc6402c4ccc06520591f9628887e4932f1bf403084d709a6100a4cac4f725f91b5e1b78884821f0a1c9318417260a043c36b91b7162d1b8637084688eb3428c3ac90c092af255c2b649938b6610bc48349919faa0abc41987cb1f75198e0ae85750cc5033602a808f08fa43147ca906705863e947e6823b019905162888144931f093c2da92928cc7064c33188b0931b1bb43778ea88a3f147c866498584f23f824c1c27d00ed260613e821b012d25fe1578d1292fb3ca4966494187f625024bdc2791f9e02624bcc719140525d638883710e1525ce1578e8a880f104c203834092e316cc366421b84361e521cac31b072925be0188ff692db13148304965823a4c624b1d2111db5086e41e821a8df333bc37c8e0892a313fc0cc895092b746143c6915892b331240c68c468f0711443c14957a16648cc941494f8862253c80348cb8862253c458489190022244966454d8056324a292c54d0a49216601588ca8eeb09ec3ba454d90b215348604955849e16d497548078dfa4b5405b46f7a166201a312c6f70e0508ae0af91b50455178e2da8e9c894f064c93c426589ee056c2ba84a6846708cc132441583164a52204c415081224aa2c7c58f221d086e2fd82af0906086c31285e30c7d254e3ef83cc92a343044a7c7a30489252e019827d174a46622d3c4830b4d252685e8f4d22f922ce0c9920d20fa22ca4a3c03323251b6636c872b0db611a2476c8ed02b2445a4a2c6a12295250e0a98f7891cb09d4472494184f23f3c8b444798b2211e2498c6ef1261176e2ed8f09108908462188210918f2bcc58e873f16411cde58e8b210e6e2c7a373c8f91f423cda338c7310e560c9c3388f6489f713ec373475789fa231a0f2c1e50ead14ee198853a8b5316fc2d4493d896e4be2251c607094514960448524860f011418345a384f2168a206c7350819091604482448a770cec29d41c3a02a070a498c15f2041215e42b9154925b2ad454a873b156512be257897485131ab414446438c86362c70a818b1b9d190e35b8d55031a351a286c50d0c8524ae1ea839989920e623a1cfd10e721d0c53e419d9f8a06748f98749133d249608e887a924722fc3648222873341e41cc40d181a2248a401c96310062662491c017252d246e228894e9233258c4cb873f13350df6160837c92170f54485491193c6278439b89de8edb48dc3b691f512c904b648f812d123921ce7e8887314b9220e1f787668bc300cc44144af92e61cdc4bb4395897a03b21c8c045012203146cc8b00870b12bc9458b3d0e762bea160c2c1070a45ba160c9490722254a144c5e10582195206ec28901ba0e0c1ca8948901339c40a9815f1b990fae1f783eb0ca90e66404844a86ff0dfc545839915b20e1456d490f9d86392469b437f87e20dfc545490ba47241e4225490384e639c247cc6e106e90f3e0e683ce91ef0fbc89148f5910a03b2479c45122b50df6491892506fa249a477c175244523b60c98159116523968bb8f8491a3047489f47ab82aa13f43d548cb809a1a4a201c4030165231e0a8818b090215d494e885b8f6e1ed43d68eed10b523160aa88c3a30e44d2089c045062e05d408991528a8f1c242a348b98b721b32459c57724e91ade0c986b68dcf15e4373852c8dff16443f49183023a12dc37f8e9a915f067c3b748a5880215e40ec48a18f2a1e4c3e487b908020b6484681d88ba348f42e84675a09a406a2e8c5d30a2e19d42e8489b9136093c61a42138426189a43bc09110ed227604890ab08d12086127891a844f4bbc73140d583fe011404786e325e2089c8b380d101aa208244dc25307b910ee01790d3087522661428e72912f0554630488f84fa323a444c5ab045117b682b85ec8d57047494140198d56006243dc31702ea455243cc4ab087d218694d8f1c90bf09e4738485d829642c22f3c5e70e9d215e00b9172900b180440245a98bfe16a2426c6c10bed16066d290fb1c9911e623c84b724d216022cec59d21e5211e2628c00908b057c280484384f639c23b1c2530ec520ee0ca827b190520c608a8d6e8a47164429141eb8c0a07aa2c0c58110474bcc3ff92be8c6300fc318449b89363c7a410d2cf21b5203e7958c7e900f032458048058a1e11a22b7c40d1d850cfe19f8339037215ba1fec7d11cde0ff473148038e76266a400c6f31f191f960b387e1818a42cc84947d187f24b9a045c08b21d506a614381a88f9f1b4c28b479984fa37ba3c0c57f181d17562ea84f28eeb16d4127877484a300b4128475587c61d54891477784d2246a115c15f04551dd63098005072a0b723b7c1611c19084e1dd90f883830664240815520e9050e03e9168820f00bc21e4101818a00fc84a81432166070424e8101020e1abc10980e88edb1cec39f899c8b5f17ec2d7476b88f248bc63543cb8cfe0f2a3b4c3ed20ad1d9e7eb931b063d0f3e1a383cf10811d8e1278c8c8893))))) (q (q (q (ReplayFast.packedGroup 6 0xc3410987031d1d084e18689db01d5061e906879d037e00bc026806708a23c1438a91631c8103ae01784510e2a094c73540cf805e3e4475440af99d60054687920d0f361fb47868d1080af10c47fd40359e1a34ca00ac057002a19648a2401580ae30dc6758ad50ae2487432c919f02424b240538015006a10ac1fe80af0376033c66d8187134502be96486590bfa11bc90e83fd233e10ac44a84690ca613d456a8571024200e48ae80a7018a1454109814b015e2e446988d3d1cea1bbc29688170fc6085413883a1061603bc25e853701d6410210ac65907b63d544d740af95aa15c40c980af1fb1084e28a80c5201e1abc820870f01d7168431340359a1e029c01a80cf03762b542b88659233e4b2407584f7015e1ed4109814b0b4a3452109cf59135103ae32c919f1a1900d60908039259217f432c915d08de02440628169250611a489b86af01d2403c32990410b42084c1ed401588de19642fe8d1b1a320054737819309ee11a405787b50fd6204435e8e63006a33640a8852d0dca26bc31382950ba100d601c80c51e4205a40758cfb093e00d44c7843c80af487c02b8a5118de294418680a7046606ec12d8cbd18d2330c6528855031605443ab84810aea39dc42d817f252208542cc8cca84b7029c11981bb14a2097c12d847102fe475c64a82cb032615d46308215074a166464e425f861a323a119ca5119320c345288c8f0466096e4e48c94846703140b3803f08e20c3404691d7226e08cc64a8c7f04b6327432e842f0bc5096e3758401079d015e90f8057186e33ac12d80cf04be34cc68e8ce31a722e4c2ba84f702a21204412885b102222940ec920b0c8e34fa12fcd0f04b6033c05381bb1a1a341c2ba8cd7074a345432e85991419096e6888d0f04b6343440981930902398c8d088110fee25b212dc0c5024200e4053816906e2403c35780eb095a2e14293868a80af30dc16682cf0cbe04848ff9197263e020c3ed845f04b6098c12f805722ba0d0415a8d05085e0fac356865505ea0d141518bd519d6033c48349d1864227424b6c96d039517362ba85cc89431b9414784a093cf11bc32c91ea93cb127c1b449e3a0ba37524efcebd241a384a12bc58309a6095a4eec65f091d276e865920c93b32f8c9928ea68e074c9473444218cba166c1ea84208bab4c946834421910a24ac21086c70baa1c0a4ebc45120d905ee0bd914e93a320a430549cfa01a331a4e6c65d232d08be24081930aea13dc11790e2936f0c0453649938d8e13ca480c3fd1201191e1f886e50b32197438145a583264a42165cc670316264a12bd00b0a96191a064c0c502c20244332828b008a26dc2d280c904ae0b2a3aac7550511263e2dc8cfa91df4c9463f485d9da2478c6ef42018cbe08023c5c013003a23bc83c47858056478c76d8dbc81831e2c3fa802f009a01c4460878502961e3c0608f848f171e5c42e878a818309c406089848f1700bc3cb878b1f0a456c8378271131e2612107c301041e398a305c6eb0c151f3e21890dc8f53024491a476b8f9e11a22c4c50b012211a4883876a815f120432c8eed0fee02bc2ab82a50e2e437a1cec5fd0cb24574237839d051e1ea432989af0d4a43420f5c65d0b1207aa44ac0911b3a061c44a416b88da05aa4e5c19323f61ed48de49c9992e129c64841cd839a249a409cd0f094e34221d2c1511562204c45241e582ce03141d783a501d2079493e49c781e237ac87c49c59e12479a10dcc7118f631d410d81428fc30fe43f041ff8ff207fa4e1c1812315270675f8fbb1d6526fe1678b7287bf024c0ad823e85e74104234414f9be2024c0af814f02d637d2165c2f305f20f7c16549b78a2614548d9910c8b8317047ef408b81161e6c87b49b5855e39a24d8c27b083126064c08ea0933b46bc73a498f82162672312d3150c4907fe24181fe83df019c0f7495782d2255a1e0c413078103368a180cc879f09dc4c7410182ce040207bc0f7079d11ee707847a8ca7118c32944a188de128229dc3290a7526be2379124913b11bc78141018122040233dc4751139035633d80d48def17ec68945a582c21bda23dc47b0b4926b61808f8493571b4c385472b9ebe1cac36d85388a3f10c401885fb050616ec28f498d88ba121a49fc2c5127d255665089811979237670b89811bfd0bee0c482fb0d6d21b6142809a85ab0fe413982d4905700b4026824d20911f861bd81c5031623fc2f2893a8f7b17ec13d8ff28eef00bc22883d28ed319847f6457d867617748ab4229859e2e2a067c19303163382000c24f04ee08a400080ce8453093c1578277045114fe2be853e8e0331d470b81711bcd1b5e1578d0687f734bc68b83fb1a4108a606782d7001208a43e342938526343a292ce63131a39ba149c7191a2908a63de895483ef0efc0fb4223845248948dd41ff9dda149200cc293251a05fc18b81ff0032088a367c06b11b9164613a8c7e87c30abc74a41ef859a094c3bb41c38b2205dc79d84b7023a49340228f7501d607bc436802507c2070a2fac0b300261c022bdc14d18c1141636b876e823705d408d831320861364076416b8a1605ac3f0439382c220aa19fc33708050ae601f808d02ce477404e845d0201092e15b912883731aec3b440ab89a602aa0b7c1b902de142c15c847b09a615ec83983931f0242ec36741b988f6) (q (ReplayFast.packedGroup 6 0x26b449587950f1a0cac43e87c90f823bb41c881911d4239d43ba8580832346c40c4876f11f24012067c0532006324c060c257018101e685f804500f2134c2c3811d2402402c79684f1262212f4464878b0d8e0a8449140c1802a014c801859b15aa277406081910352033c0268033039e07040aa8ead08a2196a0e7cdc308a20c6a067c0a70b362b544ee816b1d9e37648b6879d037e033a0d4c0c1264a06a400a8053014e166c56a89dd0182064422885b320da083c0aa81eb046506a600a8053014e166c56a89dd02d603040c881a90a821e3477689d922da36d20d4c01500a6029c2cd8ad513ba05ac0608191009a36fc753916d12b61e6c731878f03d60a220c8c59b13ba2b54264811d02c2068407a80fb12560cac1c88b13169a127c28e40c1814e014c2cd8ad513ba05ac8018015018206446618cbd18d2225c4614191802a014c8018c970182400c2cd89dd014e2b540b581a9032215043c683d918c106a68018c948323328c63188c519410306053859b15aa27740b583d50992400c08e81610342030407d892b198632f4652832b0722322c83187931e0e03d473b88451996197420784210d8e1a0207ac59b023a06840b080fb099224ac195839113ba0f54801878b08260c4c07682690a860d8a060c59b02c203ec06080f481f700444c692528183166c08e81a102c224ac2d980c1130503d62cd811d034205844ee84c920062f9c495832b0722320484780c1893e172407684f306260e22029c257002a44ec060921f1de6014c762848104c5014e00a80c100a644ec07a921f1de603ec4e681911c2a3a848068ec8832300540608053227603d490f8ef301f6050694c8df281f73a7c4ef86911d7d03d664f8c75243e3bcc4e68cb1196a403465c4053802a030405380f50cbe467c0298643047e404c2408e7e80a703ec00a80c101ea197c01580a7012206a460d8c1d1c2a050473a80531d8a4b2456a889d1d9215c41854053a2061e4c7838791037e1e3477687950fc6056c015804d050a1bcc451845508b2404c0c88053045614bc0e881cf074201b434d830e8353005407d80c1227603d432f919f00560b3405384812532082c0a08e0902be06a404a82630f264b2478385011c3506a600a9299018238240af84f707aa132489d82b90f1a1e4c7768f07209e0a9445186f30a0208ac2fc91fd1c3615c41ee40fb8182197c8cf8e7c81eb005489d80c118ea32cc32f8193233e32c40ad85752152430c8fd87b5102207640eb920b068e1a5407d40c1a276005412b821501ea487c77981a9006603041178ead05961e440df8f90845f06a494c8df881833aa422880c08353329465e8c7b19860ba416540f5814e005407a8ef3262d03d6117801504ae197c8cf8215006644ec07a83df10aa06a46618c6718f24b2456a818b0006331c2b887b70d7a40842508e748353005489d82570cbe467c11783df035223146cb41a9886206a21efc3df18ed08be00a822f1de60e76053931682830504245422f8122005412b82cd059e0854019913b045e0fac63d8c7925922b5444e84f718fa15c428a851312620e7463943eb81220b34167803302521e348fd8cc325922b5444e8cc70ae213d428a851312620e7473a422f8122197c8cf82cd059e32f465d8c772592227466085150a2623b41ce8caa842b005411783eb042a487c845804d088629b44ec43eba27608bc4e6921f18de005464a81290f1a47ec4e78ca287bb127c1ee865487bf32ec7728c64845f005489d822f17c631ba1eec7271256045c4c9422f802a2f8c00a865f086244ec1ee81290f1a08bc64b414188be117406284c902d215b40a0849d12150f7689d8a9719290f3e32c8e80874b1024312436f9f9239ea18ecfc108b2182a060d05f1caa030465e431ba0be31a40608daa861713d449842cb8252050a0d4c22f1b4105ae2cd84b7022211b40b592690352208a0b5c11d02222a340b540c184a60302117c7f71dda0c842fc822e857339f46f99103192508fe049823f07be3f2a144c0330a82446c6d18e3d038238fa131ce171d8a3afc42c8cb484172f2c4df8c1b10b230520a0c36f07d60502088c177096e1c4a00ac0150b362b5400a8173022234420b5c0450b3604740bb9183096e11b40b587e9258e0c7410584650a121c34012865d0eaa21e40f84111802a05cc0888d0a8427226c1ee41a98b3604748c184b70b1e3a6a088c0150222400c0b981a883d7047443d8309003a044c18b928302ea0e542cd9003099211341ea88c9080e215c0f887ff04d906a62ea8c368223486400acef3002a37cc08882630512005445d80a70352084c238808d03d61c4421583fd12ce1034742411184c600541448111002a37ca088ce81014e0ae40dd8643056a39940888843059504462388121231646fc041931302222402165ce7f192639c490683f904a643943d042b9814e0ae215ac47124750a2600a8d0a84c700541868d0a842702342388605007e05fc109423384a2368a0f5c65d0e4a08cc0f5425b8e2210ac73783fd1f7d08ce2f28f8f08c60a22109c4cf09a63334225900b0992004400e85d90d1612f418d80f08353160c238803f099e059c062851120e61f9404e900f028e3e0430183a9097a3eca00ac257002902be15281a8802b3bcc00a80af04260c346fc8215a64a37ba109c0af002a) (ReplayFast.packedGroup 6 0x1f408e885f018a21ec716414da4de36ca0a1c0bb0342401c985879c820f068405d90070f361e3c06781071cea050c6db85b720c63a1c71886ab0595050e9378e7e820f09e44ea916902be49bc6e785b71d79033e0d0802b0176041c0a18e75019e401c77791d4819f041c0a18e7502a6033c0d080bb090649bc75090b10f1a3bb44da886e828702ec0d08107019e050c8b6879b0f1e00ac467820f03ce05347f7885f042905360d0916d0f361e3c0158107019e02ec0a188cf041e04ac04980a724de0e1c4ea8823029a1be20f3ce6303ce086c9378e3a84373fbc732420f805606648ea8e66833349bc7594143a2da1e6c3c789ad0f4220f43f6802b119e0134218917d1f0a42c486e814b02a617e47318e7700fa39cc2cd846f1cc609c4053911f0022198431b84050bae050c317870508f216a45f685070b61050e2d5861f259610f2067c1070342013405d820f22da13fc3cd87a30f1e1fb406784311f0a42c412290dd04e2054c2fc8e7708de199431585ab08a21c82067c1a1041e45b43cd878f0056233c0cc926f020e04ac05d8483014e050c10d81c30512033c7044289a4de256c740421b90123acc4368ebe82870684107916d0f3e207c01588cf24de02ec90f8142841f49bc08381a1005602ec0538e75041e166c0e1821b1d7a46bc7808ec48437166c0d080a709624c5a107c1a10176041c107878d1dda169c6fb420f928639d2083c20f034202ec083878d1dda169c8b68ff11bed083e0d080bb020e1e34776916d200e39a2083c20f08da163408381a1005602ec319926f096e163c49e8ff10e561c248f280a7025606ec0d0804d0176086c70a8e1b0c86385c38c85fb115a437210dc39d0341083e08381a10056478c107917d1fe237d2107d26f034200ac8f18e7c828740e49648e13072e3b0a083c0bb034200ac8f1921f04361e6c3f6814324de39f408e81a11f0a083c13892c510f6127c0128889020d086e803916d1d4d083e0d083431f09050e90f81a10056478c937814322fa39f20a1ce1302863802105c46d0b1a24f4261848c83cf09fc0a989d4838313dc91441a1992e03ec01980bb034231bc0e08c99023a03ec01980bb20724b2437f8c8f055e325464e820f119e250463092831921070664b80bb0bf603ec01981e7038201643f486e51e2e323a0e0c0bb01f6070463741e7838217ec3038033086a120c04481e70436082c02b88cf0f2e45a42a0911b18c20c043558c80838300cc0d0c289192a3b942db8c6081f749bc64940bb81ee49bc74180f701763a2c07b8e9101ee16dc05381c31b763b946fd40bb81ee02ec6dd81ed01ee49bc05d81c101f60ba40158315071204742cd81a12162057c1d980592236466472143b39cbe39dc83185351d610e860b08fb887130134240802b0d2637ea18ac1ed01ee49bc05d81c101f60ba4026848100561a4c6fd86ab03423e14858898502be130473141a182c20682174c04d090200ac34984f705d23b2c6e9811d062a394402286ab0b923ad424f815f0d190c560b083b303431e3477691b103123ee207dd26f01ee3a0c96481ed009a0704240802b0d2613dc05d80f701f6365c6f0859b1e0215cc6e289311b963ffc9838dad093e4b1207dd2c903da01340e0848100561a4c07b80a7012203141c480451b320e8408e859b02c206848aa80fb062a0e621d0c4f71c4e15cc4988e110723492c941895709ce152a1c4c04d090200ac3498365209637b21b2c46f23a1070693781ed01ee01347638365017603dc6ee80c50382056c0af8e25124a39d20e0c04503da03dc9378ec7009a42c43c881bf03823b4c2288e491e8e16ac1238253238e421475741c183da03dc93789d71d8d02ee93781ed01ee00ac02681c102aa3b1c98181ed01ee00ac02681c124de3b1c05d8365a096397205dc02b009a07048f187910fde06fc3c68eeb01260d9405d8e250b363c341298ed31e023aba05dc12b0a32071479c80bb060e042c85a43658056478c3c881bf11e50a2688082890f190d1e23791a48457402c26480110cce08aa179c09105e50c6e857844a861f03cc6f9430b81ee37ea174c0151c310ae62fd89d0856711b429c42898fee3bb42418288854f169483e9076851315d427b8193132a48ac8714263a62e3a02119c0490b8212ac705422f81ee3a0a115c7e726210856026868f1df903e60f9814b01f1083e9728c7e8417255407b8cbe83db03dc64d41eb8d424af20e8c2830b6a372404d4105833e0acc0828161082e14140f641cf86ca42920d4c08f0bd906467ea83f9251105ae24081930b9a483207cc189202503de937801481eb05b48c540cf829a404a060c1990f05014e04484811bca015a00ac2570182014c00a80a70b362b544ee816b019e013401580f7079e3b1475f84870902070422e8dd1200a03d40c48e7702be404a07bc015019e00ac02680a700a6166c56a89dd02d603040c881a9183230746e78ea11d7a055427e91e304fa1e543c6879104a61f247768eeb037e0b5c03682dd05560a9c07c80f7068e404c09987a512a63e0a0d4c191002a033c015804d014e014c2cd8ad513ba05ac06081a90f0a07043ca878d0f2236f45dc8bbb0f923bb40df827d209e46c4153825300da03dc16e41a99d3e258c6e64191819e014c2cd89dd002a0304264811d0256058407a81a101f6))) (q (ReplayFast.packedGroup 6 0x121c2b480111bf2065c3bb8df2832f023402190368283120c044870121ae253c63640cf88620abc2418089129e3f0c0d38c78817731ec8888c72815f2944032d13b00c902b60378d1080cb49bc0378d0b017605040a185fb0906019402681ab00de02242188f0d0b661144128808b0fd610ec37586f31dda427c1238d3d1cea02b46818667015d02ee037926f03560b3411480f70176032e28884d3019e0c6a05dc0bb0fd6032c0a1806502823c340cb40bb80ca050c2418eed1dbe06243fc81410b0602ea045c08b1e523c32083c7bb0faa21ac41b8106832f0504937806f19de002c66e406580de49bc5b080f703560b3411481dd0b06079c27a84fd18660194269900b22f206ca032c1e709ea01bc0ee926f01ee06ac1668229032e1c8c03241e780de07742c1814124de30f407b8c43086217ec24180890faa1e6c41b8f2d0dc23eda0eec14100de49bc61e85b3086203dc62181ab18820ae41778c44835705040378c370baa0662063c4f709061c6420285730bae031c2a8414180de344407b806f02820d1c6874141a43a01bc0a08d06834301bc0d58d0a829f01bc6978c3d0e3203620a0c14101e601bc0ee8d0a8283053c90e9003028201bc05381a1055e079c330826904260b1451941e7829e166c90e90030a8a050403781e700de34520f3c7190ae609a41098a610ce23d7c95b8a5d14be1d1452041dd829e400c0a0806f03571ddc61b41a1a43a05320a7c06f029e15d4675414f8282029c90e82c5029d0666037926f1a15053e90e814d243a01bc36b84f719d61514241806f1162064c3cf881f0aae0a4c33085991595047e2fd8ff8820f18ec2ef874a811716cc59a400b8116002c2418107011713f42fd84830116091400387b11e71041e00787ae819705cc08f80cb020e00bc0a1845107a605360378d06828703dc0a0c06f1a25047e07b858709a6123c2a58f630ace06ac1154107a00603960378c3681972c1c06540d9809a0abc32040cf8cfe0192065c17300de342a064c0991dd2454205dc5fb1f6d01be07b913b00de160c269900b0992123c2a58011116e159c1f793111efa048c27840659e5a019426484d30b0622dc2b383ef0e5a4c4408b8f4480f3134c224406389a6047427892011e5a018c0328079210606ac07292c3117d025e85c81c0812b3abc0c98e0680430c2401080cb2082202a037c0bb034200ac067810700de49bc064809501b2047c4c088dd2532025a08fc0d9012a032408380cf0342013405d86330282050c6cb811f136d050e0a0843101b2068405d80c90bf6041c2db8e6706424aca0a0c09501b2032408380cf0342380c6e085b721163a9a06cc06f0342029c98b80d881f313d42d840d9819e03642db814c81b302540d0926f02820684037839c812b02ec06485fb24de01bc0d0802b0906029c2cd811d012a036402c8ff10386066407c82850ade22f206cc107019e36bc083814f012b02540838e69012a03240d0802b01763fc44ce40958a3204742cd80c900de041c06781a10176120c31981431fe203e438880950296057c2b581f51cf6133495b857301b102562cd811d01f20164937802b202602540c487931f723c1c0b089e281f3108c07c859c828700ac0a191af1cc5050e08e859b24de39940ba84f70bf6120c044843100ae116c3d187fb1dbe062420d81f11cde0fc438c86eb0ae61d32064c06f020e39ac937806f0342029c131406fa4de01ba04bcdbd0b6e3a7a037c10700de39a404b806f019216dc08381431ccd053e2db8e668287050c0648107034201340a78e630d56412c714414f8192050c0b08431020e068405d84830c6602240af90b120261e343c981891dda427c783876f10de18d4280902f1cde19845014143820e37bc06485b70962041c2cc8e6f0286068402680a7253229b44768e63041e0d0a0a1c1071cd101be237866523d603240d080bb090601bc0a192990326404c0ac814f0b6e39ca0a7c1a100de050c94c80970192029c2db820f009a412c7174143812e03240d0804d014e050c107904b1bc5050e03780c9034216dc0a187931e0e37c46fa8845259237f20a1c46f0056053c04a406f9bee025c06481a1009a029c037820f028501be04b81a11cea05640378451118101be0d08097009a01bc1458143a09638c2037c247034202ec24180971cea0564858878d1dda21bc15287930f721e440df901303121994064846f0056013417883f1028639240378fff0b56042c314862b17ee38c41d386bf018a4b6a0a1c66508de01ac0ee8571090d032606781a10176120c06481430cca40e40f38db6841711bc8f541e781261adc8098cdb0b1a447a0a1c107019e36ba064c107019e03246d7411f9b2e4a641058dbe8193033c6db9039019e06846cb92990cca047c0678db4812f033c6d981a1005602ec24180c9012e1e347768edf031216dc0d083a10281032608381a1005602ec2418633014e050c04a90130f1a3bb443781e709de16dc0d080bb0c66029c4248bef17e203240a041e79cfe39940c98ff11be5050e0f38142841f1aac1c841e7820e16dc0f38ff11cc9079e0d081419cfe050473e41439092041c11685b70bd2050c0af8e7c828716dc08381a1017618cc0538e751cc63acc06492991c11041e06781a10176401c3cd878f020e050c0a6926f0b6e3e148318e7d2532) (q (ReplayFast.packedGroup 6 0x54101800b017618c43a982691d3e16e42288f2d2016266452540bb8086002c1868ea6815b002c040c04302e637d2032d21f0101010e056809520e2019404a924f0086151c3c3900301ee0054101806f042602ec6218ce51a7634b40168481018102ee0218065012a400c2a381a102990256005806f1a19019600a8203014e010c0a6900301ee01bc1098269012a3494139897f00c902560378d09029a0abc0219003002a080c134806f0426029c07b827300cb0b1414d8a1480b722c41578064808703dc0378d1300de33ac0378d07001601bc15792c90962160c2c68d3700b634c200ac01500863cac04a40a980163a2a04ac0950086469c00580a701ee02a45f38ea9194a05ec7f7816f1c0a3a8c0758eac815302ec0548e768177046402140a980163a240548db90086132423d40a980163a2407b83e10086469c0bd812b014e03dc16287e11bf1025652880428103002c7444043808602b2032c79f103e1e8441e84830e3215dc0c9863d1ff1016e200871921c615dc3d087c9107a1ff416d85e70809010e005806f1a1a467c02180f70cc200ec2c691c500b612dc0908f41010219cc76e404381ca010c0a140539eda0aca021c06701e601bc0d090711a0d00560378cf9264600540378cf8802b010c00a800b243e395200ac01523f2002c71740158016029c00a921f1c9638f47298e57055e014c643900323a637a472382c503260fe447f8fbd1275014e0058e570eee38f2021c6311c65002e032830d00164b24029809500160abc0218065019602a405d806514a2325a065d00704a61e843e482db209a1f42005c0a9001602ec74740a5807e059c08080a48017010c04a80bb00a6019423889910016032c0b880cf1cea03648eb8da881b3014c04a8043132202ec06580cf1cea05c4032847113a638c2067c053034e16ba065c0a90086014c04a800b132202ec0328e751b6e03d464b40958086071428c80cb019e160c0b5809500ca39bc2bc80f708e20234053803f02fe027406c8daf0282441406280fd03ca15941d583a9070a138c07440d9808605ac06c805282d7019406785830086032c7378579038a11c40468519100a413473183fd08561bbc57e901b0e1e1a748b5415da09a39d206cc00b1cd5032e06592c91cd5032e05d8e6900a6010c0058be701ee032c6d740cf9cd202ee02181930aea014c24180f700ca11c405380bb055e4304331879f103e07040678599127d033e91d8e7a817701945288545008607140328471014e48ec8ee8e630376323c021815d032615d445989050b3239ba029c06501ee014c5288c9a80a7014c054c583232a019204ac52504b5014e032830d012a02a407b805324de3a92029c043015203dc0328eaf09ee15d40b5920d00a61c5c3cd879f1f261ee405d8e6302ba468435e920b03b23ac473786e507e216643308772817741347368eb0812b010c05480f7038a019418680948153062c06c80a901ee010c03280bb1dae065c2ba89ca8177062c0d581db0316036405482cd01ee010c0e2842b019e02ec76940cf80ca00fc067804d008603dc90682a70f3e05740a887b91b9603140c340bb80861004032803f01ee39d40ae86ef017637740b380c520ca271c4f041dba4de02a4067804d01ee127c0ed90291d8d076e24f926f0316033c026804301ee15d40c9920d0f3e1ee48de81ab20523ad20d5c0f700ca413474a41979db2413473d418b81b2010c07b819723f6062c408849f077a3a620cbc0a901ee3a420c5c065007e033c026804301ee3a348fd84c50f6a112c00e8e99030f064c15381db02963e7a06cc0a90b320364067804d008603dc93781870316129c9018ec68317480c75a4187a4de03dc032847123ae3a44303842f019e019c166826901ee1d8c021857514b23a0c2da88ee81b302a42cc80cf059a03dc021806508e24b242438ed30aea272c532926f23ae061c76540a9819e013407b806501b202a4964899b20163b2c2eb8253005e40a4228915b093e1e242c2877f109902a62c180f700ca11c404680a909a60502054c4d301ee36ec0218197080215e42c1854501ee0194238808d09fa05440c580bb114a02a43db82ab1f261eb427d917f02620dac05f87df0fba203443284c70e3e2ccc57b80ab1ea1065e06c8583019e013407b80651db2266c805831b1d9a19cc2d082512052398424f8297124613b20a0cefb0a221914055856681b30194067804d01ee266c9018e82819f019452881ec8177010c2bc815d09fa062c20a87b70176216a063c607059a071428c871108560ff47f1836e81773e4c41a40af849a0b52055c50f2635010e0328173018e181c07b819700ca11c40558043087e112426c84870cd2136c22085ab061606ac6f785fb055e094c80380d90f361e8438b857f0f922cd43b882da8157065c063830b015e03dc0558b6518e231d405d8c790196365c27e80ce817731d4218860709060194238808909ee05048eb80ba815737cc02681970616031c2fd8483011210c4992808b1e1a1bac3f58e6f213e16640558e02832f0c3403240c79bf2031c03286311bdd031e0d5830b018e1ddc1878df8818f0c2c05780c718da1ddc9378de6818f0c2c0cb81ab200e1e7c40f87a1107a37e496480c71bf906ce38c8920835702bc6374197815e31bc6fb830b1056042c03284710b06) (ReplayFast.packedGroup 6 0x4b243e84009801246fc064402d80123c8c0d3400982e6294414b817b053206ac07a824f052e0a6407580c907f209a4489842b0cc207ba002ca510192181c04a8203030203040168009000900b62d58ee304690026126802d04ee074c83d40058182060404a8277014a09340c8802d059a294410182690bf6181c08c84771dc6127c2d5907b105220b441788330ff206fc06b8f070f960824002820d05ba00240fc83ff07ea01b40ea810d0a6214ac34b84530f9a1acc34f4119846a10bc48b40c1861a030493780f681830c3401f809514a207b4060817f03e20272060c1952619025604a80c1061a065a060d1a701ea025652880c9023203040d38095023304640bd4095830202942fd8185037605c47918271160e224c04a41bba34e03d20c2ca510192060405281ab04a60a2a0c0c17301d502960058181014903063de81aa814b06148fc80a5018217ec0dd80f7032e3fcc0208271013906ee8fc81a7014a47e40c281bb03e309c498641bb813a01040c384510525061652880c8814b487c060804303e209dc986926f014903060dd8185051a3c8c05291a70182010c2fd83b0837706ec90f804283770aac0dd8281261a0a9a0ddd21f03750aae8d3921f01810a9e153921f01490a9e8fc800a852705ec528824f01920b340339046851709ec0c842898d4e26aa007c16901d90036007800d25750a162d9897d1e19098e13e80f484b71b1c20f425188d6069a123d091204909168bb90b08263003c22b81308003000498e423580020e6a117c001176108ae0008bac845300045d7421b8002353210cc00118b108560008c5a833700040cd421180020ac2107c0011b1907fe0008d7e83e300046bd41ed8002313a0f3c001175507960008d8683bf00046a341dd8002350a0edc0011a95070e0008d448383000462341bb800236120d5c0011ad5069e0008d6c834300045cf419980022e8a0cbc0011ab9064e0008c54831700046284187800235820bdc0011ab505c60008d5e82df0004625416b800235620b3c0011aa105760008c30829f0004667414d800236020a4c0011ae9050e0008d56828300046c1412b8002354a080c0011b1d03f60008c5281ef00046bc40f5800235a2075c0011a9d03a60008d7c81cb00046b840d98002315a067c0011b21032e0008d768193000462640c18002358a05dc0011b2502a60008d72814f000462e40a58002362204ac0011ac902260008bb4810300045d9407b80022e6a037c24f05b9019648e82d31269016e00e801301d1013613e80c88087010c64a804d000235ec603814925f501360008831192900de7c48055231600dc0ef823500f5010e64a800b00aa0b343198f9523de0b0c12091c48033093c2d140158d720672005cd6f0003487c04a800100164c8c743400181ee002c02d8e8b0002006402680152406006400090070f421f2400a8171055e016c937804302e611c4303800b1c26392c8eb89c080b7010c0008019221209c420c926f000200640268015240608ba021c00100320054026920300020064166806700b649bc04a80810b1e019200cc0430032066202dc0f700de00d69378d2c8033010c0008545002a03dc005806f014e006469a81c313b633d200cc0150862000402685fb21ba006400a80430002181c005806f00b633c4906879b0fda00d202dc015000216dc4ed8d968033006408e80150bf610d402d804300021514005806f014e070c7f88cdf1a46058404585b308a216747f986ed073e243a00cc0190029016e0218001009a005407b800b00de346468f926f0b6e17ec68b87cf19b1010e937830d1cca05cc02182fb000246c43cd87ed1e1a0052021c30d24de05cc2388001009a12042a2801501ee002c04480a71d563a7c70085fb086248343cd90dd0faa36fc27a80a4803317ec108800180320004240801501ee0224238926f061a010c0c091090b1a12dc8c58271194e327c2fd84312225010e00c830d0002002c89d8ca08033002c037921f227630fa000d26f002a03dc0378001012a16dc00c8c3d188630cc2188950803303dc0378d13012a400c17d8015055e43043d0883d1752175c8e2400182e602ec35b800b00b600045288cb0800302a4157801502e6120430381812212462c1388c7521d2010c00082471952006464240a981ee002c76089c3196d016e0b980bb0d6e029c2a281bb002a03dc005805b015232fc2d991bf2392242410c8906815302ec02d80f70302462c64d405b802a10c42388481011217ec02d81812212163425b82712225016e00580a9002a05cc35b84710016232c02d875909fe369c8eb8dc6817711c48ee40af8b66433a056c5930a9614f2054c17314a231da021c3f90085016e00a83f900b5020600a80f700de34b468b85fb029d019600a806f187a26c4690405b84f6005492481ff0f89010e15790e6802b487c0058081038a01940218015001602a4332866100b646fc8c591d3076a18841fe8ee312c216e473e405b80b6002c64a40a980b6002c64a81c501ee0194021800b014e450c8cb91d3058a0ff4215893b12e6399a02dc0f700b6010c005830d1ccd016e05680bb241a1e843e480a900ca010c00a82af00b602bc82692c91cf502ee05480ad00ca010c00a80bb049a0abc80387a10f9202bc0ae82cd23220b6c82683fc817749bc03380650086)))) (q (q (ReplayFast.packedGroup 6 0x3c42084c80f00e3487c64a8071193211c491d8c9100e2080c16681092426324a085c5990b8d042623886f5059a080c038817318de0fe437984350b761c44215842f160503f6989829d0e2210ac54d4071812640740ae4063a31e04442c592ff00c600240a7810900e203f4015825321f64b2479684d32016077c56a810100960c6c27e815523c619cc3c88793037e3c1c036810b06d213c426a849f099a3d9487f852f0fce04da038c06313ce463c0318009029e400c038811121f6225c85887931e0e1e443f781c109fa00cc2c5811d2592134c8059201014e13c426a849f097a13347b284390a5614bc81187e70bde04de372873902c501c68c780630012053c084845104a600cc08890fb026e42c43c881bf00e2012c79641378012053c0aa81dc8213463c08480f480c7018c8c7810925fe03dc80181ed02e6053c22880630212463c0ff811125fe03dc87d81c304c605544b881fe80c743ec031918f03b9018e0dd918f02e6053c09b8edb0f2a1dfc03392ff0212162c0e981e70456047412984d32016480479684f10bae12f412186c110ea17cc46480630469074e8c78173029e481c09b41bba31e05cc0a7813704fa04440aa92ff01fa04742d989e50c2103f680180fc826f463c97f820f026e11440dd4137a31e4bfc0888173029e055409b849f240104de10781731f16053a084d2b503de080409b9231231e400c0e98109029d07be09b9231231e11ac238814f2006074e10c8059192504de8c78137256a463c9189317034d04468c78111001506f6019854c8377400c10c41b782fa0f020cac35711560dfa0c8c489255e136403a418ba1623f947f341098212001410a41858c0e03ec0e2818518c2062c10c815d0cc2029c1a3894901b1062e0e28996830b07b4652846f01721222084c009043102e603088530dfa47bc084855c80533bcc95a91a30052467c2398615030900a623a8ef324b61bf4047802920a602e42438601234619f426c80cd00e902e60088615204e01d2014cef300861bf426291a30bae03cc030808f256a31bc785847508c613d40c280750882127c014818b09b6004433286610db2135c25c81910ba6065405c82a5036e31046518f19191106de2ba81b704e218bc3729193188620e4622419584d204ec0dd81b7032a164464741bb9882056c8bd41b784d209940cacc43042606cc6224191a4b6177489882f307ad062e26c8486830b496c2de8f1b0afa177433e80b7066a19ec0de418388261f4a0c0c33b00ba21820bdcbdf07d21292083c7190bf611fc28c84f70ae61bac46988d71682041c77c8b3a82bb00240ae416f88e206c45ef9241134a02da0b6c471247600fc1869326813f1cb40db809e827f052c676821c811310040e28089192a479c13286ef0f2a1e4c24f87c90f7249ec16c9291049e0a940c480b702de1b9c925818a8247479c784920a811303646638cbb23ce018445040818246436203dc207005f1a1c33b802f027e09bc23785cb02da01ec237817b011101ee137846d08de04fc0c18081012600bc008919700f50226166801106620c941179273011105ee2d98011131505b65b4802f06620c94166826d0cee1a1c09f826f08de172c23681830102024c017801104a605b460d8bcb00f630542cc857514b505b6228920520be45c45f0408984ce0812040c32f06620c9419982c90ef901ee5e58c15183e309c8068b8a805f00bc09f8be7059e063c0f3402f8022123c19786830e66166c2cc802f0452020403d80890e3205b409f81e6805f04fc19786830e6605ec0178599180500be2cd8bc505fa16342cc859b0ae20044198832f064a0ccc18182cd080210b49428c21185613dc0c08e2316f200bc8a28b97129225344988bc30216003c6084181985630842b880110d06139458286e50a66251c33a8b9682f704fc2cc859b00222f3c60d8c2f059e1d84200817b25d22bd20bdc13f0b32166c60d8761185e0b3c5e78401093e388c5ba817188a225720b6c011059e1d842008b08826f05cc0a74119a00649bc07e40cd8ca2170a058c92d15361d0456040ada25602d429140a188da02b4334408d866e02c42018861026e08ec013402d9e1600b201bc3ed0ecd00b6004847d0c0e02340168601100a033473a8f2b0da611a436d80a10c5e153c1488a650cb239ec01b8269044e046473c8719128a058e5228a7f0e8e166c5304119805a0334795860108fa023423486d30142153c32c80370c5e0a4411382690c0e29942158df107fa244a050c0a100590336300847d05321bec31780a19e5648f204ad1b706f20f9c05c402d805a11f48cd402d805a02540508f2b0c62089c1348e71192203062288914814346fc30c9144813f0fb405b4095801200b42ff85fd223a46a4050816d00263c74059809508060424898844e812b4534004402d88fa0234234802d091612643428659063500b623e808d08d200b404a80c100124534004851710a6002423e813b013e004c970403780123e1c8c5914300aa3e5401b80cd02760cfa06bc00908fa058c8e78516818311f414886651e0218ac31685991ea9025600491a9014205b400985170166156c2b08f010129010e0218cbe812b267c004402d95aa11f404684690746160c28b40098c62002401680f5209a05cc075809508a24b24215895c814b0234047814e812b) (q (ReplayFast.packedGroup 6 0xe8068575031a451c0ae800311b21e343db881d017a02fc775800d03b2495c1e688690fbe132c2aa4011803232640378c9700e6215409b81090de60044637857502b9004609b8073112e006464c837b008e326c014807105422da40378c970022042489592f7016a3cdc19580af193a1c440488261032a31fc2d5926c815f006464c8047193619749844047826e01cc084808724de324c0de80af0135010e00880570086324c2358047087d02b614f88e8814f1e343c98eeb0f721ad2039cc95002303ec0398029191e015c07c80a7193a04dc0088c6f00de325c2368109129245a463087950f52492c43e85f9250231fa017c06f005d004607c80d9224e00445b580ac81f3036402b8019022603e4637411388da015c635813701b204242bd8c6101321e4c3dc8105260201bc64b8feb193904160148c8e81f302d4980846d011e1654893912b02ee4bd400885090e1a19bc35488f481b3006464c81370212021c0378c9b192e11fc9378c93086216cc65690cf029603e2057c43100de00a43ca878d10fa4aec6518fd51ce9010e21a802900e2010c6578c43194e09ec379815f037a026c3ca887d2551029e2c9906a80af006464c8057026e12cc64980a7093e16cc4c1408988fe468c40385d7054a4b6202bc0570976324a02bc0890086029c24f806f003201c402b8cc9198a310c13e826518de235410a80711886010c014810b112d015e00c8c99026e02bc24f8089008601bc02b8c96815f0224021806f005201c40578c4101b2056c44b810b18dd02be23f8089008613dc053843100e204140a7808704fa02ba082c071020a30da085c8af227a067c90a41058112010c0ad8897260a31ba053c089093e01bc014801900e2328c0f68b6f18722f9c6528ca708fe12dc02180a724de324c28f80571902052c0ad815f008a31bc0628e63033e059408985f50351029e03780291946006465280711872225c07d805789ee11fc2fd8087086200cc02b92bb14ea1e5c3f5809b0c1210f2044c9cd026e127c04480a7020a12dc0c941058032086401481ed04fa01bc06c900d077a31bc40c879722d20462044c10b026e04240828c6f00f6127c23684b3096a12a4649807716d6180c3d48c610b660222085c137020a31bc24f810900de325c1328c94821300a400c888f193104162cd8061091e113458b91ad226502960c192f6811301bc0148019194a330c4a48cca80e7006464c40498d962c5c23584490322468a018c6df06f100a6014921f192900a60648031031e00a2018c0c916d62da40388c3702b6225c0828c6e805301c461b802918fe00c400c8c9903a2326a014c0191932326c2fd8071186e021c064808f16d62da40148c9308d608cc024810b160e171c3698c9d192e26f470585710dd61c6446d849f06d900a60648071186e006464c807305de45340d14019a43a0064014836518de01c461b92c9193a01bc64b8ef3014a010c27b8c8f011232440ad85770802006409489490f2631843dc91cb250502960378c97259232741b28c6f191e01c461b8b6b16d211bc0528c931292162463040a581e60062044c6ef04f2058a037d14d0191014e0d884a510c60512014c0f31925006663f8029191e006410182690cc22082014c0190b323c0200cc071186e032402980190cda323a00cc05300c6006464a813f18de09d4014896e80a7014c90e8c8f0c66080c134846f011e1b6464e8c970e32093c49040539de6326a00cc76920e2323c7ce8c6f08de0064008813700de118c30085ff0c2e2dac029406f84ea00c43d4857b013600a63ca87c9038201ba00cd071003201c40dd80290e12227c92f86010bfe02245b08b5f00a50226838820304d2323c13a85488053080c1348071187647dc1138a208033032490e80290062006464992b518de09fc0ac8c8f01361e543e483f900dd00a6038814f1de64874038801919264ad4637837b0406323c134821304e60fe40148c41030a10ac50b8109011100a62a2802880330dec047820308de01c400c85b9229a48746478ef304d2084c13980a5030b198414d8a20814b01c46218c41188a1b6438c8a2714f21884535401988de00648e88c6e8033071423780192436323a00cc01918dd024664e85db192d02266478ef3037618640e18c9d04e211bc0388c6f012208546218cc5011e15dc23481850a16010c044812281233bcc0e18c9d00e20244620871908de029436c8969076a23ea048c1c3191e3bcc64e8c6f04e211bc0e980430af2479c3ca87930f921ff43dc927b192e1c6485e874f18c217c404886d912ed074e0dd81c3191e186464e8c6f04e211bc04c87930f721ea463090bd192d070e0dd806318de11bc30c9073030906ee23781bb091907062008c9c8213018c637814b0382010c0ad8108838311bc84c861d0a7d06ee2c181ba821301c40a78063021231ba0ddcc8f03763274956820b18dd06ee64e8ef3256e323c038820b18de10ac1da829504d206ec6218763198a15dc52d89b30b1a056c02141bb80e230dc0dd919f008506ee0ad8979192d058e2bc815d82b62714296413780e230da088c08f08d10426038814b02a233b461940538b1a014a07ec375035e0f9405b407184be3c940848071022205cc238923b190e322c63782cd190620ec37983f901fa32342fd8893234a3222088c0c90082) (ReplayFast.packedGroup 6 0x67c2cd884e811b487c90e8e890a32023c049808d00a6025c040c0010b32199c246845f08ba01ec02e921d00e614ec7b882bb22ba00741a08f2f04b60bd40fb808080a7000400385990cce01ec02e806303622f7c9288ced094a014c05b813d075a004c12d81b8812f000404685990cce01ec02e921d00e614ec5fe809186823cbc3639030811b00040478519243a01cc29d81150022025c048815b22061e4c3dc808d0ae2160c04c873123461bf442985dd09be0624339867f03b21c2c1f8876d1d2d02660c78000811b000404b8091243a01cc0468001022a00440c787310132171c76a8ec50af211444b540999d2e15e44c487191d29025e000807b243a01cc29d819f0b36213c5fe902a811b06c40464091a43a37e2047d21d061a3442046c0b7057605ea040c2f705ea071c151405d800201740d680b280f31bbc23f80971f2d01de429800080e7000415b81af016d015e21b85b32141013e000847122920c64051404782de0002021cf3d09463442019cdf90f3233aa017c25d010100a68a68000801701840004007811e0002002c27d01bd000e3e182108003002c000913b000d000677980a90006011c021814f006600a400586eb0b6600140178e630002057c5d2886c805f00142d9800b0dd600cc017816702b6098c5438612805f00142d9800b0dd600cc031900301d2004427b857308a23c3429487f3093e21f4962804f0c2500162d9800b0dd6252a001c0470086053c0148ef3000a002c93780bb1cde00bc13e891b0022400c01c812102d6056c7d680770de64a9c28d849f04ae3a4c94780030435010e02380291de6001406580a9007e05cc00586eb0b6629440088f0d0fe61fc443e8f070c2609c404e814b02fe3e5c18e80730eb6059a014cef3008e0c340a79317001344ec0084005800a1664247866101510016177926f034e010c0a7800502e611c430385990016477491d887103b613f42d980290011013e13e8283032d010e89d800b000e1974008859904c63e143c887ef1e1a010a017c0bb0b660402005d21f001500a62b884888013050c067814d11220792003c02f01ca0524008804f0012053c015808d005200bc0038057235e01e40c38141050e402c2e78222811b0044004814f005200bc003805701d22c1c07b40579e1a2f8c3fa80e90f2e018c8818166809f00240a7802904b20522003c149005200240a7825900520524004814f04fa17ec0088edb0f2a21f430681990b5a00240a78011005209f47e98009029e00a40088edb0f1a05242fd80570866021c27c87bb005e09f445187951dd606843e480750f261ee43c881bf0efe00ac45e86eb0de21e5c027815b07ea0ffc445863905a201c40fd806f0fb21e9442887b300da001c03487dd114e04d40cd4069800e056c27c86c30646125429081d700d217da036c4f9086600ac043806d0ef20754249866a80eb0aa412482d680af0524004802f029e0044014827d0bf63b6c3ca81a110fa18343c881bf107a1f2401588bd0dd21bc43eb881b10ce015c15682a9009e00ac7e9807185a201c2027c02f009d01ce73a80630255013e02780ea80e30ffc3bd806f821a478202bc5fb05b20f4416b404f80c60392017c011029200240a78029005e011e93781a680870944243402f810e10c495d92b2805302a49648047005e00440a480a9005215140218f670e62032c38c81a708a225da021c46f0085011e0178011029202a4014846f01e609a49648043819615141b086d9008603d2017c0a9008e0a3c00881490012053c014866508de13dc015807b207203ac880815b0aea1e3481087f70dca18a431692c90c0217fc017847f0992033418d88470201011e05492c9019600a4004814f002215cc27b802b126206aa021c253036500be218847f09ee021c3dd80cb0bf224c4316828f035500a6054834701c9007e0279181108100260a48009000a02a2008c011019100662dd8fac802301cc09b802900222dac03a8c6f02b60424037801900ae05a4082801f013202dc3c981890f7200bc6618e770aea3e8a017c01100ae05a40828073026e00a45b5807518de056c023802f0085007e014801f064e0ca416182a50032004402b816900e604dc5b5807518de056c0178e7707f225ea017c073026e00a40088b6b00ea31bc08480710032015c0b482a1018e1974499401f80222dac00f801301663c740178b69116900be02b801102d2007c00980b303d200a45b5807523de1094070807100320a84039813718de056c1be8e77008e32ba00fc02900e20064008805702d20a845b5807518de04dc084806f005e007c046805f00ba140c1a0849111c2073447e408d811e02cc78e8503057a023200fcb6b0022031404781030122007c8f7823681230044030887680af00440628057015a37ac0788303012102b60398137005200445b5807518de056c084801900e202b2048c01100ae2dac04881af035a01cc09b802900ea31bc0ad80c50212023c00c80710a06017c78e86d5015b01140564091818a02cc05b8e0d0026017418283e51bd606a203ac10b233a067c0b085f525ed00465b5807300de215409b8897021200a400c8c97191e326463080111922000c637817500ea15cc4688c9c80eb006464c806f192e01cc09b810900ae024464e86eb04c249942d58075192502460ba859f11e1))) (q (q (ReplayFast.packedGroup 6 0x2b615f80008153003c21540a3801e10b204ec00f084d026e00782a08133003c7324097801e37ba048c00f04cd0236007826c80ab0154000408b801e09a2013c007004d021605b8000810302cc00040799e3a0002039c1a500010176471895d00d6244a02cc00f0cd1015e37e800080a7001c144404f8002003c1128faf10c10126000800f030100f60078be8806f003c19483350859005676880151a7d00c60038001110600dc05b402f853e003e01880532072003c0178ff1010900be0008053207200c40178059007a39dc007807304e2026429d859b00ba018c166822d1d2a2ff4815841d109e09740c482f90cce3a5c7478079009d00f6000810f00a500be000800f04e2014c29d92b500ba0b34116802f007a2fc4815825d097e10441888125255e3ed4226403d801e00c40248053256a22a2017c00f00a64ad481c840b0061003e0008053256a0174018800f005e0164040808b034a00f402b880902a6449c79d924d177a0bb404e4057800200f401880810296014c01780590a764ad42cd805d059a08b46058056811702040a58fb900a50206018802f00a6016404c92b51d060004018802f022a0044015809b0f1a1e5443e808100a6016429d92b50b360174166822d001e11fc2fd907b03a216ac92d888d2056213c0c4808b1b4a487c25f930f254e3732045ceeb02624962040c053006200bc02c92b500c639fa039c00100a614ec2cd903900ba0b341168031001e052c01e8e7702a62efc02bd043205500be01780532072013e90f8e88805f0004018805320720454008802b009e055404d87931e0e015c33380490a76017403182cd045a114445c85e10d9a127c2d58073185a00bc72d407380a640e40188ff11cee211474b404f80ae199c02480532072018c018800f1bb6377c3d38ff11ced00be017902a8093014c81c92b51d0100f60008053059a08b492e811b0df900c60188471007a122c0008853001e013c0f180b8807b4654018c031243a3442018c053256a0c34000805300ae199c04c8063001e045400886f7006234bc6a08ce71a7a10c496e4031800201841528053013204540088031007a012437586ed00e6047c41b87ed1e1a34840be8d2680e734940be8d348093000401e803100a6018404c86f7054a0454008808102ea01ca01ec00100620b34029822d24ba018404c86f7054a0454008803d0092020404588151a59022e00081150022022c08f89bb106e1e0425f40819fe6183c69688290ff2047a024c001007a0b34029822d24ba017402b806105be0b9403186070132199c398800f022a004479b804907020d541a981f50b2a01cc388846080e7181c04086a2809334840458d24807b00040298057059a08b492e806105be1b943768d0906264982018c001000e0b34029822d24ba017402b806105be0264031800f022a0044024803d0dda11b42ca8e75006206da030cb1700010176125800080af47c4029c00f008d0126694808b1a75011e4cb8000807b000432f8667022a00447498d3b1a621bac04580491a51008e8dc8000802b00ac123400f801e0bfc33385991f8e014a007c00100e6008c00a807b0a761bf41cc84d909c2003a011c001243e011c00a8091007a023403d921d00e614ec2e38099091e02b439891a310a62c5c1cc85dd205a0b7c17286730cfe12fc3858057238222fc01140158002024401e808d243a01cc90f80470e2202a404b8099091e02b40578731002a067c05b82e501450056000808d007a024490f807300ba011c90e87110152025c05680af01321cc4247807b0a7600542b483410d8a018445f838f01463c7405b805b02720372051c6ed05be02c444c8d0c80c3000402e853b00f601cc2b48341091e13cc0308b17238e0b94171887701ce0d8a00ac429002a045a04bc001012e14ec04c80a2813b0bac04e40af800204540088eb317c6348a04bc59b00e6023401e8091243e011c90e87110152026405680970e6210a4275876c812f0004039805d00f6026429d8097015e496c0e340af800203542ee823d09ca22fc8ba40978002023401e8091243e01cc023921d0e2202a405680990e6214ec057809709be1bf2057c001022a09ac1af8357160a0b8c58b40978002293c04b8a4f090a0004582921d162e0b7c07e8461071a38aa056c001022a00447618be31a6d02a604c8049000102460488000807b000401e809188e214ec8ff9145009e024409d811117f6468a048c001016602dc00982df0f7d00f6000851900a648748d1818f0a761774339867f0e162c5c78d803d0dfa137c27084d900ba01ec039925b0682023400792a70691003e189800e811f23ac36788e6807b000403d805d00e614ec01e925b068100f6000848f0a32014c90e803d23462c5c4ac9132807b0004247803d0002023c2478519008e01cc0298099011a487429d8091014740b48d1409d800214ec172887f1f6a3c72048c0010122025e1728b16812300043988b17054a00042e381150022468c2eb809717c6027404886a3097e1d9204ece931d9a386c2fd847f0c7e20fc88140979a2a1bac04b8d29020e34b204bc4510b662c62048c6eb016102060458d1280a70004023807b00ba4874039853b0cce166402980810121014e3378679262a40d42234047800206c40238bdf0b06129405b86dd0576014c71c408f8002) (ReplayFast.packedGroup 6 0x1ec088841301b10066008873500020474004802302ea0e541c7859b00960062011c01100ca1cd407480010b36002404e82e706b6006608a874310e50046000859b00ca1cd44b281188003037c90f80650e6a000409f8023005e030c00880d509d613a405f848f0d3a1d743af862312ea03c400981008023000439a813f004600bc06180650022122c247846f09ca006405480ee8033019439a8803243e4462008c009002e000439a813f004600bc061806524de004402e840119d6006405f84e5117e030c004801701da03bc0a5801313aa01e43ca82a51e1d006690f86e50d3a1d743af862312ea023c8aa8367047e00646ca402fa43e019439a8583199a02fc2a5875d0ebe159c26d84e301d9008e39a800100ca00a490f86b900f649bc061803101c611bc1ea80ad022e0c7c04d802f06e20c1c27284db091e13541e5864b019601e2000c0650e6a014c000803101c611bc056831f01360dc4023400180a61aec032807b0e6a160c05a806b000202ec0748037075e045c02d84f10aca0202000c73500a602d403580230b06123c0328001058e027c051856509e2036c27640a381c203ec042406b81360192000c0eb0b0600040664053a43e019439a806b0146067448c85830eba1d7c31184850186014c07880a9808a00ba051c3b7015101ae004807b0e6a12bc3b680e9006e028c0528117025a01ac083413f86b602ca08cc0cd022202fa06cc0630d760362088c063006211bc238809a81b3036407140cda43e3d5c88f87108003487c1dd83bf019a01ec35d80b50da2000438583d50e521a9c3528341005e03b41ae838a815b0fbc056808481d73dfc47b8084817f02fc4b489670e72257a05fc0bf13421d1c4c440bf8e761d044c34091a43e20246938cdd02ae3482008c21700f61ae41af803300220242032c0eb12720194493873b0e821cfc4998937125e24d47b484eb017d019603287350166029408c40eb8e6a03ac055c0ab006103ae032873501d6249c08880b302330d6405f40eba43e24cc242892f08de1d243a38935023224da05fc8e1121a24a40358082815702ac05f8729090e03ac3258563010902d623780ab017e2b52032d21f00f649bc39a80630142026409f89390d760d140718031016a03642379123126e103420983c3124e0d441aa874500c904fe38b859b027d028e19683390145050e03e8cea82830ee4054413f925e24e439e87410e7224d4493861b126d04f62da8e44827703946754137800e0f22083c0a5022a237a079c2a500c1034e129812c8193017c02a912d1f5e0d4403340c18b3237f2059c0e90145029607480d281430d9409a84510b360284019835d06be012c072814b007e3e2c24f84f2814304d408a80c0809700cc1ae8fda807f071401d403d85ae3d1c152804b00f100ee67580c9026e47c2019c21700cd003e0078271007e1efa007c03b01e6003c93780fd007a0284744807b17fa004405280330052015c74780251b720454228818d0f55029601d80f3001e00f403d8bfd014a0322050c0f3001e00ec01e8bfd00f602cc0199127020e0282059c0290166163c00740b381e649bc07e803b007a02cc74b8e8f129216dc6dc40b381e600ec01e807b016604ea01ec07b04fa00f409dc017002100ee01d8d1082732924578835700cd00ee93780fd01e62e0c5c2809500230154046803b0022020204ac0950219041e05a83d5020d02562eb811a800f001c04a413780c2192408640af86520c9c057408d80aa01e203fc0f9009d00e602a8039010201e4008c07f06ee0042033c0670119022e033808a8023405c008407f80fe0042041c083002104d68018010807300e4008403b8076004202ac055002102e605c83a48247056c09141318316005a081cfd3002d031644380168187031406140ab8156040a095c285002d04a63de8016824b217c04c41219206026208fc5970131046e08a882682331d44358411584a6005a089d26f184504461f180d386ae028a012d24b09ba4a0a00bc01700c2019c04c843500ae04340648ef30c92022c217848f09be293a00bc01708de034a00bc00b019e018404c8435045a032490f8057021a24ac32485d90c9e273424780dd0b36137c02381110e6e044c3448017004a1114463411381ba4c7c39b87110226051c1d3891882271cdc1dc89188187007406181008223114404c40ab8156000205fc5590abe02fc04240e5808205b2071c9b90e3a021204cd26f0131034e07280c8817b19644d7409f878e0f1418b802e8087038c069800b021a173c0134041808202f2007c00f008500ce0078032800f001c36f4001813e0002044c0890001043e0078861000104368d180008143003c05040a5814a000204ac095000102ae00380aa8217003c0f54109800e1daa083c5230001041600783fa8207001c36c41018806000207fc00f07f903f600780fe81f7003c39740f9801e3e9207bc00f0d4103d6003849681e7003c23340eb800e0dca074c4910001039e89e800081cb3ea400040e1a48e000206fd01d000103760078e6e81b34bdc00040d582060002067d1ef000103360da800081971b8c00040c9801e4b8c00040c7801e452c00040bf800e193205ecf11000102ee00783b4817346b400040b7800e1b4a05ad12b0001017e02f80008167003c60440b1800e11a2057c00f0585)) (q (ReplayFast.packedGroup 6 0x181c08685d701ca001c0118000800f000c30380e50992007c0118cea800b00140018607001d000600190d500010016003800d000a000c303810d0052175c08a811b00421f143fb87f90026004401a800b0aea0222009c059228a0002008c4710de900360118002800f000c01180030c0e0394002810d0052175c08a811b0042000400587c7004e13dc2ba8f931002001a002c003012a000c30380e50132000c0118880800700340508005259204542288061122a0b84001400d800a4b24006400380062572006d26f0021002e9378d28800f49bc6904001a4de00046974005800600140078102800b0394014921f0002000c002810d1a7e1664699803b1a7215d408a8a49047204e2002d26f08a234aa001d21f000200341f88009002603fc15a8003000a011418b800b0992015c01484d1004a3a4c00d802b000e3b4400a885d1bbe15d424f80a6800f487c03d846f000e1c1c00c4007862e001c852401b8002487c00980291d26003407f800500ae009426284d1062e000c15a8d371a7e339c2ba846f052a006c40e85531a8217f408480bc803700340a884f70aea0fc47c987ad0a5a495c37281ce800b003400980ff056a00140008d14800b00049378e85000200140ad8e37048a0022002c001243e0374004926f1d86239472c40038002003400980ff056a00249378003012a34ba001d21f0002004c06e8009022a49bc00683f507fe00ac13e8edb11161e543c687910f260a9443e87f7037e1fbc783806f1e1a3b0c6148c2502b6015c0148085098a3a4c0c4857509ee091c09181cb000a00b42aa869508aa000c38d860d10ca219c2d6881b0f4a08c40364013801a00248cb8661002e0fe403082a50026006c00e888b24de0254690401b8026002408a8061054a465c32e8661002e0ad4445801b24de1f1c3e287ed0ff23c3408680291a5a175c5d48d2880270184152800d0012465c32e8661002e0fe42cc926f1d0239dc009800f0189004e90f82b50012114408a8d33005234e42ba8a49002603e200ec00924de0ad4020801c800700341fa83ff00a2000a002c00104fa031408a802b001a44043c881bf00de1e4c3dc87950efe1f243cb878d010e0fd41ff804d0bf600140e880750de21ba42d680710d3e206c0fd884b086613e403692bb0f7618e4034402d8dd20d2a013c05709a2166403d865d0171008e13e80f30189007673b8017011610bc12989170b6604f2008c0011d0900360008011014249bc7428011026a00441f8812f002249bc05086571d02487c008806324de02841f8859f072600740118189029605d404c8f790f2a21f43c68eeb1cfe00346e68eb309fe04cc1c19151004e3b02006c01124de02841f8859f072600345de801e801b0044031926f0142195c1f8859f003a008c0c4814b02ea02644c28f790f1a39fc46c800d004e044c00f40278022028400e8657013205d44c280930cba026c4994023823a07ca010c0f305ad007600e81730021007e03b80730016033c030859f00f604344e682410bd622143638127008613ca00ec03f002300741bd801f002233aa00fc01f24de37ca00fc02f003e01f48b48791037e1e543e48451022a00f200fc07b178e00e200ec0970002030400e80011bf900766f883f707e60024247921f24de37c4330865d003a387c70981291c4100766f8801f08a2007200fc75b24de385c70c8fd510661e5c7c2813a803b1d6c0958bd117a604540728ceb02be072400f81308037003c16b4013866a0c9c0334011805a0392000c00104e20044007846f017a008402a808d019e03e4009808309d61222009c00100260074010801b0119008600b87350002003c23780ab0022004c00e8021014a04fc0694021802e1cd4000800f08de02ac00880130eda02fc275808b04a6017448f873b1241007693780a1001e008c88e81211c59004e008800104e2004c00780bd019201e4067804500fd006e008800104e21cd4007846f017a02ac05780b30ed9004e000827100221cd4007846f017a1714055801d0036004c10f80790102043c0578021006e03dc0f080e7026d008639a8f65004d007639a8001001e11bc055801104e202f410b86c9021e015401983570ed9006e008800104e2003c05e804908de1cd4010810f003a3ed445f803101d20d3c00d809d10f602ca018c7350156009e008876c80430004138800f0e6a11bc2df85c500be0cf419481fd00f2009c7b28221004200c405087350002003c23780ab002209c405e8f3324de0c5c06880910216049408289108063171439a83291eca038419e846f0156004403d8037134e2c1428686150161004600082710022003c018805f067a0f5410b804b03fa011c027404b808a0042023c46f016e01ec02291b3093603d2018d21f0002003c23780b70e6a09c400880311ed6122a018c3db0192043a008c00900620044000801702860004007846f1de2000401880170802004493780230e6a05c401b80c68063487c000800f08de02dc00882710e6a1efc8f4802d002605041a6837b00f240ec160402f802e0022011c11f1c59004600082710e6a0044011817923d1008e00080a124de0d9407e4019a0b20422008d21f0142018c138926f04aa1c4423791eb016e187c30b88cd0162042406b80e7225a1a62000c73500ca00042cd8011004600641db80cc8047) (ReplayFast.packedGroup 0 0x2400b80050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25230 : (runProg 6 (evenMask 217) (s25230,get4 s25230 0) p25230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h56 h72 h74 h85 h99 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u108 (R u104 (R u99 Z1849 99) 104) 108)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s25230 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3706,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z878 u85 85),(R Z5188 u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1626,(R (R Z6444 u21 21) u85 85),Z1626,Z1626⟩,⟨(R u101 Z2734 101),Z7428,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z4006 u8 8) u72 72),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1113,(R Z5421 u100 100),Z1113,Z1113⟩,⟨(R u37 Z1973 37),Z6794,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2940 121),(R (R Z7594 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4773 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5739 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2294 37),Z6953,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3199⟩,⟨⟨(R u74 Z715 74),(R (R Z4882 u8 8) u72 72),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1503,Z6048,Z1503,Z1503⟩,⟨Z2465,Z7116,Z2465,Z2465⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z930,(R Z5323 u56 56),Z930,Z930⟩,⟨Z1651,Z6562,Z1651,Z1651⟩,⟨Z2792,Z7477,Z2792,Z2792⟩⟩,⟨⟨(R Z296 u72 72),Z4186,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1145 u85 85),(R Z5467 u100 100),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2139 u10 10) u44 44),Z6823,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u121 Z2975 121),Z7647,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R (R Z4798 u8 8) u72 72),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1363 27),(R (R Z5785 u56 56) u100 100),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2341,Z6982,Z2341,Z2341⟩,Z3239⟩,⟨⟨Z753,(R (R Z4903 u8 8) u72 72),Z753,Z753⟩,⟨Z1526,(R (R Z6118 u21 21) u85 85),Z1526,Z1526⟩,⟨(R u121 Z2516 121),(R (R Z7307 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z980 91),Z5366,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1761 u97 97) u100 100),Z6726,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨(R Z2830 u56 56),Z7509,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z429 u10 10),Z4594,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R Z1195 u85 85),Z5508,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u74 Z2161 74),Z6873,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z3052,Z7757,Z3052,Z3052⟩⟩,⟨⟨Z665,(R (R Z4820 u8 8) u72 72),Z665,Z665⟩,⟨(R u91 Z1393 91),Z5852,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2380,Z7036,Z2380,Z2380⟩,Z3274⟩,⟨⟨Z775,Z5093,Z775,Z775⟩,⟨Z1547,Z6286,Z1547,Z1547⟩,⟨Z2577,Z7338,Z2577,Z2577⟩,Z3495⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3880,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1029,Z5402,Z1029,Z1029⟩,⟨(R u101 Z1893 101),(R (R Z6766 u21 21) u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u104 Z2899 104),Z7566,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u74 Z502 74),(R (R Z4736 u8 8) u72 72),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1232,(R Z5676 u56 56),Z1232,Z1232⟩,⟨(R u108 Z2256 108),Z6927,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u74 Z698 74),(R (R Z4853 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1430 91),Z5956,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2421,Z7085,Z2421,Z2421⟩,Z3302⟩,⟨⟨Z806,Z5146,Z806,Z806⟩,⟨(R u91 Z1585 91),Z6390,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2650 52),Z7397,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3713,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z904,Z5213,Z904,Z904⟩,⟨Z1636,Z6484,Z1636,Z1636⟩,⟨Z2771,Z7434,Z2771,Z2771⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4026 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1133,Z5432,Z1133,Z1133⟩,⟨(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104),Z6801,(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104)⟩,⟨(R u121 Z2944 121),(R (R Z7620 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4780 u8 8) u56 56) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5749 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),(R (R Z6960 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3204⟩,⟨⟨Z724,(R (R Z4888 u8 8) u72 72),Z724,Z724⟩,⟨Z1507,Z6060,Z1507,Z1507⟩,⟨(R u104 Z2469 104),Z7131,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3357⟩⟩,⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨Z934,Z5327,Z934,Z934⟩,⟨Z1655,Z6567,Z1655,Z1655⟩,⟨Z2801,(R (R Z7489 u21 21) u85 85),Z2801,Z2801⟩⟩,⟨⟨(R Z321 u8 8),Z4246,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1155,(R Z5472 u100 100),Z1155,Z1155⟩,⟨(R u108 Z2144 108),Z6829,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2979 121),Z7675,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z611 108),(R (R (R Z4803 u8 8) u72 72) u100 100),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1380 91),Z5805,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2350 u38 38),Z6996,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3257⟩,⟨⟨Z759,(R Z5069 u56 56),Z759,Z759⟩,⟨Z1531,Z6128,Z1531,Z1531⟩,⟨(R Z2537 u97 97),Z7315,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z995,(R Z5375 u100 100),Z995,Z995⟩,⟨(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103),Z6733,(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103)⟩,⟨Z2839,Z7519,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z443 65),Z4630,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1199,(R Z5555 u56 56),Z1199,Z1199⟩,⟨(R Z2193 u44 44),Z6881,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z3100 u116 116),Z7762,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z670,(R (R Z4826 u8 8) u72 72),Z670,Z670⟩,⟨(R u27 Z1401 27),Z5856,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2389,Z7062,Z2389,Z2389⟩,Z3283⟩,⟨⟨Z780,Z5100,Z780,Z780⟩,⟨Z1551,Z6308,Z1551,Z1551⟩,⟨Z2587,Z7350,Z2587,Z2587⟩,Z3550⟩⟩,⟨⟨⟨Z150,Z3886,Z150,Z150⟩,⟨(R Z1038 u116 116),Z5406,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u103 103),Z6776,(R (R u101 (R Z1904 u97 97) 101) u103 103),(R (R u101 (R Z1904 u97 97) 101) u103 103)⟩,⟨(R Z2907 u116 116),(R (R Z7573 u21 21) u85 85),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4753 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1240,(R Z5698 u56 56),Z1240,Z1240⟩,⟨(R u108 Z2265 108),Z6932,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3166⟩,⟨⟨(R u74 Z703 74),(R (R Z4858 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1463,(R (R Z5978 u21 21) u85 85),Z1463,Z1463⟩,⟨(R Z2430 u103 103),(R (R Z7095 u21 21) u85 85),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3308⟩,⟨⟨Z819,(R (R Z5153 u56 56) u100 100),Z819,Z819⟩,⟨(R u91 Z1592 91),(R (R Z6404 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2657 52),Z7405,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3742,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z911,(R Z5307 u56 56),Z911,Z911⟩,⟨Z1643,Z6526,Z1643,Z1643⟩,⟨(R Z2778 u38 38),Z7442,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4046 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1137,Z5451,Z1137,Z1137⟩,⟨(R u57 Z2067 57),(R (R Z6807 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2950 57),(R (R Z7625 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z4786 u8 8) u72 72),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1344,(R Z5771 u100 100),Z1344,Z1344⟩,⟨(R u101 Z2317 101),(R (R Z6968 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3208⟩,⟨⟨Z732,(R (R Z4893 u8 8) u72 72),Z732,Z732⟩,⟨Z1511,Z6082,Z1511,Z1511⟩,⟨(R u108 Z2474 108),Z7170,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3816,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z947 27),Z5335,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6713,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2805,(R (R Z7496 u21 21) u85 85),Z2805,Z2805⟩⟩,⟨⟨Z343,(R Z4354 u56 56),Z343,Z343⟩,⟨(R Z1174 u21 21),Z5488,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u74 Z2150 74),Z6842,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7685,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z640,(R (R Z4807 u8 8) u72 72),Z640,Z640⟩,⟨(R u91 Z1384 91),(R Z5813 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2355 u38 38),Z7022,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3262⟩,⟨⟨Z765,Z5083,Z765,Z765⟩,⟨Z1538,Z6158,Z1538,Z1538⟩,⟨Z2548,(R (R Z7321 u21 21) u85 85),Z2548,Z2548⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u52 Z1005 52),(R Z5379 u100 100),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u52 Z1834 52),Z6737,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2853 u103 103),Z7529,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u74 Z491 74),Z4666,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1206,Z5578,Z1206,Z1206⟩,⟨(R u108 (R u99 Z2198 99) 108),Z6891,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,⟨(R u121 Z3132 121),Z7841,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z675,(R (R Z4836 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1422 91),Z5861,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2403,Z7070,Z2403,Z2403⟩,Z3291⟩,⟨⟨Z787,Z5115,Z787,Z787⟩,⟨(R u27 Z1560 27),Z6337,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2591 u116 116),Z7359,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3572⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z3974 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1095,Z5410,Z1095,Z1095⟩,⟨(R u104 (R u101 Z1935 101) 104),Z6781,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u121 Z2931 121),(R (R Z7578 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4761 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1249,(R Z5710 u100 100),Z1249,Z1249⟩,⟨(R u108 (R Z2274 u100 100) 108),Z6940,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3175⟩,⟨⟨Z707,(R (R (R (R Z4864 u8 8) u56 56) u72 72) u100 100),Z707,Z707⟩,⟨Z1483,Z5986,Z1483,Z1483⟩,⟨Z2435,(R (R Z7102 u21 21) u85 85),Z2435,Z2435⟩,Z3313⟩,⟨⟨Z826,(R Z5161 u56 56),Z826,Z826⟩,⟨Z1606,(R (R Z6412 u21 21) u85 85),Z1606,Z1606⟩,⟨(R u52 Z2667 52),(R (R Z7412 u21 21) u85 85),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3749,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R Z5317 u100 100),Z922,Z922⟩,⟨Z1647,Z6549,Z1647,Z1647⟩,⟨Z2783,Z7451,Z2783,Z2783⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4154,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1141,Z5461,Z1141,Z1141⟩,⟨(R u121 Z2102 121),(R (R Z6815 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2955 57),(R (R Z7632 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4794 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1351,(R Z5777 u100 100),Z1351,Z1351⟩,⟨Z2329,Z6976,Z2329,Z2329⟩,Z3219⟩,⟨⟨Z739,(R (R (R Z4899 u8 8) u56 56) u72 72),Z739,Z739⟩,⟨Z1515,Z6098,Z1515,Z1515⟩,⟨(R u108 (R u104 Z2478 104) 108),Z7296,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,Z3382⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3822,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z971 91),Z5357,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1734 u38 38),Z6719,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2825,Z7501,Z2825,Z2825⟩⟩,⟨⟨(R Z352 u103 103),Z4522,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1183,Z5496,Z1183,Z1183⟩,⟨(R u108 Z2157 108),Z6847,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7720,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z647,(R (R Z4812 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1389 91),Z5841,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2376,Z7028,Z2376,Z2376⟩,Z3267⟩,⟨⟨Z771,Z5089,Z771,Z771⟩,⟨Z1542,Z6253,Z1542,Z1542⟩,⟨(R u52 Z2557 52),(R (R Z7329 u21 21) u85 85),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1018,Z5397,Z1018,Z1018⟩,⟨(R u37 Z1885 37),Z6745,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u104 Z2888 104),Z7556,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u74 Z497 74),Z4690,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5606,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2250 108),Z6920,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3142 121),Z7852,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z685,(R (R Z4846 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1426 91),(R Z5869 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2411,Z7081,Z2411,Z2411⟩,Z3298⟩,⟨⟨(R Z801 u8 8),Z5132,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1570 27),Z6354,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u99 Z2632 99),Z7385,(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3579⟩⟩,⟨⟨⟨Z181,(R (R Z3990 u8 8) u72 72),Z181,Z181⟩,⟨Z1109,(R Z5414 u56 56),Z1109,Z1109⟩,⟨(R u101 Z1939 101),Z6788,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2935 121),(R (R Z7586 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z520 27),(R (R Z4766 u8 8) u72 72),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R Z1253 u72 72),Z5732,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z2281 37),(R (R Z6946 u21 21) u85 85),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3192⟩,⟨⟨Z711,(R (R Z4869 u8 8) u72 72),Z711,Z711⟩,⟨(R Z1499 u85 85),Z6022,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2451,Z7108,Z2451,Z2451⟩,Z3317⟩,⟨⟨(R u1 Z833 1),Z5181,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1620,(R (R Z6438 u21 21) u85 85),Z1620,Z1620⟩,⟨Z2700,(R (R Z7420 u21 21) u85 85),Z2700,Z2700⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z883,(R Z5189 u56 56),Z883,Z883⟩,⟨Z1628,(R (R Z6446 u21 21) u85 85),Z1628,Z1628⟩,⟨(R u101 Z2738 101),Z7429,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R (R (R Z4010 u8 8) u72 72) u100 100),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1114,Z5426,Z1114,Z1114⟩,⟨(R u37 Z1974 37),Z6795,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2941 121),(R (R Z7595 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4776 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5741,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2296 37),Z6954,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3200⟩,⟨⟨(R u74 Z716 74),(R (R Z4883 u8 8) u72 72),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1504,(R (R Z6050 u21 21) u85 85),Z1504,Z1504⟩,⟨(R u108 (R u104 Z2466 104) 108),Z7118,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z931,Z5324,Z931,Z931⟩,⟨Z1652,Z6564,Z1652,Z1652⟩,⟨Z2794,Z7480,Z2794,Z2794⟩⟩,⟨⟨(R Z297 u72 72),Z4210,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1146 u85 85),(R (R Z5469 u56 56) u100 100),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2140 u10 10) u44 44),Z6824,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2976 121),Z7649,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R (R Z4800 u8 8) u72 72),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1377 27),(R Z5786 u100 100),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2342,Z6986,Z2342,Z2342⟩,Z3240⟩,⟨⟨Z754,Z5062,Z754,Z754⟩,⟨Z1527,(R (R Z6119 u21 21) u85 85),Z1527,Z1527⟩,⟨(R u121 Z2523 121),Z7308,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z982 91),Z5371,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6729,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R Z2831 u56 56),Z7510,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4614,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1196 u85 85),(R Z5545 u100 100),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u74 Z2162 74),Z6875,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R Z3075 u44 44),Z7758,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z666,(R (R (R Z4822 u8 8) u56 56) u72 72),Z666,Z666⟩,⟨(R u27 Z1395 27),(R Z5853 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2381,(R (R Z7055 u21 21) u85 85),Z2381,Z2381⟩,Z3276⟩,⟨⟨Z776,Z5095,Z776,Z776⟩,⟨Z1548,Z6288,Z1548,Z1548⟩,⟨Z2584,Z7340,Z2584,Z2584⟩,Z3539⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3881,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1032,Z5403,Z1032,Z1032⟩,⟨(R u101 Z1901 101),Z6767,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2900,(R (R Z7567 u21 21) u85 85),Z2900,Z2900⟩⟩,⟨⟨(R u74 Z503 74),(R (R Z4740 u8 8) u72 72),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1234,Z5693,Z1234,Z1234⟩,⟨(R u108 Z2259 108),Z6929,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3155⟩,⟨⟨Z699,(R (R (R Z4855 u8 8) u56 56) u72 72),Z699,Z699⟩,⟨Z1446,Z5958,Z1446,Z1446⟩,⟨Z2424,Z7089,Z2424,Z2424⟩,Z3303⟩,⟨⟨Z807,Z5147,Z807,Z807⟩,⟨(R u91 Z1586 91),Z6391,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2651 52),(R (R Z7398 u21 21) u85 85),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3718,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z905,(R Z5281 u56 56),Z905,Z905⟩,⟨Z1640,Z6496,Z1640,Z1640⟩,⟨(R (R Z2774 u38 38) u56 56),Z7438,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R (R Z4034 u8 8) u56 56) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1134,Z5441,Z1134,Z1134⟩,⟨(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104),Z6803,(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104)⟩,⟨(R u121 Z2945 121),(R (R Z7621 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z565,(R (R Z4783 u8 8) u72 72),Z565,Z565⟩,⟨Z1307,(R (R Z5757 u56 56) u100 100),Z1307,Z1307⟩,⟨(R u101 Z2311 101),(R (R Z6961 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3205⟩,⟨⟨Z726,(R (R (R Z4890 u8 8) u56 56) u72 72),Z726,Z726⟩,⟨Z1508,Z6062,Z1508,Z1508⟩,⟨(R u104 Z2470 104),Z7132,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,Z5328,Z935,Z935⟩,⟨Z1656,Z6666,Z1656,Z1656⟩,⟨Z2802,(R (R Z7490 u21 21) u85 85),Z2802,Z2802⟩⟩,⟨⟨(R Z322 u8 8),Z4250,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1156,Z5473,Z1156,Z1156⟩,⟨(R u108 Z2145 108),Z6833,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2980 121),Z7676,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z618,(R (R Z4804 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1381 91),(R Z5807 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2351 u38 38),Z6998,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3258⟩,⟨⟨Z760,Z5076,Z760,Z760⟩,⟨Z1535,Z6130,Z1535,Z1535⟩,⟨Z2541,Z7317,Z2541,Z2541⟩,Z3441⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨(R u52 Z999 52),(R Z5376 u100 100),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103),Z6734,(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103)⟩,⟨Z2841,Z7525,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z450 65),(R Z4634 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1200 u85 85),(R Z5568 u56 56),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2194 u35 35) u44 44),Z6882,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨(R u57 Z3106 57),Z7766,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z671,(R (R Z4827 u8 8) u72 72),Z671,Z671⟩,⟨(R u27 Z1402 27),(R Z5857 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2392,Z7066,Z2392,Z2392⟩,(R Z3285 u56 56)⟩,⟨⟨Z781,(R Z5105 u100 100),Z781,Z781⟩,⟨Z1552,Z6310,Z1552,Z1552⟩,⟨(R Z2588 u116 116),Z7351,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3551⟩⟩,⟨⟨⟨Z161,Z3887,Z161,Z161⟩,⟨(R Z1039 u116 116),Z5407,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u104 (R u101 Z1932 101) 104),Z6777,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u57 Z2917 57),(R (R Z7575 u21 21) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u74 Z507 74),(R (R (R Z4758 u8 8) u72 72) u100 100),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1242,Z5700,Z1242,Z1242⟩,⟨(R u108 Z2268 108),(R (R Z6933 u21 21) u85 85),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3172⟩,⟨⟨(R u74 Z704 74),(R (R (R Z4861 u8 8) u72 72) u100 100),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z1469 u21 21),(R (R Z5980 u21 21) u85 85),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2432 u103 103),(R (R Z7096 u21 21) u85 85),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3309⟩,⟨⟨Z822,(R Z5154 u100 100),Z822,Z822⟩,⟨(R u91 Z1596 91),(R (R Z6406 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2661 52),Z7408,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3743,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z914,(R Z5308 u56 56),Z914,Z914⟩,⟨Z1644,Z6528,Z1644,Z1644⟩,⟨(R (R Z2779 u38 38) u56 56),Z7447,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z247,Z4114,Z247,Z247⟩,⟨Z1138,Z5452,Z1138,Z1138⟩,⟨(R u57 Z2074 57),(R (R Z6808 u21 21) u85 85),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2951 57),(R (R Z7626 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4788 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u74 Z1345 74),(R Z5774 u100 100),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u101 Z2320 101),(R (R Z6969 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3209⟩,⟨⟨Z733,(R (R (R Z4894 u8 8) u56 56) u72 72),Z733,Z733⟩,⟨Z1512,Z6090,Z1512,Z1512⟩,⟨(R u104 Z2475 104),Z7171,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3817,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z964 91),(R Z5336 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6715,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2806,(R (R Z7498 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4366,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1180,Z5492,Z1180,Z1180⟩,⟨(R u108 Z2154 108),Z6843,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7691,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z642,(R (R (R Z4809 u8 8) u56 56) u72 72),Z642,Z642⟩,⟨(R u91 Z1385 91),Z5822,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2367,Z7024,Z2367,Z2367⟩,Z3263⟩,⟨⟨Z766,(R Z5084 u56 56),Z766,Z766⟩,⟨Z1539,Z6162,Z1539,Z1539⟩,⟨(R u52 Z2553 52),(R (R Z7322 u21 21) u85 85),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u52 Z1008 52),(R Z5380 u100 100),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1879 37),Z6738,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2855 u103 103),Z7552,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u74 Z492 74),Z4669,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1212,(R Z5582 u56 56),Z1212,Z1212⟩,⟨(R u108 (R u99 Z2201 99) 108),Z6917,(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,⟨(R u121 Z3136 121),Z7846,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z679,(R (R Z4838 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1423 91),Z5862,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2404,Z7071,Z2404,Z2404⟩,Z3292⟩,⟨⟨Z789,Z5116,Z789,Z789⟩,⟨(R u27 Z1564 27),Z6339,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2592,Z7360,Z2592,Z2592⟩,Z3574⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z3978 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1106,Z5411,Z1106,Z1106⟩,⟨(R u101 Z1936 101),Z6782,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2932 121),(R (R Z7582 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z4762 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1250 u72 72),(R (R Z5713 u56 56) u100 100),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 (R Z2275 u100 100) 108),Z6943,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3178⟩,⟨⟨(R u74 Z708 74),(R (R (R Z4865 u8 8) u72 72) u100 100),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R Z1494 u85 85),Z5990,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2438,(R (R Z7104 u21 21) u85 85),Z2438,Z2438⟩,Z3314⟩,⟨⟨(R Z828 u72 72),Z5172,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1608,(R (R Z6426 u21 21) u85 85),Z1608,Z1608⟩,⟨(R (R u52 Z2669 52) u56 56),(R (R Z7413 u21 21) u85 85),(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3750,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z924,Z5318,Z924,Z924⟩,⟨Z1648,Z6550,Z1648,Z1648⟩,⟨Z2784,Z7452,Z2784,Z2784⟩⟩,⟨⟨(R Z272 u38 38),(R Z4174 u56 56),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1142 u85 85),Z5462,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u121 Z2109 121),(R (R Z6816 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2956 57),Z7633,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z603 74),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u74 Z1352 74),(R Z5780 u100 100),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2335,Z6977,Z2335,Z2335⟩,Z3233⟩,⟨⟨Z750,(R (R (R Z4900 u8 8) u56 56) u72 72),Z750,Z750⟩,⟨Z1517,Z6110,Z1517,Z1517⟩,⟨(R u108 (R u104 Z2479 104) 108),Z7297,(R u108 (R u104 Z2479 104) 108),(R u108 (R u104 Z2479 104) 108)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z973 91),(R Z5359 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1735 u38 38),Z6720,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2827 u56 56),Z7502,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z406,Z4530,Z406,Z406⟩,⟨Z1184,Z5500,Z1184,Z1184⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6869,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7724,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z648,(R (R Z4815 u8 8) u72 72),Z648,Z648⟩,⟨(R u91 Z1390 91),Z5842,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2377,Z7029,Z2377,Z2377⟩,Z3268⟩,⟨⟨Z772,Z5090,Z772,Z772⟩,⟨Z1544,Z6255,Z1544,Z1544⟩,⟨Z2560,(R (R Z7330 u21 21) u85 85),Z2560,Z2560⟩,Z3479⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3875,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1021,(R Z5399 u56 56),Z1021,Z1021⟩,⟨(R (R u37 Z1888 37) u38 38),Z6746,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2889,Z7558,Z2889,Z2889⟩⟩,⟨⟨(R u74 Z498 74),Z4731,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5661,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2252 108),Z6921,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z686,(R (R Z4847 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1427 91),(R Z5870 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2412,(R (R Z7082 u21 21) u85 85),Z2412,Z2412⟩,Z3299⟩,⟨⟨(R Z802 u8 8),(R Z5134 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1571 27),Z6362,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u99 Z2639 99),Z7389,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3589⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z3994 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1110,Z5415,Z1110,Z1110⟩,⟨(R u101 Z1940 101),Z6790,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2936 121),(R (R Z7587 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4767 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5735,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2284 37),Z6947,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3193⟩,⟨⟨Z712,(R (R Z4870 u8 8) u72 72),Z712,Z712⟩,⟨Z1500,Z6026,Z1500,Z1500⟩,⟨(R u108 Z2462 108),Z7112,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3321⟩,⟨⟨(R Z852 u21 21),(R Z5183 u56 56),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1621,(R (R Z6439 u21 21) u85 85),Z1621,Z1621⟩,⟨(R u37 Z2703 37),(R (R Z7421 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z896,Z5190,Z896,Z896⟩,⟨Z1634,Z6450,Z1634,Z1634⟩,⟨(R u101 Z2740 101),Z7431,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z4014 u8 8) u72 72),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1115,Z5428,Z1115,Z1115⟩,⟨(R u104 Z2051 104),Z6796,(R u104 Z2051 104),(R u104 Z2051 104)⟩,⟨(R u121 Z2942 121),(R (R Z7596 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4777 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5747 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),Z6956,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3201⟩,⟨⟨Z717,(R (R Z4886 u8 8) u72 72),Z717,Z717⟩,⟨Z1505,(R (R Z6052 u21 21) u85 85),Z1505,Z1505⟩,⟨(R u108 Z2467 108),Z7122,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,Z5325,Z932,Z932⟩,⟨Z1653,Z6565,Z1653,Z1653⟩,⟨Z2796,Z7481,Z2796,Z2796⟩⟩,⟨⟨Z298,Z4222,Z298,Z298⟩,⟨Z1148,(R Z5470 u100 100),Z1148,Z1148⟩,⟨(R (R Z2141 u10 10) u44 44),Z6826,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2977 121),Z7650,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4801 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1378 91),(R Z5787 u100 100),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2345,Z6990,Z2345,Z2345⟩,Z3245⟩,⟨⟨Z755,Z5066,Z755,Z755⟩,⟨Z1528,(R (R Z6120 u21 21) u85 85),Z1528,Z1528⟩,⟨(R u121 Z2525 121),Z7310,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3401⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3837,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z985,Z5372,Z985,Z985⟩,⟨(R Z1763 u97 97),Z6730,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2834,Z7512,Z2834,Z2834⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4622,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1197 u85 85),(R Z5546 u100 100),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2170,Z6876,Z2170,Z2170⟩,⟨(R u108 Z3094 108),Z7760,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z668,(R (R Z4823 u8 8) u72 72),Z668,Z668⟩,⟨(R u27 Z1396 27),Z5854,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2382,Z7056,Z2382,Z2382⟩,Z3277⟩,⟨⟨Z777,Z5096,Z777,Z777⟩,⟨Z1549,(R (R Z6298 u21 21) u85 85),Z1549,Z1549⟩,⟨Z2585,Z7341,Z2585,Z2585⟩,Z3545⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3882,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1036,(R Z5404 u56 56),Z1036,Z1036⟩,⟨(R u101 Z1902 101),Z6773,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u104 Z2901 104),(R (R Z7568 u21 21) u85 85),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z4751 u8 8) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1236,Z5695,Z1236,Z1236⟩,⟨(R u108 Z2261 108),Z6930,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3158⟩,⟨⟨Z700,(R (R Z4856 u8 8) u72 72),Z700,Z700⟩,⟨Z1447,Z5970,Z1447,Z1447⟩,⟨Z2427,Z7090,Z2427,Z2427⟩,Z3305⟩,⟨⟨Z809,(R Z5151 u100 100),Z809,Z809⟩,⟨(R u91 Z1590 91),Z6394,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2655 52),Z7400,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z906,(R Z5294 u56 56),Z906,Z906⟩,⟨Z1641,Z6512,Z1641,Z1641⟩,⟨(R (R Z2776 u38 38) u56 56),Z7439,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4038 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1135,Z5443,Z1135,Z1135⟩,⟨(R u104 (R (R Z2061 u72 72) u103 103) 104),Z6804,(R u104 (R (R Z2061 u72 72) u103 103) 104),(R u104 (R (R Z2061 u72 72) u103 103) 104)⟩,⟨(R u57 Z2947 57),(R (R Z7622 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z570,(R (R Z4784 u8 8) u72 72),Z570,Z570⟩,⟨(R Z1330 u10 10),(R Z5758 u100 100),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2313 101),(R (R Z6965 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3206⟩,⟨⟨Z728,(R (R Z4891 u8 8) u72 72),Z728,Z728⟩,⟨Z1509,Z6064,Z1509,Z1509⟩,⟨(R u108 (R u104 Z2472 104) 108),Z7134,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,(R Z5330 u100 100),Z936,Z936⟩,⟨Z1657,Z6680,Z1657,Z1657⟩,⟨Z2803,(R (R Z7491 u21 21) u85 85),Z2803,Z2803⟩⟩,⟨⟨(R Z323 u8 8),Z4251,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1157,Z5478,Z1157,Z1157⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6836,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u121 Z2981 121),Z7679,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z621,(R (R Z4805 u8 8) u72 72),Z621,Z621⟩,⟨(R u91 Z1382 91),(R Z5811 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2353 u38 38),Z6999,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3259⟩,⟨⟨Z761,(R Z5078 u100 100),Z761,Z761⟩,⟨Z1536,Z6132,Z1536,Z1536⟩,⟨(R u52 Z2542 52),Z7318,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1001,(R Z5377 u100 100),Z1001,Z1001⟩,⟨(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103),(R (R Z6735 u21 21) u85 85),(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103)⟩,⟨Z2847,Z7526,Z2847,Z2847⟩⟩,⟨⟨(R u74 Z486 74),Z4642,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1201,Z5572,Z1201,Z1201⟩,⟨(R (R Z2195 u35 35) u44 44),Z6883,(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,⟨(R u57 Z3112 57),Z7768,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z673,(R (R (R Z4834 u8 8) u56 56) u72 72),Z673,Z673⟩,⟨(R u27 Z1403 27),(R Z5859 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2398,Z7067,Z2398,Z2398⟩,(R Z3288 u56 56)⟩,⟨⟨Z783,Z5109,Z783,Z783⟩,⟨(R u27 Z1554 27),Z6328,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2589 u116 116),Z7356,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3563⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3890,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1040 u116 116),(R Z5408 u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z6779,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u57 Z2929 57),(R (R Z7576 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z4759 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1245,(R Z5702 u56 56),Z1245,Z1245⟩,⟨(R u108 (R Z2270 u100 100) 108),Z6935,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3173⟩,⟨⟨Z705,(R (R (R Z4862 u8 8) u72 72) u100 100),Z705,Z705⟩,⟨Z1470,Z5982,Z1470,Z1470⟩,⟨(R Z2433 u103 103),(R (R Z7097 u21 21) u85 85),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3310⟩,⟨⟨(R Z824 u72 72),(R Z5155 u100 100),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1597 91),(R (R Z6408 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2662 52),Z7409,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3746,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z918,Z5313,Z918,Z918⟩,⟨Z1645,Z6546,Z1645,Z1645⟩,⟨Z2780,Z7448,Z2780,Z2780⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4146,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1139,Z5457,Z1139,Z1139⟩,⟨Z2086,(R (R Z6812 u21 21) u85 85),Z2086,Z2086⟩,⟨(R u57 Z2952 57),(R (R Z7630 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z593 74),(R (R (R Z4789 u8 8) u72 72) u100 100),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u74 Z1347 74),(R (R Z5775 u56 56) u100 100),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u101 Z2322 101),(R (R Z6970 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3210⟩,⟨⟨Z737,(R (R Z4895 u8 8) u72 72),Z737,Z737⟩,⟨Z1513,Z6092,Z1513,Z1513⟩,⟨(R u104 Z2476 104),Z7293,(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z967 91),Z5337,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1712,Z6717,Z1712,Z1712⟩,⟨Z2821,(R (R Z7499 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4406 u56 56),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1181,Z5493,Z1181,Z1181⟩,⟨(R u108 Z2155 108),Z6845,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7695,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z643,(R (R Z4810 u8 8) u72 72),Z643,Z643⟩,⟨(R u91 Z1387 91),(R Z5839 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2371,Z7025,Z2371,Z2371⟩,Z3264⟩,⟨⟨Z768,Z5085,Z768,Z768⟩,⟨Z1540,Z6166,Z1540,Z1540⟩,⟨(R u52 Z2554 52),(R (R Z7326 u21 21) u85 85),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u52 Z1009 52),(R Z5381 u100 100),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 Z1880 37),Z6742,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2856 u103 103),Z7554,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u74 Z495 74),Z4670,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R Z1222 u8 8),Z5587,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2203 108),Z6918,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3137 121),Z7847,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z680,(R (R Z4843 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1424 91),(R Z5863 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2405,Z7072,Z2405,Z2405⟩,Z3294⟩,⟨⟨Z796,Z5127,Z796,Z796⟩,⟨(R u27 Z1565 27),Z6340,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2593 u116 116),Z7361,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3575⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z3982 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1107,(R Z5412 u56 56),Z1107,Z1107⟩,⟨(R u101 Z1937 101),Z6783,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2933 121),(R (R Z7583 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z515 27),(R (R (R Z4764 u8 8) u56 56) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R Z1251 u72 72),(R Z5721 u56 56),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2276,Z6944,Z2276,Z2276⟩,Z3181⟩,⟨⟨(R u74 Z709 74),(R (R (R Z4866 u8 8) u72 72) u100 100),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R Z1495 u85 85),Z6010,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2439,(R (R Z7105 u21 21) u85 85),Z2439,Z2439⟩,Z3315⟩,⟨⟨(R Z829 u72 72),Z5178,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1614,(R (R Z6430 u21 21) u85 85),Z1614,Z1614⟩,⟨(R (R u52 Z2670 52) u56 56),(R (R Z7417 u21 21) u85 85),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,Z5321,Z927,Z927⟩,⟨Z1649,Z6551,Z1649,Z1649⟩,⟨Z2788,Z7474,Z2788,Z2788⟩⟩,⟨⟨(R Z294 u72 72),Z4178,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1143 u85 85),Z5463,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2112 u97 97),(R (R Z6817 u21 21) u85 85),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2973 121),Z7640,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R (R Z4796 u8 8) u72 72),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u74 Z1353 74),(R (R Z5783 u56 56) u100 100),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2336,Z6979,Z2336,Z2336⟩,Z3234⟩,⟨⟨Z751,(R (R Z4901 u8 8) u72 72),Z751,Z751⟩,⟨Z1518,Z6114,Z1518,Z1518⟩,⟨(R u108 Z2480 108),Z7301,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z977 91),Z5360,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1737 u38 38),Z6721,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2828 u56 56),Z7506,(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R u1 Z417 1),Z4546,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1193,Z5506,Z1193,Z1193⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6871,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7754,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z650,(R (R (R Z4816 u8 8) u72 72) u100 100),Z650,Z650⟩,⟨(R u91 Z1391 91),Z5850,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2378,Z7030,Z2378,Z2378⟩,Z3270⟩,⟨⟨Z773,Z5091,Z773,Z773⟩,⟨Z1545,Z6256,Z1545,Z1545⟩,⟨Z2573,Z7333,Z2573,Z2573⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1026,Z5400,Z1026,Z1026⟩,⟨(R u101 Z1891 101),Z6747,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u104 Z2893 104),Z7559,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4733 u8 8) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5666 u100 100),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2253 108),Z6922,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z687,(R (R (R Z4849 u8 8) u72 72) u100 100),Z687,Z687⟩,⟨(R u91 Z1428 91),(R Z5871 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2415,Z7083,Z2415,Z2415⟩,Z3300⟩,⟨⟨(R Z803 u8 8),Z5135,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1580 91),Z6380,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2642 u116 116),Z7390,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z3998 u8 8) u72 72),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1111,Z5416,Z1111,Z1111⟩,⟨(R u101 Z1941 101),Z6792,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2938 121),(R (R Z7591 u21 21) u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4769 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5736,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2285 37),Z6948,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3197⟩,⟨⟨Z713,(R (R Z4874 u8 8) u72 72),Z713,Z713⟩,⟨Z1501,Z6030,Z1501,Z1501⟩,⟨(R u104 Z2463 104),Z7113,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3322⟩,⟨⟨(R u65 Z859 65),Z5184,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1622,(R (R Z6440 u21 21) u85 85),Z1622,Z1622⟩,⟨(R u101 Z2729 101),(R (R Z7422 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3710,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z901,(R Z5204 u56 56),Z901,Z901⟩,⟨Z1635,Z6472,Z1635,Z1635⟩,⟨Z2753,Z7432,Z2753,Z2753⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4022 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1132,Z5431,Z1132,Z1132⟩,⟨(R u104 (R (R Z2058 u100 100) u103 103) 104),Z6800,(R u104 (R (R Z2058 u100 100) u103 103) 104),(R u104 (R (R Z2058 u100 100) u103 103) 104)⟩,⟨(R u121 Z2943 121),(R (R Z7618 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4778 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5748 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),(R (R Z6959 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3202⟩,⟨⟨Z721,(R (R Z4887 u8 8) u72 72),Z721,Z721⟩,⟨Z1506,Z6058,Z1506,Z1506⟩,⟨(R u108 Z2468 108),Z7126,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3353⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3799,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z933,Z5326,Z933,Z933⟩,⟨Z1654,Z6566,Z1654,Z1654⟩,⟨Z2800,Z7488,Z2800,Z2800⟩⟩,⟨⟨Z300,Z4226,Z300,Z300⟩,⟨Z1154,(R Z5471 u100 100),Z1154,Z1154⟩,⟨(R (R Z2143 u10 10) u44 44),Z6827,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2978 121),Z7673,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4802 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1379 91),Z5796,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2348,Z6995,Z2348,Z2348⟩,Z3246⟩,⟨⟨Z758,Z5067,Z758,Z758⟩,⟨Z1530,Z6126,Z1530,Z1530⟩,⟨(R u121 Z2529 121),Z7314,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3432⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3840,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z989,(R Z5373 u100 100),Z989,Z989⟩,⟨(R u99 Z1811 99),Z6732,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2837,Z7516,Z2837,Z2837⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4626,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1198 u85 85),(R Z5548 u100 100),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2191 u35 35) u44 44),Z6877,(R (R Z2191 u35 35) u44 44),(R (R Z2191 u35 35) u44 44)⟩,⟨(R u108 Z3097 108),Z7761,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z669,(R (R Z4825 u8 8) u72 72),Z669,Z669⟩,⟨(R u27 Z1400 27),Z5855,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2388,Z7058,Z2388,Z2388⟩,Z3280⟩,⟨⟨Z778,Z5099,Z778,Z778⟩,⟨Z1550,(R (R Z6300 u21 21) u85 85),Z1550,Z1550⟩,⟨Z2586,Z7347,Z2586,Z2586⟩,Z3546⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨(R Z1037 u116 116),Z5405,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1903 101),Z6774,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u104 Z2905 104),(R (R Z7572 u21 21) u85 85),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u74 Z505 74),(R (R Z4752 u8 8) u72 72),(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1238,Z5696,Z1238,Z1238⟩,⟨(R u108 Z2262 108),Z6931,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3161⟩,⟨⟨(R u74 Z702 74),(R (R Z4857 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1457,Z5974,Z1457,Z1457⟩,⟨(R Z2429 u103 103),Z7092,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3306⟩,⟨⟨Z813,(R Z5152 u100 100),Z813,Z813⟩,⟨(R u91 Z1591 91),(R (R Z6402 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2656 52),Z7401,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,Z5301,Z909,Z909⟩,⟨Z1642,Z6523,Z1642,Z1642⟩,⟨(R (R Z2777 u38 38) u56 56),Z7441,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4042 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1136,Z5445,Z1136,Z1136⟩,⟨(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104),(R (R Z6806 u21 21) u85 85),(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104)⟩,⟨(R u57 Z2949 57),(R (R Z7624 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R Z4785 u8 8) u72 72),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R Z1331 u10 10),(R Z5759 u100 100),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2316 101),(R (R Z6966 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3207⟩,⟨⟨Z729,(R (R Z4892 u8 8) u72 72),Z729,Z729⟩,⟨Z1510,Z6080,Z1510,Z1510⟩,⟨(R u108 Z2473 108),Z7136,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3814,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z941 27),Z5334,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1658,Z6686,Z1658,Z1658⟩,⟨Z2804,(R (R Z7495 u21 21) u85 85),Z2804,Z2804⟩⟩,⟨⟨(R Z324 u8 8),(R Z4298 u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1158,Z5480,Z1158,Z1158⟩,⟨Z2148,Z6837,Z2148,Z2148⟩,⟨(R u121 Z2982 121),Z7680,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z622,(R (R Z4806 u8 8) u72 72),Z622,Z622⟩,⟨(R u91 Z1383 91),(R Z5812 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2354 u38 38),Z7000,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3260⟩,⟨⟨Z764,Z5082,Z764,Z764⟩,⟨Z1537,Z6150,Z1537,Z1537⟩,⟨(R u52 Z2544 52),(R (R Z7320 u21 21) u85 85),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u52 Z1002 52),(R (R Z5378 u56 56) u100 100),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z6736,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨Z2850,Z7528,Z2850,Z2850⟩⟩,⟨⟨(R u74 Z488 74),Z4646,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1202,Z5574,Z1202,Z1202⟩,⟨(R u108 Z2197 108),(R (R Z6888 u21 21) u85 85),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3118 57),Z7834,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z674,(R (R Z4835 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1421 91),Z5860,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,(R (R Z7069 u21 21) u85 85),Z2401,Z2401⟩,(R Z3289 u56 56)⟩,⟨⟨Z784,(R Z5111 u56 56),Z784,Z784⟩,⟨(R u27 Z1559 27),Z6330,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2590 u116 116),Z7357,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3564⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3891,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1041 u116 116),Z5409,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R (R Z6780 u21 21) u85 85),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u121 Z2930 121),(R (R Z7577 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4760 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1248 u72 72),(R Z5703 u56 56),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z6936,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3174⟩,⟨⟨Z706,(R (R (R Z4863 u8 8) u72 72) u100 100),Z706,Z706⟩,⟨Z1476,Z5984,Z1476,Z1476⟩,⟨(R Z2434 u103 103),(R (R Z7101 u21 21) u85 85),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3311⟩,⟨⟨(R Z825 u72 72),Z5159,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1598 91),(R (R Z6410 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2663 52),(R (R Z7411 u21 21) u85 85),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3747,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z920,Z5316,Z920,Z920⟩,⟨Z1646,Z6548,Z1646,Z1646⟩,⟨Z2781,Z7450,Z2781,Z2781⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4150 u100 100),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1140,Z5458,Z1140,Z1140⟩,⟨(R u121 Z2096 121),(R (R Z6813 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2953 57),(R (R Z7631 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R (R Z4793 u8 8) u72 72),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u74 Z1350 74),(R Z5776 u100 100),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2325,Z6972,Z2325,Z2325⟩,Z3211⟩,⟨⟨Z738,(R (R (R Z4898 u8 8) u56 56) u72 72),Z738,Z738⟩,⟨Z1514,Z6094,Z1514,Z1514⟩,⟨Z2477,(R (R Z7294 u21 21) u85 85),Z2477,Z2477⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z970 91),(R Z5353 u100 100),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1726,(R (R Z6718 u21 21) u85 85),Z1726,Z1726⟩,⟨Z2824,(R (R Z7500 u21 21) u85 85),Z2824,Z2824⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4510,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1182,Z5494,Z1182,Z1182⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6846,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7696,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z645,(R (R Z4811 u8 8) u72 72),Z645,Z645⟩,⟨(R u91 Z1388 91),Z5840,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2374,Z7026,Z2374,Z2374⟩,Z3265⟩,⟨⟨Z770,Z5086,Z770,Z770⟩,⟨Z1541,(R (R Z6242 u21 21) u85 85),Z1541,Z1541⟩,⟨(R u52 Z2555 52),(R (R Z7327 u21 21) u85 85),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1016,(R Z5386 u56 56),Z1016,Z1016⟩,⟨(R u37 Z1882 37),Z6743,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2887,Z7555,Z2887,Z2887⟩⟩,⟨⟨(R u74 Z496 74),Z4671,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5596,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 (R u99 Z2205 99) 108),(R (R Z6919 u21 21) u85 85),(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,⟨(R u121 Z3138 121),Z7848,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z681,(R (R (R Z4845 u8 8) u56 56) u72 72),Z681,Z681⟩,⟨(R u91 Z1425 91),(R Z5864 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2406,Z7080,Z2406,Z2406⟩,Z3297⟩,⟨⟨(R Z799 u8 8),(R Z5128 u100 100),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1566 27),(R (R Z6350 u21 21) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,Z7383,Z2594,Z2594⟩,Z3578⟩⟩,⟨⟨⟨Z175,(R (R Z3986 u8 8) u72 72),Z175,Z175⟩,⟨Z1108,(R Z5413 u56 56),Z1108,Z1108⟩,⟨(R u101 Z1938 101),Z6787,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2934 121),(R (R Z7585 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4765 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1252 u72 72),Z5725,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z2278 37),Z6945,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3188⟩,⟨⟨(R u74 Z710 74),(R (R (R Z4867 u8 8) u72 72) u100 100),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R Z1498 u85 85),Z6018,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2445,(R (R Z7106 u21 21) u85 85),Z2445,Z2445⟩,Z3316⟩,⟨⟨Z830,Z5180,Z830,Z830⟩,⟨Z1617,(R (R Z6432 u21 21) u85 85),Z1617,Z1617⟩,⟨(R (R u52 Z2672 52) u56 56),(R (R Z7418 u21 21) u85 85),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3754,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,Z5322,Z929,Z929⟩,⟨Z1650,Z6558,Z1650,Z1650⟩,⟨Z2790,Z7476,Z2790,Z2790⟩⟩,⟨⟨(R Z295 u72 72),Z4182,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1144 u85 85),(R Z5465 u100 100),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2117,Z6819,Z2117,Z2117⟩,⟨(R u121 Z2974 121),Z7646,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z4797 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1355,(R (R Z5784 u56 56) u100 100),Z1355,Z1355⟩,⟨Z2339,Z6980,Z2339,Z2339⟩,Z3237⟩,⟨⟨Z752,(R (R Z4902 u8 8) u72 72),Z752,Z752⟩,⟨Z1520,(R (R Z6117 u21 21) u85 85),Z1520,Z1520⟩,⟨(R u104 Z2481 104),Z7304,(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3386⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3825,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z979 91),Z5361,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1760 u97 97) u100 100),Z6725,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨(R Z2829 u56 56),Z7507,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4558 u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1194,Z5507,Z1194,Z1194⟩,⟨Z2160,Z6872,Z2160,Z2160⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7756,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z656,(R (R Z4819 u8 8) u72 72),Z656,Z656⟩,⟨(R u91 Z1392 91),Z5851,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2379,Z7035,Z2379,Z2379⟩,Z3271⟩,⟨⟨Z774,(R Z5092 u100 100),Z774,Z774⟩,⟨Z1546,Z6284,Z1546,Z1546⟩,⟨Z2574,Z7337,Z2574,Z2574⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1027,Z5401,Z1027,Z1027⟩,⟨(R u101 Z1892 101),Z6764,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u104 Z2895 104),Z7564,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4735 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1231,(R Z5669 u100 100),Z1231,Z1231⟩,⟨(R u108 Z2255 108),Z6926,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z691,(R (R Z4852 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1429 91),Z5954,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2418,Z7084,Z2418,Z2418⟩,Z3301⟩,⟨⟨Z804,Z5145,Z804,Z804⟩,⟨(R u91 Z1584 91),Z6389,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2649 52),Z7396,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4002 u8 8) u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1112,Z5417,Z1112,Z1112⟩,⟨(R u37 Z1972 37),(R (R Z6793 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2939 121),(R (R Z7592 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4770 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5737,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2291 37),Z6949,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3198⟩,⟨⟨(R u74 Z714 74),(R (R Z4876 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1502,Z6044,Z1502,Z1502⟩,⟨Z2464,Z7115,Z2464,Z2464⟩,Z3326⟩,⟨⟨(R u65 Z866 65),(R Z5187 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1623,(R (R Z6442 u21 21) u85 85),Z1623,Z1623⟩,⟨(R u101 Z2732 101),Z7424,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25230 ok25230)
