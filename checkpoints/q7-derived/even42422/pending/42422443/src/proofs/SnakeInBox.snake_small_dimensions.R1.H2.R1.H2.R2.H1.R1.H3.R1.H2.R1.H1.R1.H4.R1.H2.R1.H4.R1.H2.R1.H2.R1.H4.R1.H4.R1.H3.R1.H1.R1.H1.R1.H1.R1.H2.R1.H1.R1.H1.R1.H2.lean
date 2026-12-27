import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s27198 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 57349) (lf 57349)) (node (lf 8412526037914533249156) (lf 8486258962213521129496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044231) (lf 9372026969911710318676) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789404841) (lf 129754989428796) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1206988891270258698) (lf 702645114081869848) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 61027123585039) (lf 8855211860285916020764) (lf 61027123585039) (lf 61027123585039)) (node (lf 51132995510293) (lf 8781541968785162420236) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203773485231) (lf 8781713150650979549278) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671562903) (lf 954870334661230632) (lf 10671562903) (lf 10671562903)) (node (lf 104465954029718) (lf 7084324435803647606824) (lf 104465954029718) (lf 104465954029718)) (node (lf 139103053717661) (lf 8781713109969049321492) (lf 139103053717661) (lf 139103053717661)) (lf 16980549845)) (node (node (lf 2080595991) (lf 963886881576763476) (lf 2080595991) (lf 2080595991)) (node (lf 106115557138605) (lf 9150449846254446313516) (lf 106115557138605) (lf 106115557138605)) (node (lf 107598678058756990325784612) (lf 8781650068370359042084) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 8523751521))) (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 8264925054926368129048) (lf 1384489) (lf 1384489)) (node (lf 876623) (lf 9298276037806919712880) (lf 876623) (lf 876623)) (node (lf 16040960235) (lf 130855037943876) (lf 16040960235) (lf 16040960235))) (node (node (lf 14026924173) (lf 1116999920173121560) (lf 14026924173) (lf 14026924173)) (node (lf 62125695688745) (lf 8486340029205837201436) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098999269653250196) (lf 114358739402766) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 7584210993)) (node (node (lf 12349284500) (lf 1026927928967725100) (lf 12349284500) (lf 12349284500)) (node (lf 12953526425) (lf 8486340035802906968104) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862871) (lf 8560136011600552755226) (lf 140202833862871) (lf 140202833862871)) (lf 8523833403)) (node (node (lf 999903581552459926) (lf 1080987065200279648) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 9372026947921477763116) (lf 4362592303) (lf 4362592303)) (node (lf 134705543946405) (lf 1622086) (lf 134705543946405) (lf 134705543946405)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 1044931881915957412) (lf 9371900836136794882072) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5436465167) (lf 8559982881516640485388) (lf 5436465167) (lf 5436465167)) (node (lf 13429788193594314358828) (lf 129755660517446) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 945840594210685075) (lf 963877533110681628) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 16174686383) (lf 9298167905236374257692) (lf 16174686383) (lf 16174686383)) (node (lf 8255152219) (lf 6493992585651732906004) (lf 8255152219) (lf 8255152219)) (lf 132507057856721)) (node (node (lf 4093878299) (lf 954870335466537012) (lf 4093878299) (lf 4093878299)) (node (lf 1548349) (lf 9371954888128416448552) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 8560280126788628873242) (lf 1843297) (lf 1843297)) (lf 8389369917)) (node (node (lf 1297089473536049176) (lf 1135033563021803622) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 17114325167) (lf 9298023806540972556346) (lf 17114325167) (lf 17114325167)) (node (lf 131407143526599) (lf 103365904662576) (lf 131407143526599) (lf 131407143526599)) (lf 3326223))) (node (node (node (lf 10134610055) (lf 3391859) (lf 10134610055) (lf 10134610055)) (node (lf 97318390243469) (lf 8264852999531353325596) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 8191147079233580695564) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 8560280156475442823248) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657349) (lf 954870333990141982) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447589) (lf 6641602572536254922782) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725987057693) (lf 8117450179329202356244) (lf 68725987057693) (lf 68725987057693)) (lf 137455329886418)) (node (node (lf 86322065875085) (lf 1135014320964337722) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311901) (lf 7084333445201925619756) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101313232) (lf 7305757420083579682852) (lf 15101313232) (lf 15101313232)) (lf 8523735135)) (node (node (lf 88255274414894044026257412) (lf 6641530511643681980440) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 9371954901322555981888) (lf 581699) (lf 581699)) (node (lf 66527500754985) (lf 8560280138883256778800) (lf 66527500754985) (lf 66527500754985)) (lf 3309861)))) (node (node (node (node (lf 286727) (lf 3522871) (lf 286727) (lf 286727)) (node (lf 3154452519) (lf 6641602569237720039448) (lf 3154452519) (lf 3154452519)) (node (lf 1035945575395639430) (lf 9150666047623862812768) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899561) (lf 8781641074365243818044) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 774704907278172292) (lf 878297595049787416) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131404458762415) (lf 7084333436405832597532) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510330785989) (lf 127552744914956) (lf 121510330785989) (lf 121510330785989)) (lf 9372026984762366017710)) (node (node (lf 14429642899) (lf 1116999921246863400) (lf 14429642899) (lf 14429642899)) (node (lf 3825639449) (lf 9150359772062875484200) (lf 3825639449) (lf 3825639449)) (node (lf 1135028616763703452) (lf 8117306067439661121562) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 16443416757)) (node (node (lf 2080563215) (lf 1080980471888609364) (lf 2080563215) (lf 2080563215)) (node (lf 139101174472877) (lf 8265105209906579554348) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307497681093) (lf 120958090969136) (lf 130307497681093) (lf 130307497681093)) (lf 8389599329))) (node (node (node (lf 1335435) (lf 3375445) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 6862999526919656341528) (lf 7046766629) (lf 7046766629)) (node (lf 1695939) (lf 5682263784414951669772) (lf 1695939) (lf 1695939)) (node (lf 16846282987) (lf 8781641078763290329156) (lf 16846282987) (lf 16846282987))) (node (node (lf 13959807116) (lf 711654512359882780) (lf 13959807116) (lf 13959807116)) (node (lf 62126769446957) (lf 8265006121918684200988) (lf 62126769446957) (lf 62126769446957)) (node (lf 1540282755446259734) (lf 114358739402766) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 7584194609)) (node (node (lf 87421711769747) (lf 1135014320024813612) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622809) (lf 9150449844055423057960) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862815) (lf 108861986488346) (lf 140202833862815) (lf 140202833862815)) (lf 16980598971)) (node (node (lf 4362330141) (lf 1135030260728823904) (lf 4362330141) (lf 4362330141)) (node (lf 8523341883) (lf 8486340039101441851438) (lf 8523341883) (lf 8523341883)) (node (lf 9003056068993060733092) (lf 1704016) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260681))) (node (node (node (lf 10000375941) (lf 3457381) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 9371954879332323426328) (lf 1417261) (lf 1417261)) (node (lf 6375989263) (lf 8707601870102859120652) (lf 6375989263) (lf 6375989263)) (node (lf 139104127639781) (lf 8707854103567829532742) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 46732801155093) (lf 1035935127148740636) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686381) (lf 9150611967044938924060) (lf 16174686381) (lf 16174686381)) (node (lf 14832853203) (lf 114359142055956) (lf 14832853203) (lf 14832853203)) (lf 1085498367919587504)) (node (node (lf 51129237069845) (lf 1116999922052169780) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723839311931) (lf 9298185926231953539112) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338129) (lf 107763145932836) (lf 6510338129) (lf 6510338129)) (lf 139105067180221)) (node (node (lf 15235063971) (lf 1135039060579942512) (lf 15235063971) (lf 15235063971)) (node (lf 4362575929) (lf 8265096213702441074752) (lf 4362575929) (lf 4362575929)) (node (lf 1044962122311188646) (lf 7674737344151785357360) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3277077))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577741) (lf 6641584557038233780252) (lf 130304007577741) (lf 130304007577741)) (node (lf 16175079633) (lf 8560136003903971360780) (lf 16175079633) (lf 16175079633)) (node (lf 110621361578709332567834702) (lf 130856648556636) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 117110136283269) (lf 1026927928028200990) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859460773) (lf 8264916051025648255006) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839492374438441861148) (lf 8117459186528457113620) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8121131093)) (node (node (lf 121506572230797) (lf 1008911878976176192) (lf 121506572230797) (lf 121506572230797)) (node (lf 95509714830349899919687708) (lf 9297942734051098345516) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 15772459235) (lf 8117450188125295378468) (lf 15772459235) (lf 15772459235)) (lf 140203773386943)) (node (node (lf 99517413499043) (lf 8264843990133075312664) (lf 99517413499043) (lf 99517413499043)) (node (lf 1859779) (lf 9371972915721065496640) (lf 1859779) (lf 1859779)) (node (lf 62129454227497) (lf 8707863098672456384560) (lf 62129454227497) (lf 62129454227497)) (lf 3457321)))) (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (node (lf 11745435815) (lf 7895981166252251250712) (lf 11745435815) (lf 11745435815)) (node (lf 581701) (lf 9372063005305799114848) (lf 581701) (lf 581701)) (node (lf 1080992019110461608) (lf 8560181070686570725444) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9961593105863866925062) (lf 864774700667502616) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1071961176731410598) (lf 7084360458003596869660) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 121510330671253) (lf 8560280119092047478796) (lf 121510330671253) (lf 121510330671253)) (lf 9372022478413690945710)) (node (node (lf 1253401) (lf 878300894926897196) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 8264925063722461151272) (lf 3825541145) (lf 3825541145)) (node (lf 53332690001951) (lf 114359544709146) (lf 53332690001951) (lf 53332690001951)) (lf 16712106216)) (node (node (lf 87421577519247) (lf 1008923977362178134) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905906333) (lf 9150593961442522431532) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307766132933) (lf 108864268189756) (lf 130307766132933) (lf 130307766132933)) (lf 8389402689))) (node (node (node (lf 1597603) (lf 3490135) (lf 1597603) (lf 1597603)) (node (lf 97318121824421) (lf 8264979098121896673304) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794243) (lf 7231790286609372577804) (lf 1794243) (lf 1794243)) (node (lf 68727060930661) (lf 8781695121958818873412) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1204243) (lf 810733704162213916) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333678124) (lf 9150449837458353291292) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 122060220809414) (lf 129751902421006) (lf 122060220809414) (lf 122060220809414)) (lf 62129454063665)) (node (node (lf 6862900449933387776138) (lf 1008913530592428078) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11585104751533025091610) (lf 8855392010868080934952) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 140202699579551) (lf 114359544709146) (lf 140202699579551) (lf 140202699579551)) (lf 16846250171)) (node (node (lf 6510092319) (lf 1144037463741677664) (lf 6510092319) (lf 6510092319)) (node (lf 12953575611) (lf 9297996781644673400884) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616135) (lf 1802332) (lf 61029942616135) (lf 61029942616135)) (lf 3260685))) (node (node (node (lf 13221666949) (lf 3178861) (lf 13221666949) (lf 13221666949)) (node (lf 33538393350157) (lf 9298239960631389061144) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040730831) (lf 108861046964236) (lf 16040730831) (lf 16040730831)) (node (lf 132507057823917) (lf 8781650087062056714310) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 83418980840616371656237074) (lf 1116999920441557020) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 16174817457) (lf 9150666010240467468316) (lf 16174817457) (lf 16174817457)) (node (lf 16846151899) (lf 96766955749396) (lf 16846151899) (lf 16846151899)) (lf 1007733)) (node (node (lf 6241361941) (lf 878307492936286266) (lf 6241361941) (lf 6241361941)) (node (lf 33539064438813) (lf 9298194933431208296488) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510321745) (lf 120957285662756) (lf 6510321745) (lf 6510321745)) (lf 139104664395965)) (node (node (lf 29139809902627) (lf 1135043458626453624) (lf 29139809902627) (lf 29139809902627)) (node (lf 532529) (lf 9371900858127027437632) (lf 532529) (lf 532529)) (node (lf 62129454243941) (lf 8191291214212866113584) (lf 62129454243941) (lf 62129454243941)) (lf 3277083))) (node (node (node (lf 122891) (lf 3539321) (lf 122891) (lf 122891)) (node (lf 130304812884109) (lf 8412471988117571960860) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698586323) (lf 8191237151226128269324) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735787) (lf 129757942218856) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822230218758660702340) (lf 1134993976845107230) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098981675319459988) (lf 8264979101420431556638) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 139103322218715) (lf 8560226080294565445652) (lf 139103322218715) (lf 139103322218715)) (lf 7852564565)) (node (node (lf 121508719730837) (lf 1080969473014235200) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187757) (lf 9297969755648862617644) (lf 106115557187757) (lf 106115557187757)) (node (lf 15772442787) (lf 120957285662756) (lf 15772442787) (lf 15772442787)) (lf 140203706269886)) (node (node (lf 99517145063557) (lf 6346391613663047041048) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377182341) (lf 9298239982621621616704) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121098345) (lf 8117450201319434911804) (lf 8121098345) (lf 8121098345)) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (node (lf 11745419399) (lf 9150359763266782461976) (lf 11745419399) (lf 11745419399)) (node (lf 663621) (lf 9150666049822886068324) (lf 663621) (lf 663621)) (node (lf 1925227) (lf 120959433146436) (lf 1925227) (lf 1925227))) (node (node (lf 11745353871) (lf 1008913529116033048) (lf 11745353871) (lf 11745353871)) (node (lf 1450033) (lf 9371756723147742019612) (lf 1450033) (lf 1450033)) (node (lf 990909030104334484) (lf 8781695091172493295628) (lf 990909030104334484) (lf 990909030104334484)) (lf 62129856946257)) (node (node (lf 101165338640532) (lf 878307491996762156) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416622761) (lf 8264952085320225423400) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664121374) (lf 8707655920994969059354) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 16712007864)) (node (node (lf 122606218043535) (lf 1135024766928781398) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401632412) (lf 9371972904725949218860) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 128108474179749) (lf 108864805060676) (lf 128108474179749) (lf 128108474179749)) (lf 7584096321))) (node (node (node (lf 172037) (lf 3277149) (lf 172037) (lf 172037)) (node (lf 128104984289445) (lf 8855301930079440338968) (lf 128104984289445) (lf 128104984289445)) (node (lf 1925259) (lf 84671790792716) (lf 1925259) (lf 1925259)) (node (lf 13429788193594314408036) (lf 8560226107782356140102) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10403094675) (lf 864776899690758172) (lf 10403094675) (lf 10403094675)) (node (lf 11879702697) (lf 9371909845535072895004) (lf 11879702697) (lf 11879702697)) (node (lf 999917328870719638) (lf 84672327663636) (lf 999917328870719638) (lf 999917328870719638)) (lf 132507192107185)) (node (node (lf 8043618172539877081226) (lf 1135014320159031342) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 137451705696443) (lf 8486511172588747358248) (lf 137451705696443) (lf 137451705696443)) (node (lf 9371954918371161194654) (lf 122056126218266) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 8389615709)) (node (node (lf 6510092313) (lf 1135032463510175844) (lf 6510092313) (lf 6510092313)) (node (lf 12819325103) (lf 8855446060660679245876) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777123) (lf 1949806) (lf 131407277777123) (lf 131407277777123)) (lf 3211535))) (node (node (node (lf 122887) (lf 3162479) (lf 122887) (lf 122887)) (node (lf 59927477723173) (lf 9372080980121890029592) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893165199) (lf 130851279847436) (lf 13893165199) (lf 13893165199)) (node (lf 1080994218402152620) (lf 120960238452816) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117108257235091) (lf 1144021518205829148) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987297813) (lf 9372062967922403770396) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029675162) (lf 103364025614356) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2007251)) (node (node (lf 33537050976269) (lf 1035935129162006586) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977629) (lf 9372026945722454507560) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709958095056) (lf 96768029491236) (lf 123709958095056) (lf 123709958095056)) (lf 1139548161054572732)) (node (node (lf 55528894341157) (lf 1144052856904466556) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115624304816) (lf 8486511185782886891584) (lf 106115624304816) (lf 106115624304816)) (node (lf 66528037642343) (lf 127555160834096) (lf 66528037642343) (lf 66528037642343)) (lf 3277089))) (node (node (node (lf 1269899) (lf 3416479) (lf 1269899) (lf 1269899)) (node (lf 1062952877965025420) (lf 9371702679952213475356) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14698569875) (lf 108861046964236) (lf 14698569875) (lf 14698569875)) (node (lf 140203907735759) (lf 8707908158857985982556) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080579607) (lf 878300894658461736) (lf 2080579607) (lf 2080579607)) (node (lf 1515671) (lf 8855301933377975222302) (lf 1515671) (lf 1515671)) (node (lf 139103053766813) (lf 129752305074196) (lf 139103053766813) (lf 139103053766813)) (lf 16712114405)) (node (node (lf 990895282651873428) (lf 1135012668542779456) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139100906021045) (lf 9150422824656682041388) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930430971941) (lf 130852890460196) (lf 59930430971941) (lf 59930430971941)) (lf 8523849793)) (node (node (lf 125906229436549) (lf 8855148807692109463576) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276495052932) (lf 9372081002112122585152) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789404901) (lf 114361826410556) (lf 132506789404901) (lf 132506789404901)) (lf 3375413))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 8855193843688383250456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575865442498) (lf 9372081013107238862932) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136904835915945) (lf 130854501072956) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9887652997285959254020) (lf 878287699444989976) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 91277957943850287122137102) (lf 9150359765465805717532) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327672045589) (lf 114358605185036) (lf 64327672045589) (lf 64327672045589)) (lf 140203773452463)) (node (node (lf 10268893319) (lf 1008913530189774888) (lf 10268893319) (lf 10268893319)) (node (lf 1515577) (lf 8264916056523206393896) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520916) (lf 7231862351899992031258) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 16980549813)) (node (node (lf 2080595983) (lf 1008922877850550356) (lf 2080595983) (lf 2080595983)) (node (lf 106115557138589) (lf 9298023798844391161900) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307766132963) (lf 8781713118765142343716) (lf 130307766132963) (lf 130307766132963)) (lf 8523751489))) (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (node (lf 3288670247) (lf 9150368770466037219352) (lf 3288670247) (lf 3288670247)) (node (lf 647179) (lf 9372063014101892137072) (lf 647179) (lf 647179)) (node (lf 15906726115) (lf 8191345268403510935620) (lf 15906726115) (lf 15906726115))) (node (node (lf 14027202703) (lf 1134990678310223896) (lf 14027202703) (lf 14027202703)) (node (lf 62126769446959) (lf 9150422815860589019164) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 1163278) (lf 1761367) (lf 1761367)) (lf 62129856716849)) (node (node (lf 1269787) (lf 1080971124496269356) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 8265006128515753967656) (lf 16711688377) (lf 16711688377)) (node (lf 123710025162911) (lf 107762474844186) (lf 123710025162911) (lf 123710025162911)) (lf 17114833147)) (node (node (lf 999903581552459918) (lf 1080987068958376032) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592287) (lf 9298276000423524368428) (lf 4362592287) (lf 4362592287)) (node (lf 9003074085041039229124) (lf 120959567364166) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3342687) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962468516) (lf 8855446045267516456984) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7449731143) (lf 90169349013516) (lf 7449731143) (lf 7449731143)) (node (lf 132507057873125) (lf 130855172161606) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1220629) (lf 1008892087766876188) (lf 1220629) (lf 1220629)) (node (lf 11879686313) (lf 9371954881531346681884) (lf 11879686313) (lf 11879686313)) (node (lf 6241869851) (lf 90169885884436) (lf 6241869851) (lf 6241869851)) (lf 132507057856689)) (node (node (lf 6241361947) (lf 1008913530995081268) (lf 6241361947) (lf 6241361947)) (node (lf 35738222026805) (lf 8486529186987256873000) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051153) (lf 8707908122574102265882) (lf 53332690051153) (lf 53332690051153)) (lf 68726792364093)) (node (node (lf 1297089473536032792) (lf 1117024658312331376) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 17114325151) (lf 9371810782835944980538) (lf 17114325151) (lf 17114325151)) (node (lf 131407143297191) (lf 107763951239216) (lf 131407143297191) (lf 131407143297191)) (lf 3178773))) (node (node (node (lf 11208351879) (lf 3539315) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577765) (lf 9371657643955939688476) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513271053890756686) (lf 8707655913298387664908) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 61030076833839) (lf 122060555403356) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 99516339658901) (lf 963857191004717086) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447573) (lf 6862963501421172195358) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725718556701) (lf 8560172037099036901396) (lf 68725718556701) (lf 68725718556701)) (lf 2007157)) (node (node (lf 103914386186389) (lf 954868683447631936) (lf 103914386186389) (lf 103914386186389)) (node (lf 33538661785629) (lf 7895990184446622285868) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101296848) (lf 103365099356196) (lf 15101296848) (lf 15101296848)) (lf 14093884496544365527102)) (node (node (lf 88255274414894044227608580) (lf 6862891440528599253016) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1614019) (lf 8855464081656258527296) (lf 1614019) (lf 1614019)) (node (lf 7047274537) (lf 8707854091473201627184) (lf 7047274537) (lf 7047274537)) (lf 3375401)))) (node (node (node (node (lf 548871) (lf 3359035) (lf 548871) (lf 548871)) (node (lf 6912548903) (lf 6862963498122637312024) (lf 6912548903) (lf 6912548903)) (node (lf 8486466157489704943750) (lf 9298240000213807661152) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803241) (lf 7674737355146901635140) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1171471) (lf 878300893584719896) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 8264925057125391384604) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510330785941) (lf 129751768203276) (lf 121510330785941) (lf 121510330785941)) (lf 8855513644349823500462)) (node (node (lf 10671546503) (lf 1134999474403246120) (lf 10671546503) (lf 10671546503)) (node (lf 8120639541) (lf 9297933724652820332584) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232471708) (lf 8707601877799440515098) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 2039929)) (node (node (lf 4228112399) (lf 1117009268907638868) (lf 4228112399) (lf 4228112399)) (node (lf 139101174472861) (lf 9371909854331165917228) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307497681061) (lf 127555160834096) (lf 130307497681061) (lf 130307497681061)) (lf 8389599297))) (node (node (node (lf 1597579) (lf 3391829) (lf 1597579) (lf 1597579)) (node (lf 3825606697) (lf 7084360455804573614104) (lf 3825606697) (lf 3825606697)) (node (lf 1794255) (lf 81373255860236) (lf 1794255) (lf 1794255)) (node (lf 1126030764565946594) (lf 8560289157077627813956) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 114361021612172) (lf 878294296783290396) (lf 114361021612172) (lf 114361021612172)) (node (lf 62126769446953) (lf 8412580074508629049372) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976631495) (lf 120955809267726) (lf 122609976631495) (lf 122609976631495)) (lf 62129722499121)) (node (node (lf 102815008792731) (lf 864786795295408174) (lf 102815008792731) (lf 102815008792731)) (node (lf 9150449853405299277976) (lf 9298023796645367906344) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699612375) (lf 8117459189826991996954) (lf 140202699612375) (lf 140202699612375)) (lf 17114816747)) (node (node (lf 6509813789) (lf 1135030264486920288) (lf 6509813789) (lf 6509813789)) (node (lf 4228243487) (lf 8265006131814288850990) (lf 4228243487) (lf 4228243487)) (node (lf 9003074083391570215076) (lf 120960238452816) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178765))) (node (node (node (lf 11074117765) (lf 3359079) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350181) (lf 8855464059666025971736) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449731087) (lf 8781388846397831544844) (lf 7449731087) (lf 7449731087)) (node (lf 130307900350637) (lf 8781641079862801956934) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 46732801187861) (lf 1080949681804935196) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460905) (lf 9371972895929856196636) (lf 12953460905) (lf 12953460905)) (node (lf 16846135515) (lf 1212436) (lf 16846135515) (lf 16846135515)) (lf 1085498367919390896)) (node (node (lf 51129237069837) (lf 1135014320561684532) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504365) (lf 9371972902526925963304) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338129) (lf 108862657576996) (lf 6510338129) (lf 6510338129)) (lf 139105067049149)) (node (node (lf 15235080355) (lf 1144046256076603504) (lf 15235080355) (lf 15235080355)) (node (lf 4362575921) (lf 8855392024062220468288) (lf 4362575921) (lf 4362575921)) (node (lf 1071984270166769830) (lf 108863462883376) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3326229))) (node (node (node (lf 335897) (lf 3424633) (lf 335897) (lf 335897)) (node (lf 103915460010125) (lf 6862945485923151052828) (lf 103915460010125) (lf 103915460010125)) (node (lf 131956429430990) (lf 7305793435686459179020) (lf 131956429430990) (lf 131956429430990)) (node (lf 110620845065368920025317422) (lf 127558247841886) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6641530511650192507012) (lf 1080971123556745246) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098981675520925860) (lf 9371720695450234617886) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12839492372788973043740) (lf 8560181044298291658772) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8121131061)) (node (node (lf 121508719730843) (lf 1008913531800387648) (lf 121508719730843) (lf 121508719730843)) (node (lf 95509714830349899919622172) (lf 6862999537914772619308) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15369789603) (lf 8191237164420267802660) (lf 15369789603) (lf 15369789603)) (lf 140204511707358)) (node (node (lf 125906229436579) (lf 8412417942723020161048) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 8855473088855513284672) (lf 1613893) (lf 1613893)) (node (lf 8121032805) (lf 8781650074967428808752) (lf 8121032805) (lf 8121032805)) (lf 3522857)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 8264916047727113371672) (lf 15503532199) (lf 15503532199)) (node (lf 663623) (lf 9372081019704308629600) (lf 663623) (lf 663623)) (node (lf 1117020816129425576) (lf 114362363281476) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9961593105864873598986) (lf 878307490654584856) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1071953480082833550) (lf 8264952078723155656732) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 134705007206549) (lf 8707854071681992327180) (lf 134705007206549) (lf 134705007206549)) (lf 1974385)) (node (node (lf 204823) (lf 837764098019508268) (lf 204823) (lf 204823)) (node (lf 8120639529) (lf 8855220874082240544808) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 1261594) (lf 69825498701855) (lf 69825498701855)) (lf 136905574121656)) (node (node (lf 105014032031887) (lf 1026938375871692886) (lf 105014032031887) (lf 105014032031887)) (node (lf 7084401006900703232156) (lf 9298167914032467279916) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307766132901) (lf 1540156) (lf 130307766132901) (lf 130307766132901)) (lf 8121098337))) (node (node (node (lf 7158066364012550996100) (lf 3539287) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 9150422813661565763608) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925315) (lf 81373255860236) (lf 1925315) (lf 1925315)) (node (lf 62129722662957) (lf 8781713136357328388164) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1812111379) (lf 878300893853155356) (lf 1812111379) (lf 1812111379)) (node (lf 11216124835161333678120) (lf 9298023790048298139676) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 122060220809366) (lf 130851414065166) (lf 122060220809366) (lf 122060220809366)) (lf 7583965233)) (node (node (lf 8043492070650799079562) (lf 1026927929101942830) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105016045559963) (lf 9298113868637915480104) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699514015) (lf 8117504225823265783834) (lf 140202699514015) (lf 140202699514015)) (lf 16846119099)) (node (node (lf 4362313753) (lf 1035953271707844708) (lf 4362313753) (lf 4362313753)) (node (lf 12953575599) (lf 7822284277342989189172) (lf 12953575599) (lf 12953575599)) (node (lf 61029808365639) (lf 1818718) (lf 61029808365639) (lf 61029808365639)) (lf 3293453))) (node (node (node (lf 13221798021) (lf 3195245) (lf 13221798021) (lf 13221798021)) (node (lf 59927477755949) (lf 9372026936926361485336) (lf 59927477755949) (lf 59927477755949)) (node (lf 14027448463) (lf 1146892) (lf 14027448463) (lf 14027448463)) (node (lf 139104396091565) (lf 8707908146763358076998) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 83418980840616371454885892) (lf 1134992877333479452) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8855301943827497320616) (lf 9298239962830412316700) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967070875) (lf 8117360107336654782484) (lf 14967070875) (lf 14967070875)) (lf 1666398940121808978)) (node (node (lf 4093878285) (lf 954870335869190202) (lf 4093878285) (lf 4093878285)) (node (lf 68723570860077) (lf 9371981909726180720680) (lf 68723570860077) (lf 68723570860077)) (node (lf 794717) (lf 122056797306916) (lf 794717) (lf 794717)) (lf 139104127525053)) (node (node (lf 29140078370853) (lf 1144050654123114616) (lf 29140078370853) (lf 29140078370853)) (node (lf 869299194305118384) (lf 8265105220901695832128) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500755045) (lf 8560226095687728234544) (lf 66527500755045) (lf 66527500755045)) (lf 3326235))) (node (node (node (lf 221195) (lf 3187075) (lf 221195) (lf 221195)) (node (lf 846773498580074636) (lf 8486258964412544385052) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916691) (lf 8560172032700990390284) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090799) (lf 130857453863016) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7822230220957683957892) (lf 1135014319085289502) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1396149973103722518) (lf 8486340030305348829214) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 123709890977949) (lf 120956211920916) (lf 123709890977949) (lf 123709890977949)) (lf 7852564533)) (node (node (lf 121508719730829) (lf 1080971125838446656) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187741) (lf 9371756731943835041836) (lf 106115557187741) (lf 106115557187741)) (node (lf 8634112179769926238370) (lf 122056797306916) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 8523849849)) (node (node (lf 125906229469349) (lf 6862900447727854010392) (lf 125906229469349) (lf 125906229469349)) (node (lf 125358554259650) (lf 9372026958916594040896) (lf 125358554259650) (lf 125358554259650)) (node (lf 66528037642281) (lf 8560172059089269456956) (lf 66528037642281) (lf 66528037642281)) (lf 3244337)))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 9297933715856727310360) (lf 15503581351) (lf 15503581351)) (node (lf 860229) (lf 9298240002412830916708) (lf 860229) (lf 860229)) (node (lf 7449976939) (lf 122058944790596) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892837519) (lf 1026927927625547800) (lf 13892837519) (lf 13892837519)) (node (lf 26941189365801) (lf 7084387479601361141788) (lf 26941189365801) (lf 26941189365801)) (node (lf 1098999269653364884) (lf 8781713105571002810380) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 62129856946225)) (node (node (lf 10268885140) (lf 954870334929666092) (lf 10268885140) (lf 10268885140)) (node (lf 12416622745) (lf 8855247895680004816936) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195735) (lf 7231970438291049119770) (lf 123710025195735) (lf 123710025195735)) (lf 2056315)) (node (node (lf 122608365592719) (lf 1144031966183538774) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298010295745849426076) (lf 9298194935630231552044) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134706081079493) (lf 1605700) (lf 134706081079493) (lf 134706081079493)) (lf 14167666970339222224960))) (node (node (node (lf 303109) (lf 3342685) (lf 303109) (lf 303109)) (node (lf 128105521160357) (lf 9298023787849274884120) (lf 128105521160357) (lf 128105521160357)) (node (lf 1053962173398139018) (lf 6936669403027247153164) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 13429734148749317144620) (lf 120959567364166) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14161191059) (lf 878307490923020316) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849705) (lf 8486511165991677591580) (lf 132503030849705) (lf 132503030849705)) (node (lf 1794139) (lf 8117261028144852451348) (lf 1794139) (lf 1794139)) (lf 132507192074449)) (node (node (lf 1286173) (lf 878304193998700596) (lf 1286173) (lf 1286173)) (node (lf 1126004373065261210) (lf 8855446054063609479208) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9371954918371161129118) (lf 127553684439066) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 8389566557)) (node (node (lf 1297071879068287000) (lf 1144039662764933220) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 12819325087) (lf 9298239976024551850036) (lf 12819325087) (lf 12819325087)) (node (lf 128108608643271) (lf 122060555403356) (lf 128108608643271) (lf 128108608643271)) (lf 3244303))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 59926403915789) (lf 6862900449926877265948) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845519) (lf 7305703363693911605260) (lf 16040845519) (lf 16040845519)) (node (lf 1135039063399415980) (lf 122059750096976) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 99516339626131) (lf 878300893987373086) (lf 99516339626131) (lf 99516339626131)) (node (lf 11363716799950966136868) (lf 9372080982320913285148) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1810525) (lf 8117414150532183326740) (lf 1810525) (lf 1810525)) (lf 2056419)) (node (node (lf 51129237020685) (lf 1080971125435793466) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311925) (lf 9298275998224501112872) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709958095056) (lf 8117360116132747804708) (lf 123709958095056) (lf 123709958095056)) (lf 1139548160517701820)) (node (node (lf 88253503491431971867082756) (lf 5829873772398985314328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115624272048) (lf 8855446067257749012544) (lf 106115624272048) (lf 106115624272048)) (node (lf 7584161895) (lf 129754184122416) (lf 7584161895) (lf 7584161895)) (lf 3326241))) (node (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 6641602571436743295004) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 8117459182130410602508) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203907735727) (lf 8781695135152958406748) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5838675991) (lf 878304193193394216) (lf 5838675991) (lf 5838675991)) (node (lf 1564839) (lf 6420241649148895789096) (lf 1564839) (lf 1564839)) (node (lf 139103322218709) (lf 130851816718356) (lf 139103322218709) (lf 139103322218709)) (lf 16712114389)) (node (node (lf 990895282651873420) (lf 1135014321366990912) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 103916399599773) (lf 9297996777246626889772) (lf 103916399599773) (lf 103916399599773)) (node (lf 57731139018789) (lf 8191345250811324891172) (lf 57731139018789) (lf 57731139018789)) (lf 8523817073)) (node (node (lf 6641602578041397330052) (lf 7084306412609045069848) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276495052932) (lf 9298167936022699835476) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835916005) (lf 120958896275516) (lf 136904835916005) (lf 136904835916005)) (lf 3391797))))) (node (node (node (node (node (lf 286725) (lf 3473719) (lf 286725) (lf 286725)) (node (lf 8412526040113757855876) (lf 9150341748868272947224) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 963883583311200390) (lf 8855464099248444571744) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803301) (lf 8191345264005464424508) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10537246853) (lf 878294296514854936) (lf 10537246853) (lf 10537246853)) (node (lf 97318524477583) (lf 9371720694350722990108) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308438262509879316) (lf 120955675049996) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 140203773255855)) (node (node (lf 14429659287) (lf 1026927928699289640) (lf 14429659287) (lf 14429659287)) (node (lf 4362543157) (lf 8412490009113151242280) (lf 4362543157) (lf 4362543157)) (node (lf 1008927827197329564) (lf 7305649328194964455450) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 16443547861)) (node (node (lf 4228112411) (lf 1026937276360065108) (lf 4228112411) (lf 4228112411)) (node (lf 139101174472885) (lf 9371810775139363586092) (lf 139101174472885) (lf 139101174472885)) (node (lf 128108474425541) (lf 107763951239216) (lf 128108474425541) (lf 128108474425541)) (lf 8523620417))) (node (node (node (lf 1597575) (lf 3293521) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 9297942723055982067736) (lf 3288670245) (lf 3288670245)) (node (lf 876635) (lf 9372081028500401651824) (lf 876635) (lf 876635)) (node (lf 16846266603) (lf 8560280149878373056580) (lf 16846266603) (lf 16846266603))) (node (node (lf 14027202701) (lf 1135014318682636312) (lf 14027202701) (lf 14027202701)) (node (lf 35737416605737) (lf 9297996768450533867548) (lf 35737416605737) (lf 35737416605737)) (node (lf 1540282755446358038) (lf 8560172033800502018062) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 7584194665)) (node (node (lf 85231410240267290920763402) (lf 1116999921515298860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416524441) (lf 8412580081105698816040) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862863) (lf 8117450182627737239578) (lf 140202833862863) (lf 140202833862863)) (lf 16980599019)) (node (node (lf 999903581552427150) (lf 1117015862219309152) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228341807) (lf 9372062976718496792620) (lf 4228341807) (lf 4228341807)) (node (lf 9003074085041039229092) (lf 127556637229126) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211529))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 1044936280432255142) (lf 9150593950447406153752) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 5302181903) (lf 8117306059743079727116) (lf 5302181903) (lf 5302181903)) (node (lf 139104396091627) (lf 8191345269503022563398) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 29139004497941) (lf 1008913529384468508) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460909) (lf 8486529180390187106332) (lf 12953460909) (lf 12953460909)) (node (lf 6376087579) (lf 107762072190996) (lf 6376087579) (lf 6376087579)) (lf 132507057660081)) (node (node (lf 15944730714125) (lf 1026927929504596020) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222026797) (lf 8855464068462118993960) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510338141) (lf 8781713113267584204826) (lf 6510338141) (lf 6510338141)) (lf 114852565098911132447113276)) (node (node (lf 1335331) (lf 1117024662070427760) (lf 1335331) (lf 1335331)) (node (lf 9371810785588751483038) (lf 8486511182484352008250) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1071984270166999238) (lf 8560172052492199690288) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3195157))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511117) (lf 6346436651858344083484) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101206735) (lf 8781442889593360089100) (lf 15101206735) (lf 15101206735)) (node (lf 69826438324271) (lf 127558113624156) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117108257235077) (lf 963877533244899358) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973625493) (lf 7822194193255813709854) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839492374438441861204) (lf 8707745989688981749780) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8389599349)) (node (node (lf 121506572230805) (lf 954870336271843392) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570810925) (lf 8264925065921484406828) (lf 68723570810925) (lf 68723570810925)) (node (lf 6913040483) (lf 7305793448880598712356) (lf 6913040483) (lf 6913040483)) (lf 140204578824415)) (node (node (lf 95119098552483) (lf 7084252369413516525592) (lf 95119098552483) (lf 95119098552483)) (node (lf 1630403) (lf 9150611986836148224064) (lf 1630403) (lf 1630403)) (node (lf 66528037642341) (lf 8781641067768174051376) (lf 66528037642341) (lf 66528037642341)) (lf 3408169)))) (node (node (node (node (lf 286739) (lf 3440955) (lf 286739) (lf 286739)) (node (lf 6912598055) (lf 7084324427007554584600) (lf 6912598055) (lf 6912598055)) (node (lf 5436399685) (lf 9372026976508780085344) (lf 5436399685) (lf 5436399685)) (node (lf 1117024664621465828) (lf 108864805060676) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9961448981879698046982) (lf 837753102903230488) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131404458745999) (lf 8855220867485170778140) (lf 131404458745999) (lf 131404458745999)) (node (lf 117112149942421) (lf 130851279847436) (lf 117112149942421) (lf 117112149942421)) (lf 9372026984762365821102)) (node (node (lf 14429708439) (lf 1135014319756378152) (lf 14429708439) (lf 14429708439)) (node (lf 4362543145) (lf 9371720700947792756776) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 103364428267546) (lf 1826911) (lf 1826911)) (lf 1693419988130267192)) (node (node (lf 6375596047) (lf 1135023667417153620) (lf 6375596047) (lf 6375596047)) (node (lf 139100905971885) (lf 8486511174787770613804) (lf 139100905971885) (lf 139100905971885)) (node (lf 125909316706469) (lf 129754184122416) (lf 125909316706469) (lf 125909316706469)) (lf 8389533793))) (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (node (lf 7046832169) (lf 8264952076524132401176) (lf 7046832169) (lf 7046832169)) (node (lf 1925327) (lf 6493920523659648335884) (lf 1925327) (lf 1925327)) (node (lf 1941613) (lf 8707863109667572662340) (lf 1941613) (lf 1941613))) (node (node (lf 13960085646) (lf 774704907143184412) (lf 13960085646) (lf 13960085646)) (node (lf 11215908654132681343016) (lf 8486367050803601473564) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 118211661586583) (lf 122055320911886) (lf 118211661586583) (lf 118211661586583)) (lf 7584161873)) (node (node (lf 120407194837147) (lf 878307492130979886) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 9371810772940340330536) (lf 1531963) (lf 1531963)) (node (lf 122610245099679) (lf 8560181047596826542106) (lf 122610245099679) (lf 122610245099679)) (lf 17114816731)) (node (node (lf 4362330137) (lf 1144037459110920203) (lf 4362330137) (lf 4362330137)) (node (lf 8523341871) (lf 7084387492795500675124) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041038983332) (lf 122059750096976) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195149))) (node (node (node (lf 13221601413) (lf 3408231) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 9150611964845915668504) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 96766418878476) (lf 14027448519) (lf 14027448519)) (node (lf 139104127639725) (lf 8560289158177139441734) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 83417800140907063963435012) (lf 1080971123422527516) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607913) (lf 8855473069064303984668) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832853147) (lf 120956211920916) (lf 14832853147) (lf 14832853147)) (lf 1085498367650955440)) (node (node (lf 1946329101) (lf 1144021519816441908) (lf 1946329101) (lf 1946329101)) (node (lf 33539064504349) (lf 8855473075661373751336) (lf 33539064504349) (lf 33539064504349)) (node (lf 794719) (lf 114360215797796) (lf 794719) (lf 794719)) (lf 139104664527069)) (node (node (lf 124255955353763) (lf 1144046259834699888) (lf 124255955353763) (lf 124255955353763)) (node (lf 4362575921) (lf 9150539929242110165056) (lf 4362575921) (lf 4362575921)) (node (lf 1071983720075411622) (lf 114361021104176) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3162395))) (node (node (node (lf 1188972293469028356) (lf 3449251) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 130304812884133) (lf 7084306414808068325404) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167571) (lf 107761535320076) (lf 5839167571) (lf 5839167571)) (node (lf 110621361578709332567638062) (lf 129757271130206) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7822122132367603810436) (lf 1116979578335592478) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1098981675520925844) (lf 8855220868584682405918) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 12839492374438441811996) (lf 8707754996888236507156) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8389566549)) (node (node (lf 103914386137229) (lf 1026927930309902400) (lf 103914386137229) (lf 103914386137229)) (node (lf 95509714816837451367415836) (lf 7084360466799689891884) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15772475619) (lf 108862657576996) (lf 15772475619) (lf 15772475619)) (lf 140204511707326)) (node (node (lf 95119098552453) (lf 8855139800492854706200) (lf 95119098552453) (lf 95119098552453)) (node (lf 6778691653) (lf 9298194946625347829824) (lf 6778691653) (lf 6778691653)) (node (lf 66527500738601) (lf 8781713125362212110384) (lf 66527500738601) (lf 66527500738601)) (lf 3440943)))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 11745419427) (lf 8486276976612030644248) (lf 11745419427) (lf 11745419427)) (node (lf 860231) (lf 8855473108646722584676) (lf 860231) (lf 860231)) (node (lf 1117024664621465768) (lf 8117504248913009967172) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 10671480967) (lf 954846693215076376) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176731410574) (lf 8855247889082935050268) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 134704470204565) (lf 8781641047976964751372) (lf 134704470204565) (lf 134704470204565)) (lf 62129856946281)) (node (node (lf 204821) (lf 878304193461829676) (lf 204821) (lf 204821)) (node (lf 8120639513) (lf 9297942731852075089960) (lf 8120639513) (lf 8120639513)) (node (lf 69825364418591) (lf 120956614574106) (lf 69825364418591) (lf 69825364418591)) (lf 16712106168)) (node (node (lf 122606218076303) (lf 1080981571400237142) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401697964) (lf 9371954890327439704108) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134705812644037) (lf 129754989428796) (lf 134705812644037) (lf 134705812644037)) (lf 8121098305))) (node (node (node (lf 1089541) (lf 3178845) (lf 1089541) (lf 1089541)) (node (lf 128104984289447) (lf 7822284261949826400280) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925339) (lf 8117234002149041668108) (lf 1925339) (lf 1925339)) (node (lf 68727060930605) (lf 114362497499206) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5570207763) (lf 837755301926486044) (lf 5570207763) (lf 5570207763)) (node (lf 11216124835161333661736) (lf 9371810766343270563868) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 118211594469526) (lf 7231817312605183361044) (lf 118211594469526) (lf 118211594469526)) (lf 132507192107241)) (node (node (lf 8043618172539944263818) (lf 1080971124630487086) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 138001394393243) (lf 9371900844932887904296) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161194702) (lf 8560226083593100328986) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9372081034554964132026)) (node (node (lf 6509797401) (lf 1080989267981631588) (lf 6509797401) (lf 6509797401)) (node (lf 12953575583) (lf 8855301945472603127860) (lf 12953575583) (lf 12953575583)) (node (lf 13208364209916567371814) (lf 1900648) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3326221))) (node (node (node (lf 882795696851353733) (lf 3309933) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 59926672416781) (lf 9298275989428408090648) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972615) (lf 120955675049996) (lf 14966972615) (lf 14966972615)) (node (lf 139104127590573) (lf 8781695123058330501190) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83418980840616371656237060) (lf 1135014318951071772) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 9372026939125384740892) (lf 1482805) (lf 1482805)) (node (lf 14698569883) (lf 8560081965106489327636) (lf 14698569883) (lf 14698569883)) (lf 2056437)) (node (node (lf 6241361933) (lf 1008908580441292858) (lf 6241361933) (lf 6241361933)) (node (lf 68723570860061) (lf 9150666016837537234984) (lf 68723570860061) (lf 68723570860061)) (node (lf 794705) (lf 129753378816036) (lf 794705) (lf 794705)) (lf 1139548161054703836)) (node (node (lf 55528357437477) (lf 1144050657881211000) (lf 55528357437477) (lf 55528357437477)) (node (lf 869299194305118384) (lf 9298122889031309770816) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274597) (lf 120958090969136) (lf 7047274597) (lf 7047274597)) (lf 3178785))) (node (node (node (lf 1155211) (lf 3219847) (lf 1155211) (lf 1155211)) (node (lf 1062952877965025444) (lf 8855193845887406506012) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14698602707) (lf 8707745985290935238668) (lf 14698602707) (lf 14698602707)) (node (lf 140203907735783) (lf 130857722298476) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822230220957885309060) (lf 1144021518340046878) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564857) (lf 9150422816960100646942) (lf 1564857) (lf 1564857)) (node (lf 139103053766869) (lf 122055723565076) (lf 139103053766869) (lf 139103053766869)) (lf 7852433461)) (node (node (lf 846763051944411276) (lf 1116998270033264704) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 139101174472891) (lf 7084387488397454164012) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 127554355527716) (lf 1876069) (lf 1876069)) (lf 8523849841)) (node (node (lf 125905424130181) (lf 7084261376612771282968) (lf 125905424130181) (lf 125905424130181)) (node (lf 116561454579844) (lf 9298276011418640646208) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584161833) (lf 108864268189756) (lf 7584161833) (lf 7584161833)) (lf 3309873)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 15503515783) (lf 9371720692151699734552) (lf 15503515783) (lf 15503515783)) (node (lf 860241) (lf 9150666050922397696102) (lf 860241) (lf 860241)) (node (lf 7449960547) (lf 127556503011396) (lf 7449960547) (lf 7449960547))) (node (node (lf 7600842271574514024582) (lf 1080971123154092056) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 35737416622125) (lf 8264979100320919928860) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098995421161226388) (lf 84671925010446) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 62129856913457)) (node (node (lf 101165338640532) (lf 1008900883859898412) (lf 101165338640532) (lf 101165338640532)) (node (lf 16711622837) (lf 7084387486198430908456) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862875) (lf 103364428267546) (lf 140202833862875) (lf 140202833862875)) (lf 8523849851)) (node (node (lf 855771350710796430) (lf 1026943873429831776) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9298023808193998979228) (lf 9150666019036560490540) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134706081079461) (lf 120959433146436) (lf 134706081079461) (lf 134706081079461)) (lf 14167666968140198969408))) (node (node (node (lf 565253) (lf 3162463) (lf 565253) (lf 565253)) (node (lf 128105521225897) (lf 9371810764144247308312) (lf 128105521225897) (lf 128105521225897)) (node (lf 6376005711) (lf 84671790792716) (lf 6376005711) (lf 6376005711)) (node (lf 13429788193594314407980) (lf 122059079008326) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10403111059) (lf 954848892238331932) (lf 10403111059) (lf 10403111059)) (node (lf 12953460911) (lf 8855446047466539712540) (lf 12953460911) (lf 12953460911)) (node (lf 6376104027) (lf 8191048004439824875540) (lf 6376104027) (lf 6376104027)) (lf 132507192074417)) (node (node (lf 1946378261) (lf 878307492533633076) (lf 1946378261) (lf 1946378261)) (node (lf 137451571470490) (lf 9150593959243499175976) (lf 137451571470490) (lf 137451571470490)) (node (lf 9371954918370892693662) (lf 129752707727386) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 8389501021)) (node (node (lf 1297089471254331416) (lf 1080990367493259366) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 17114325179) (lf 8265006138411358617658) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777095) (lf 129757942218856) (lf 131407277777095) (lf 131407277777095)) (lf 3260687))) (node (node (node (lf 1543626759) (lf 3309935) (lf 1543626759) (lf 1543626759)) (node (lf 59927477723149) (lf 7084261378811794538524) (lf 59927477723149) (lf 59927477723149)) (node (lf 14966972559) (lf 96766418878476) (lf 14966972559) (lf 14966972559)) (node (lf 1135037413930598572) (lf 127557308317776) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117108525670547) (lf 878304192522305566) (lf 117108525670547) (lf 117108525670547)) (node (lf 11363716799950966136852) (lf 6862945487022662680606) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 53332555817045) (lf 8560136008302017871892) (lf 53332555817045) (lf 53332555817045)) (lf 2056403)) (node (node (lf 51131384569877) (lf 1116999922454822970) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221912093) (lf 9372062974519473537064) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101313244) (lf 8191147092427720228900) (lf 15101313244) (lf 15101313244)) (lf 1139544861982818492)) (node (node (lf 88255274414894044227608610) (lf 6198808653873847435288) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115490054320) (lf 9150593972437638709312) (lf 106115490054320) (lf 106115490054320)) (node (lf 62129454243881) (lf 130853695766576) (lf 62129454243881) (lf 62129454243881)) (lf 3195173))) (node (node (node (lf 1206980094170578948) (lf 3539327) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 61026184060943) (lf 6862963500321660567580) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 8560181039900245147660) (lf 1744981) (lf 1744981)) (node (lf 140203773485287) (lf 8781713149551467921500) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5838725143) (lf 864783496760524840) (lf 5838725143) (lf 5838725143)) (node (lf 1564823) (lf 6641602578033813061672) (lf 1564823) (lf 1564823)) (node (lf 123709890928797) (lf 8560280123490093989908) (lf 123709890928797) (lf 123709890928797)) (lf 16712114357)) (node (node (lf 990895282651824268) (lf 1144019867797536832) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 139100906021037) (lf 8265006130714777223212) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930162274341) (lf 8707854084876131860516) (lf 59930162274341) (lf 59930162274341)) (lf 8523817057)) (node (node (lf 8412526040113757855906) (lf 8264898033328603856920) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6912925767) (lf 9371954912317672259668) (lf 6912925767) (lf 6912925767)) (node (lf 128108608659625) (lf 122058407919676) (lf 128108608659625) (lf 128108608659625)) (lf 3473717))))) (node (node (node (node (node (lf 155655) (lf 3506487) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 6420241640352802766872) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 8855473106447699329120) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132506789388457) (lf 8560280145480326545468) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11611119757) (lf 878296495538143256) (lf 11611119757) (lf 11611119757)) (node (lf 105015240155279) (lf 6862972507520915324956) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308434414017740820) (lf 122055186694156) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 9372026984762366017742)) (node (node (lf 10671546515) (lf 1080971124227833896) (lf 10671546515) (lf 10671546515)) (node (lf 3825639465) (lf 8855211866882985787432) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232520860) (lf 90170288537626) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 16443547829)) (node (node (lf 6375596059) (lf 1035944475614822484) (lf 6375596059) (lf 6375596059)) (node (lf 106115557073053) (lf 8412670155297269645356) (lf 106115557073053) (lf 106115557073053)) (node (lf 128108474425509) (lf 1441840) (lf 128108474425509) (lf 128108474425509)) (lf 8389599345))) (node (node (node (lf 1204363) (lf 3342673) (lf 1204363) (lf 1204363)) (node (lf 57727649128485) (lf 9371729699350954491928) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175328519692063621130) (lf 9372081032898448162936) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16040943843) (lf 8707854102468317904964) (lf 16040943843) (lf 16040943843))) (node (node (lf 11812323468) (lf 1144021517937393688) (lf 11812323468) (lf 11812323468)) (node (lf 62125695672361) (lf 7822284264148849655836) (lf 62125695672361) (lf 62125695672361)) (node (lf 1540278906820018198) (lf 108861181181966) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 62129722695729)) (node (node (lf 85232590831888008332066826) (lf 1135001673426501676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622825) (lf 8855301938875533361192) (lf 16711622825) (lf 16711622825)) (node (lf 123710025097375) (lf 8707745992987516633114) (lf 123710025097375) (lf 123710025097375)) (lf 16980599003)) (node (node (lf 2080612377) (lf 1117015865977405536) (lf 2080612377) (lf 2080612377)) (node (lf 4228341791) (lf 9372080991117006307372) (lf 4228341791) (lf 4228341791)) (node (lf 8707908163813707907236) (lf 129755660517446) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227913))) (node (node (node (lf 4630814725) (lf 3391845) (lf 4630814725) (lf 4630814725)) (node (lf 1044936280432255140) (lf 9298167903037351002136) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7449862223) (lf 8560027917512914272268) (lf 7449862223) (lf 7449862223)) (node (lf 132507057873069) (lf 8560280150977884684358) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46731190542357) (lf 1026927927893983260) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607917) (lf 8855464061865049227292) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967087323) (lf 108861583835156) (lf 14967087323) (lf 14967087323)) (lf 132506789224625)) (node (node (lf 33537051025429) (lf 1080971125033140276) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222026781) (lf 9150611973642008690728) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338141) (lf 96768029491236) (lf 6510338141) (lf 6510338141)) (lf 139105067180253)) (node (node (lf 11208532131) (lf 1135039056821846128) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 9150593969139103825978) (lf 1581121) (lf 1581121)) (node (lf 1071984270166999206) (lf 8707746005082144538672) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3227925))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13355901063) (lf 13355901063)) (node (lf 130304812916909) (lf 6420223628153316507676) (lf 130304812916909) (lf 130304812916909)) (node (lf 16174948559) (lf 8117414146134136815628) (lf 16174948559) (lf 16174948559)) (node (lf 69826438291503) (lf 129757136912476) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136348821) (lf 1008913529518686238) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915996881045) (lf 7895981169550786134046) (lf 103915996881045) (lf 103915996881045)) (node (lf 12839366271999406669852) (lf 108861583835156) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8121131109)) (node (node (lf 103914386186381) (lf 963875882702389312) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570745373) (lf 8855220876281263800364) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504023779) (lf 107763145932836) (lf 15504023779) (lf 15504023779)) (lf 140204578824383)) (node (node (lf 125905424130211) (lf 7822122132363240767512) (lf 125905424130211) (lf 125905424130211)) (node (lf 1728707) (lf 9298185939426093072448) (lf 1728707) (lf 1728707)) (node (lf 7584161893) (lf 8560289146082511536176) (lf 7584161893) (lf 7584161893)) (lf 3424553)))) (node (node (node (node (lf 548883) (lf 3309885) (lf 548883) (lf 548883)) (node (lf 11342766243) (lf 7822194189957278826520) (lf 11342766243) (lf 11342766243)) (node (lf 7047012421) (lf 9298276029010826690656) (lf 7047012421) (lf 7047012421)) (node (lf 9150666052579048063144) (lf 8117459212916736180292) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9961593097067773902854) (lf 878304192119652376) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 855780697969049742) (lf 6862999529118679597084) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 134705007206597) (lf 8191345237617185357836) (lf 134705007206597) (lf 134705007206597)) (lf 9372026984762097385646)) (node (node (lf 14429642887) (lf 1144021519011135528) (lf 14429642887) (lf 14429642887)) (node (lf 8120705081) (lf 6862972514117985091624) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701911) (lf 107762474844186) (lf 69825498701911) (lf 69825498701911)) (lf 136905641238713)) (node (node (lf 52228882915343) (lf 1144030866671910996) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905971869) (lf 8855446056262632734764) (lf 139100905971869) (lf 139100905971869)) (node (lf 134706081112293) (lf 107764756545596) (lf 134706081112293) (lf 134706081112293)) (lf 8389533761))) (node (node (node (lf 1597587) (lf 3408215) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582308) (lf 9150395792063801491480) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1695883) (lf 6936642381429482881036) (lf 1695883) (lf 1695883)) (node (lf 68727060930667) (lf 8707908145663846449220) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13960085644) (lf 878297595318222876) (lf 13960085644) (lf 13960085644)) (node (lf 11216124826914795126824) (lf 8855301932278463594524) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 122609976533143) (lf 127552879132686) (lf 122609976533143) (lf 122609976533143)) (lf 7584161841)) (node (node (lf 120409073901723) (lf 954870335063883822) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414197357364871227) (lf 8265096200508301541416) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 140202699612319) (lf 8707755000186771390490) (lf 140202699612319) (lf 140202699612319)) (lf 17114816699)) (node (node (lf 6509813785) (lf 1144037459983581280) (lf 6509813785) (lf 6509813785)) (node (lf 8523341855) (lf 8264979113515059462196) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 130855843250256) (lf 1892455) (lf 1892455)) (lf 3244301))) (node (node (node (lf 11074183301) (lf 3539303) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 9150666008041444212760) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966989007) (lf 107761535320076) (lf 14966989007) (lf 14966989007)) (node (lf 139104396091621) (lf 8707863110767084290118) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 83418980732527781374738436) (lf 1116978478823964700) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174686377) (lf 9150620974244193681436) (lf 16174686377) (lf 16174686377)) (node (lf 14967070931) (lf 7231916391796985692180) (lf 14967070931) (lf 14967070931)) (lf 1085497268139327664)) (node (node (lf 4093878293) (lf 864793392365174842) (lf 4093878293) (lf 4093878293)) (node (lf 68723570860085) (lf 9150620980841263448104) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321745) (lf 1343524) (lf 6510321745) (lf 6510321745)) (lf 139104664527037)) (node (node (lf 1351717) (lf 1135043454868357240) (lf 1351717) (lf 1351717)) (node (lf 532541) (lf 9298113881832055013440) (lf 532541) (lf 532541)) (node (lf 1908841) (lf 8117504237917893689392) (lf 1908841) (lf 1908841)) (lf 3195163))) (node (node (node (lf 106507) (lf 3473785) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 8264898035527627112476) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 8117450174931155845132) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090855) (lf 130856782774366) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7822230220957885309074) (lf 1116999920575774750) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098979476296204436) (lf 6862999530218191224862) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709890978005) (lf 114359142055956) (lf 123709890978005) (lf 123709890978005)) (lf 8389566517)) (node (node (lf 121506572181645) (lf 1035935129564659776) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187765) (lf 9150395803058917769260) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504007331) (lf 8781541981979301953572) (lf 15504007331) (lf 15504007331)) (lf 140204511576254)) (node (node (lf 125905692598437) (lf 9297861658262689251352) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940565910645915652) (lf 9150666030031676768320) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258153) (lf 107764756545596) (lf 7047258153) (lf 7047258153)) (lf 3178801)))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 8855211858086892765208) (lf 15503515811) (lf 15503515811)) (node (lf 7047094341) (lf 9150621013826612281444) (lf 7047094341) (lf 7047094341)) (node (lf 1117024664621449384) (lf 8560226106682844512324) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 11745222791) (lf 954870333587488792) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664227982) (lf 9297969746852769595420) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269653364932) (lf 8707908114877520871436) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 7584211053)) (node (node (lf 466969) (lf 864785695783780396) (lf 466969) (lf 466969)) (node (lf 12953526453) (lf 7084360464600666636328) (lf 12953526453) (lf 12953526453)) (node (lf 105784551419033653416149022) (lf 96767358402586) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 136905574121656)) (node (node (lf 122608365592731) (lf 1117010368419266646) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808194401697948) (lf 9298185928430976794668) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134705812644005) (lf 130854501072956) (lf 134705812644005) (lf 134705812644005)) (lf 8120967233))) (node (node (node (lf 106501) (lf 3195229) (lf 106501) (lf 106501)) (node (lf 101716705222821) (lf 8265006119719660945432) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794187) (lf 8559955859918876213260) (lf 1794187) (lf 1794187)) (node (lf 68726792429613) (lf 8117504250012521594950) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10134659219) (lf 878304192388087836) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 8265105201110486532124) (lf 11879702701) (lf 11879702701)) (node (lf 122060220711062) (lf 7674539170375017906196) (lf 122060220711062) (lf 122060220711062)) (lf 132507192107217)) (node (node (lf 8043618171440365453450) (lf 1116999921649516590) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 104466222637210) (lf 8412724196293774934056) (lf 104466222637210) (lf 104466222637210)) (node (lf 8265145767599913156766) (lf 120956614574106) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 2072701)) (node (node (lf 6510092317) (lf 1117018065000661092) (lf 6510092317) (lf 6510092317)) (node (lf 17114341567) (lf 9298023803242437673012) (lf 17114341567) (lf 17114341567)) (node (lf 13208337187768711561254) (lf 1933420) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3162383))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 9372062965723380514840) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040714439) (lf 122055186694156) (lf 16040714439) (lf 16040714439)) (node (lf 1135039063399416036) (lf 8781713137456840015942) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 86321931657363) (lf 1144000076588236828) (lf 86321931657363) (lf 86321931657363)) (node (lf 33538661720085) (lf 9298275991627431346204) (lf 33538661720085) (lf 33538661720085)) (node (lf 16846119067) (lf 8781442893991406600212) (lf 16846119067) (lf 16846119067)) (lf 2007267)) (node (node (lf 6241624093) (lf 1026927929907249210) (lf 6241624093) (lf 6241624093)) (node (lf 35738221977645) (lf 9298239969427482083368) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025212113) (lf 7674638258362913259556) (lf 123710025212113) (lf 123710025212113)) (lf 1139548161054703804)) (node (node (lf 55528894308389) (lf 1144052853146370172) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115624304824) (lf 8412724209487914467392) (lf 106115624304824) (lf 106115624304824)) (node (lf 57731273498665) (lf 122057602613296) (lf 57731273498665) (lf 57731273498665)) (lf 3211553))) (node (node (node (lf 1171595) (lf 3375485) (lf 1171595) (lf 1171595)) (node (lf 1062946280693858444) (lf 9150341751067296202780) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134419) (lf 8781532961585907662860) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 8560289170271767347292) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 878296496611885096) (lf 1237015) (lf 1237015)) (node (lf 1515687) (lf 8265006123018195828766) (lf 1515687) (lf 1515687)) (node (lf 121510733455517) (lf 127553281785876) (lf 121510733455517) (lf 121510733455517)) (lf 16980582645)) (node (node (lf 990878240020267148) (lf 1116999922857476160) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 103916399665325) (lf 7822257251347178405932) (lf 103916399665325) (lf 103916399665325)) (node (lf 59930430971973) (lf 129753378816036) (lf 59930430971973) (lf 59930430971973)) (lf 8523849825)) (node (node (lf 125906229502117) (lf 8264852997332330070040) (lf 125906229502117) (lf 125906229502117)) (node (lf 125357547602052) (lf 9372062987713613070400) (lf 125357547602052) (lf 125357547602052)) (node (lf 8121032745) (lf 8560181066288524214332) (lf 8121032745) (lf 8121032745)) (lf 3326257)))) (node (node (node (node (lf 1138823) (lf 3342667) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 7822203197156533583896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 745551) (lf 9298240003512342544486) (lf 745551) (lf 745551)) (node (lf 8255299691) (lf 129755526299716) (lf 8255299691) (lf 8255299691))) (node (node (lf 11879440525) (lf 1116976279800709144) (lf 11879440525) (lf 11879440525)) (node (lf 35737416622121) (lf 8412553052910864777244) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002017000365523092) (lf 90169483231246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7584211025)) (node (node (lf 12349284502) (lf 1008913530458210348) (lf 12349284502) (lf 12349284502)) (node (lf 12953526441) (lf 8264979106917989695528) (lf 12953526441) (lf 12953526441)) (node (lf 123710025195679) (lf 8117414153830718210074) (lf 123710025195679) (lf 123710025195679)) (lf 8389615675)) (node (node (lf 999886538786652302) (lf 1035951072684589152) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592315) (lf 9298239971626505338924) (lf 4362592315) (lf 4362592315)) (node (lf 130307497435301) (lf 127556503011396) (lf 130307497435301) (lf 130307497435301)) (lf 3162371))) (node (node (node (lf 1409392645) (lf 3211615) (lf 1409392645) (lf 1409392645)) (node (lf 828759099802173604) (lf 8855392002071987912728) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7449747535) (lf 8117261023746805940236) (lf 7449747535) (lf 7449747535)) (node (lf 13429788191944845590572) (lf 127556637229126) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14161240211) (lf 954870333855924252) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607919) (lf 9150593952646429409308) (lf 132504104607919) (lf 132504104607919)) (node (lf 6241869907) (lf 90169885884436) (lf 6241869907) (lf 6241869907)) (lf 132507191877809)) (node (node (lf 1946378253) (lf 954862086377865268) (lf 1946378253) (lf 1946378253)) (node (lf 137451705688218) (lf 9298167911833444024360) (lf 137451705688218) (lf 137451705688218)) (node (lf 9371950412022486253726) (lf 130852219371546) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 8389500989)) (node (node (lf 1297089473536049180) (lf 1117019164512288870) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12819226783) (lf 8855301948771138011194) (lf 12819226783) (lf 12819226783)) (node (lf 128108608413863) (lf 7231970450385677025328) (lf 128108608413863) (lf 128108608413863)) (lf 3293455))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (node (lf 103915728511141) (lf 7895918118056491204636) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714383) (lf 8117360102938608271372) (lf 16040714383) (lf 16040714383)) (node (lf 1135039063399366828) (lf 129756331606096) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 117110136283283) (lf 864777999202385950) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363716797751741415444) (lf 6420241643651337650206) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 68725987057749) (lf 107762072190996) (lf 68725987057749) (lf 68725987057749)) (lf 1859795)) (node (node (lf 51131384569869) (lf 1135009370007896122) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311917) (lf 9372080988917983051816) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709958095056) (lf 8781442902787499622436) (lf 123709958095056) (lf 123709958095056)) (lf 2089087)) (node (node (lf 88255274378863047984037892) (lf 6346382606463792283672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 9298167925027583557696) (lf 565315) (lf 565315)) (node (lf 8121032807) (lf 8191345257408394657840) (lf 8121032807) (lf 8121032807)) (lf 3227941))) (node (node (node (lf 1206988890263601156) (lf 3309953) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 61026049777679) (lf 7084324429206577840156) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132995624981) (lf 8707754992490189996044) (lf 51132995624981) (lf 51132995624981)) (node (lf 131407411994799) (lf 8707908159957497610334) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10268893331) (lf 878307491728326696) (lf 10268893331) (lf 10268893331)) (node (lf 1368215) (lf 6862963506918730334248) (lf 1368215) (lf 1368215)) (node (lf 139103322218653) (lf 8707908119275567382548) (lf 139103322218653) (lf 139103322218653)) (lf 16980549861)) (node (node (lf 1302559) (lf 1144021520621748288) (lf 1302559) (lf 1302559)) (node (lf 139100906021021) (lf 8855301941074556616748) (lf 139100906021021) (lf 139100906021021)) (node (lf 107598678076773038304280612) (lf 8781641061171104284708) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 8523817025)) (node (node (lf 8412490009117514285188) (lf 8412471985918548705304) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768159698950) (lf 9298239993616737894484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803303) (lf 127555966140476) (lf 136905372803303) (lf 136905372803303)) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p27198 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x208a3e2c8750f893e8e1f18fa30a053ea624784891f313e9e0808e8c9f4b1ec43ec81c29f47123c2448f9a9f431aec23548658a6a043425a47c790ca1f1a7cfc21105213e7608a842303761f363e688730fa91f6e40887da9f3710ec7ccc6290c4e1b827cbc3cb037d3e5608a80391f2702cc0664f91805e10ea7c7c7690a753e361dd8f8b8e520ce27c4c3e90dc13d6e2a284e890b70c7c1ea44238846107c7ad47b590221ed23ecc85b0fb13e1e43a88369f0b1c043ab4f8387c601342cc83f69f0301e405c875c9eff0a640574f7d8172134c0994f7b806e01fa7bcc0ed070603c27bbc13f1e6e02cc7ab47d190b61f427bac07f1ee73a6c31e4f718aa2398a765c037045a3b2a7b7c5bd080d1fd642087f4885f009c00c808888130f947498301080e1024107842f08aa00cc23b84b29ec3014424883f49e6f01bc01f814d00f93bfe1058e829df33a6c31d4855908221524e1c05307f114f6192811e8a7314f4215853892fb10b421a853692f319e4338843a8fff04242594377877a1ffa0f4c37705da0bac19b804f03d202e401948f186360bb2476ceff11da25e43b9897c91db1dfc3c589d68f6f3cdc4ba89cf0f1e270a3d1c7b710e61e8a0d1cf6103463be44d248df91be23c43c588ec903f207c21349138f6a2044413490b87760cda45ac31d0e291e9e43287a686cf242c467435586aa22d41a988ac86ab0d541b389129edb21d44294f3b80ea01dc79d4f6b86523ad27b4c60b1dad272e3b987871395274e4e9877513853d9e0e98d469ecb01e403b82f905ea06727b1c07500ee02aa7b0c1a312e93d7e262818f024d3d7617e83da9eb702cc0934f59902a01fa7abc1271d3e1eaa7aac46f096920563da8811102921ee06482dc901721ec4054f53877e0a3a7a8c6011e993d3e03c83791de9091e3008675048d3d3610985c89e97233c3bd88d69e93160c3704f4793520b727a2c9c313a61e044d24f398dfe193c3aa4f2b876a0f6a781c30b1e053c1e19386f70c161c4a4d0c60b1e2525c61e0868a9187230c4d089c30f2e25c2461cf0711861e4c4b448c38f2a1e5c4d0486d918622e43cb88ce894321b42504f299e561e4c3be89ca905b1ba474a870d1e7220b2754c2f31d521f8a436cf2910d9242e461878911a523f6485878b11f93cc61de8f309e871c8c3b54f4180ee01d416880a6905721e44154f3f91721e544654f3d91a61e2c45c4f3b88d202aa49fc4ff127d3c3609e8151187d30a638182ec927f01e403a8f0c916324fc61488b09e7321ec4334f379e6e1e2c3c389709e6f271c3ca89789e6b06b479988f08fd3217c3f44c29818e30a2799c07900ee14a40cf4f3180f21cbc19f4c3998aa050c61c4f2f91a61e1c46548e381f603e447149af8ca61d6a436c97d0f2e26ba435c86d10d53cb637f87589e5726843bd89ae9e531df43bf896890df1c343f4885f10dd3c9e18b82ec9e4b0c4c37581d31e071c3416d89a98ff621a20d1c1a313521e2c4b441a38f121e5c4bc419f833e0bf40d14c2980f201d46148f029e4706f4790c7ad1e3f21d43eb4f1d8db61d5278dc7030eb13c0e03c80751e3530a67818c289e373c0c65d4f19876e0f6a78bcd41027e324278ac6f91e220bdc3894f138dfa0c743894f118ace17223fdc8790ff51ffe397876e8f431e843ff82f28fcf21b43f3484b90f6212a756cead1d293c3e37b87129e1b0e2c0bd4f0b8e461b82784c70705dd3c1e4ba879913493c160fd85aa985305546144f03827e050c61a4f018e5e1b826c6cd471b1a096c6264eff939e274c3bc89749dfb0e9477dc71f065d3a463978e909df31e444e74ef790f620b214ac7230ed90a4e14982fb0529087e0e3821e8f93216c3e44b1d88de12723aec4cd02651d6e3ae86d50eb52c5e5368b17069a2c7277ac72906793bce0828ef188de12ca777c6f91dad16b636d85a48b4f085c2b785c687bb1b5436e849a8243169c36b85ac8237048417c811a87b30f7417a83d89ddb2cb4591877d16513bae37d87169dd32f84606879518213b9e17a82fb04853b965f78c210ef2308a771c7050b453b861db876e9dbf0c94122480386461c623f6c04d07ed0a0e14182f30fda21b4401440787ca101a5e1c3270e3112864e989a50f0a25d21d6c3a1074a0eb45e1449989321b642504edd8daa1b7424b4edb864a3b66082811e848f084c2e5424184820bdc1234ed7864e1c5a76ac3290e313b4e10d8ed18ace171a767c6f90e213b3625986dd0edd3b2e03f82af1d931eb443a87f09d8f1ec441cc85b10713b1637f86e09d87188421d47e190821f82760c4cf0dc13afe35b86210cb13af613e80909d77134c21d4e9980823a6403f4eb98e8618fa03fc06f00fd3ade36086589d6b1bdc38a409180e20242759c56f042e0732758c327047d3abe19083da9d5b1b4c417886190f2218240bc873102d3aae34d863a9d5321ec3ff4ea780be0242752c3c30e460382751c7ab1d4321cc3db4e9f90e61f3274ec7cf10ea1ee274dc85510821eca74cc1df0fbf1ebc43287de9d2f0e7c1a2832e9d2b11b425240e18a521dba06bc0d701c200ca749c21306013a461de833e86770ef4397833a9d1f117c04e4e8d8642047a745c6831d13086c2e645d18ba230742f48b4e8ba317442eb8b549d0f084c2e34e85820a12ca11ac23d046a0c02741c5650b69) (q (ReplayFast.packedGroup 6 0x1fbe75087eea1d711240c68092a1af0f9486b50e988aa101a873c4d303494396310868c9efb06547be50e38856026c7fb41f78e0e07da870c0b70601424613d9090a1bf0ce4398843aa1bb134426790baa1b720244384047808e15f41f741f783ee0baa86cc5170946101286bc4571f35435613e8092a1a704dc7c681329d7b112c75e50d18e7a154c27650cf85fe0a42866c5070a0a1c0439286e0a19702cc84450c98e5e0ef61de876ca18f0694862c3bb026d430e237849aa1830f7431550bf831a151c83f50bd89ae135485dc5890b361b8285cc7b91eda3aaa85bd02720e61f0441d50b58cd642ce42e87bea163016483b50af83063e72856c57d1d5542ae08684b69d57186c75550a98dfe1692853c44710091f2e3e5883aa14b0fb44b650a389164152850c09d213f06640cd8300a13b11dc25a50278a8e409a84dc29f160542660b29097817204da84ac43b026e1cc419c5093898e140a848c17f0139423e05d84ab08f507ae0f58032a11b1fe416d508b85ea0682844c187098a049a0e8c3c705a5004e0e880129fcf01840318300905f064c7f3482ba0aa10ea242c46d094a1214415882ea10f3c0c29f47cd8f9a06f23e8c4c303061f44093508580460802841c68d0bf21a42840c809106541761f2905ca0ff41cc83ec1bd20f71f643de507980d20c02839c44920e541de0c184238846023a83ac0b3019d41ce0c6808ea0e30eec19c506f80be11140c1813f20db023c751807ca0d71d342498508a0d3188475dc0791d75419e2cf902aa0cb040418d811ea0c716443f650618b7a184282fc26f0096022282ec6211fdd3fee40a8ffaa0b701f43e4c7c90f614166126807e916b1bf445a505781d61c2407650558c4a414e31186e0a0a303ac076870905d5413e7f286e10c4a10ea821c07708be1ad43108593208541362f58a76907f201c41f504b87c610ea824c6df09653fc631084570d6a3fc23d1d00b0f4601b2823c0bb08f5411601681fe9fd7167c7ec40f59fd60bb2077c0f5003203ba821cf6f20754106324843aa07f1354370503d909a20f42bf503b8cae3f6e3a687471fca3f6c370503987723e2a81bc7a500f940ae3108263205540d624080cea06711d429584b2a063014c2cf83f89e93163c7a4502f885a1962816c62120571ae432c500b8896402a814c6210d6a1962813c4bd09cd40963da807ca0471eac03e50218b36197438083f8a03f1c043ac501d8d86164432c501b88e6030280ccea1011d1f463e887bd011d405e39e86a90c81405636f85aaa02716f42014ebb88b63aea808c62f0569403e38285a4a01b1cf4354863c906b20d4273500b80b23af27b7c1c91edd402622c806504f60272803c1c70065401624686e0a007056c01f8082a00301441fc4fff884a13a27fec58d0b421b827fdc48107dd3fe674f84c3024e003c4024ff7817204ca7fac03700f93fce028849107f13fc62de868a90b3131442c4f9d80b2023a7c7c2551ef53dde22b84049edf161c2dc85729ebf01640484f5788b2019404e4f038e5e0ef419c49d384fa3a9a4e5c18f102621fe003808e90f30194408487580b21eac750809090e7040408f486380e63dda42fc13d1f39216601f8f5690931bac781484788b63e3a422c9cb13a5204e0398f5e87df0f7c1f743ff87c20ffa092c0730249049e0398126812701c4049408d80e20232047c071011d01f6037807c810301bc040408380de020a408c4571edd1fae40987ea8fa720443e947cb90221f2a3e0c8110f81201e43a88068fbb21d43ee4831908a20c2420c85f109120f643c8846903b210443f480f9082203a402c8731009004e4398012903721cc42c481990e620f2369c8630da5109e40e8426900f206c21348059032109a179c80705e51e7e40282f280271e7c0094ea7888a01c475347ff88ee1ffa4e1c3e313853c562fd8f148ebb01e43ae413580f204d2098c079026104de03c8136827301e409c440b87ca102a201c3e508053a3e03b8e8e813b01dc04e413380f204ca23dc3e708f5022603a8088880b0f94202457387d215ca1f9c3e307e50fe61f183f887f70f8c1fd4f6187c63d82777c6091ddd1fb61f187ec9eaf01bc0a280b31eae020a1fdc053091e16841fd4fef88ae10ea7f2c4cb1fc90a16142821e90bb210442e4fed8b0a165437043f787c60fda0e8c1d101993fae02781fe8cdb186c3364fe98dfe1d5a430c74309d1200617986d310c22002102c23b060107f6102801b03f93f9e0c883009fcb13243704fe39f321a1a404c2f3102620223e7c8750f9d3f8601680f09e3f13a40e188379e3e20da7efc6170c2a159c2e643f587c60fd261dcd1f1876050c6334d1f827e055468f47a58f4a1eb643a87ac9fbb07bc1204fdb87ce10ea6cac2551b293f661f1805307ed3df603c8f7c9faf25ac4bf877d12ed3f5626385049fa71cb43b74fd18e8618f27e7c037045a01fc76482b49f9b2d6c59f877d16bd3f2e3ad8279173d3f267c58506987f054c0a08157187d3f1e24986e11f320fa421d4fc586461c5a7e1c2d501e13f063ec81ba9f7f0bdc1484fbd87960ac23fbc8110fed3ec600a8fb09f7711bc3704fb9809205847dbc0b901e534ce0a081571a653ed62a984e89f67008c0ff4fb1804607ea65bc141029e32da7d7c02508753eb62738fab9f0e208a429c85310ea) (ReplayFast.packedGroup 6 0xe3c90440e381c6481c1b388b5108a068c25087031e9e1c8c436838f0eae228c44889a50372227a451c91712d2480c36285551b5122463cb891d12aa0d146c9484581c6481c1b388b500f211a42b1884509fe233c45c877f11ae344c79988a8908b11a42b188ed1e66237c42284fd112225d40d6889e912311a42b085211e663cc42868f3b05820b3c47e88910f163cd44514891a40222444a7892b12ce258c47183a70412420474a48459e7a233a1b3c8b5002e01dc18b884507060e14467836716da3cba422c3d907ae0b441db88451e523d1449f89cf138e1dec4eb4f459e96232a794cf291e89481e903838122f1481e90582c9240d482e45a807900ea47fc3db838d1e7e482627f817aa40f01d403b80a6a40b1c2458e4b638d722d8a901cd8704a2364a900c311061a22428ffc8b5118547f620d8dd8a3f71aec6da42ed863a0bb279fcf3f119d47e638480e71e4d47de09f81551a6d419609f814d197105160a28d12a0b704fc62940e3a0ca01d462991ed20b6038c45451f58f4e01b2454c077194604fc0c188a8a3e7060c0c38caca3e309546db505b80ea314c03c905b1a2547be3a9865aa3db01e4689505b85aa0444665803f0166051482d80cca2ff0f941f3917ea3d70ad476480808f831f0428b51e9870e0f628f3c155010147960b991cca3c705a40445059808241628f0c7510dc14766263844f23b1477e112824d05694776283850508761d443a5848b1f11476e170823b03f547662ab853aa3af402c13e91d490bf051c0c183cb022a217a8b8c44922e147563f782aea39b012c8e6485f90be06ec83d8f9ca3a7154423151d188661a428e7c193017242528e6c26b011147161e691c4a3970c9411f51c985fe08fa8e3c1cd00653eae7d584e880bb01740c4808e9f6700547d950378046169c2034843a06e01b23e0c8430f82023a141c3a1050547163a0836a811b060c0df87d70faa1f3c7508093011a107c0038126a3870b9c0fd51c182c63df28dfc59d0b161b828dec543237710f423151b986160b7a8dbc3a7101146d62b285b6a3670e243ad51b188be01942e08406a35f10fc34c84629f2301e426b83351f2146b62358521202546ae310911d1fa610ea8d4c4c30286049a430c1570a8e12f443051a782a6020a8d2c8530c75436625e88191d42151c839818d00ae43628d1c7370c71468612a807e8843108412d863aa33f1cac892519d88de466e08684b2a333164c32f519782aa409627490251075465626984ab017e11ea8c9c7010935452e8a580809d2b03f474a507980ce41e28c8c32502312f964e587aa979b2f341f68be4a31f11ac226916690b70b2c42d4a93953a2aa41a18a92a31b01341fc4fe1809e3f84101518b90de08ba8c4c08704f145ce2f5870c97670b441ec4a2ba2e628ac06380c5176528ae51589e49fdf0f947f74a3585ae2782515ca2b019628d28c3c13f2281461603284590809404e22b9012a3070b7c3fd886922512a9e55383ed1555460619083d6a2ff041425a517d85fa0bd408f517b880a119422a85609f233e4409b5085802a42128bcc2c507b145de02780f122eb00b4100517393ca2a440648aa6a2e3063c7ce516f84ae020a8b6c17101dd43a627d8b7b8e021d525bac52907861dc25b6c2d108d202ac1ec856314fb05cc04440e5896a43a425940d981ca036401943639ffa270a1aec35d06c60d445d64a7b94fa0d1c53d834314fd0d1e53e8347069a2db25b1c263224529f653e8b6b06b22dd256fcadf16c614445b24b71a2da2e0c5b8834316f545b68b68b75069e2db28b6c34906b62daa8b4d1691c6a45ae20c8e0ca2d310442098e12a2cf387c8b2c4111c81458e07e882c82070ff471f40ff820603fc0195161808601fa705c41d1c15272e74f8ea10892272a8afc5831fc945760848032a2b717042054c47988e15f464b515980b20232705c41b082a382a566c5e11599455e2ed85f10bea2d3a8aac067080d3a7602780ea90273a7440950e1809e43840765153a2a645542fa85e7168d45568a98b550bde30628a9c5f10bee17ac5a251519c3a453e2088e3ea033016480c87aa90ff21fc093514d82b6450c8a5cec709cd452602191029ee73dcc04151479226118a8a2c37901dd450e01f815b00f94506021807ca163045409e80b3019e1f0c7508e9f216144fe00a8021099a05a409b875d0112141c1dd837d1f1544f60fd81ff0c0a3c4a89dc7710ed60bd489cc6d50e2944de33b91358436171a899c5211dc144c62698134842b00cc10a8300a25f1c94393843aa25b00540118202a1e301042bc90f0a2571c8c3aa51298dd61c32390c7210661449e33a8770a24b25e43b651238c42196a890c7230edd447e360846a9eb712f47ad511d898e116c21d511b8082446612d807e84c30984044497d88f6414a242c42d12fa14d41e1876c8227044c24251178c42195a88ac7e90ff943168628ff6a227131c8795111886a1962887c4cd0a094436024816f0111442e24a9004a2031b0c02682690b224402884c4d3220f05847fb5105806e440e0aa807ca20302241fc85010cbd13962668136884f109c41c84e4a0a7197c32c872520a543fe2c89028a1fb1b7c31550fb8c4a188c24784890dc143e63e08826a1ef060c04750f5922601f2879c45d0a6d43c631d90ef9d3601fa876c4c3100d))) (q (q (ReplayFast.packedGroup 6 0x197c3a79052a5db10d428452eb8e8213b27eac5571fa925f6888897ca353060c8d452e986f203ca973c7530cb94b96361902ea46b1b0c91a52e3916a1c5437c8200a5c30edc34652df877606927fbc1631fed0cc64a78330a5bb0fa42b6843a9f1b3ad438a86fb0a110a167c090991f1a498a118c0650462170c14252db84be05ac822875ca5b33c8403e52d782d61d7296ac4d908754b4e2088e46a5a31cfc93f518b8626462a967c4111c794b362088e3aa5970fac8b4514f88363992877c41b229d190687786409d9b16f480991550d0e25c476652c9889220124e7c73d24fd214641c84ea884f273c213885107da4b02963c6dd0ea94b1612d8d4ea58741e4257840aa583186c34b8638a57f15f42bb8d74a57b00b400d80f2a5771a5c30d873f02b23dca93fc69724fd38e612f91ac881b103471c52b9881e38d2877c04321dd4ade30d86990c754ad681f8138a5674ac437f8616a563185c30a85670b55165e2cb85870dc14abe0328404a55b05547da5265827e061c9324fb58e7a3ed2955c4cd02d6141a92bc2e724ad498e0b29262a127155c84952a982aa3d6a953c24d04aa35da91ec4d324794a960b28f7c9f170ec41ba8f8aa547056c39e8f72a54320bc7ab529f87a2070a94ec3e9039200ca0e0c54d07a20702904c6a924114a6e2f68ac6a533133409c529785c20caa949c43f25254a5618b83009a8f096c6a3522f888e48ba949c61b0cd54a4617280eea51f21042bf4f938282045416b8f92a51b11bc74280eaa51704546775289876e1dc2943c5511ba94a16398833ca507170c2054ed98ffe03cc076831b1db14a060e485728f370f443b0879aa4ff186c31e509782de142281ec683081520fe0b090968b6b159481e85b48a2f01cc262883f0a2d433e17e90cea4fb15f46ac4d6382e6358a93dc2fb034149e60b18136a4ef0a9414e8b10a4eb04041804fbd84a63ef2939c1710a090ee61dc8290a4e30ac4804c17f201149be173916c9f2f05047cb526d833649ae1468f56a06b050c01e8115016640d27e8c2531fa1499e3ff8032a4bb130c93350178d520f4492e9016906f070c41b84eca4d31f84798c7a71e61499e0a184e6a4cb0f442a681be906b12f42a38151090220d2102c23304090d768e9835d1041498e2668508a4c3053c0e1525f883236a228bc187098a145a92ec2b51eda1fc2813c151204d496e3b08bf2a4b302e40b080eca4af02e40b18e9ca04f1204813525582d2133409a522f80e648ba90fc4d3243d494e866843a881b103471f4e398836104471c525182c22692927c3d1056946968d291ba90c3055c2a38861106e3e5a926c4191cb9206e40d8850a4971d447f2524982a606fa8e7c4cd239d42662669098a48f154c65dc3cf037d07e60a6813f02aa32ea0f5c1f903d5411600c9044a48b08dc17281fca48704dc05f9054a48305f490f817aa47f130c0a584e8a47b065491dce8f2473008409c4e05886a196a68fc13b02a6053468f8e051efa336a91bc46f092d48d63a9865ea467099c8f7523182aa409a917c4c51009397620d8e5ca45b15442a58dbaa45711740ca82b7013948a605c8163009e0b9c079503f89ae40fa8ddc54b2375489e21a865ca39f01dc7c08165239d489675a860ea28f451c03e5223803a00c40fd522185c207f290fc0b90271487682a865ca43710b432e52198daa1b6c2d45217867e0e4a90ac10d060104ae1ca812b073948062ba87370cbd46b617381fc9227244c8e94f9b88ba3e6a83bc44d23593fe609e90768fa3050c3e8435d80e63fe21a3c35d068d43c612d90f0913f3b3c44f51738dce45ca8d3c037234d42c601c90b0a37315c4900515b8dd646e2894c45722b51c86185912887530ea43904eff8bae3bfa909c45d03360f0404e51f9870647e247ec38511f9484602683f4a41f04147aa4f6f8c4e3dba07ac0f503f948362668feea41704040d2520987a20ac2903c75321954806398862a8ccb199428c497192e21a1a8ffc5670bfa3a1a8e1c04f23853fee0218ffb228547b62cc89c2a29b01340445119822a03327c0c1651f014366353863aa15b093c85650cb899a05ac28450a78a8e12f48a6508190761ed48a14fc98aae3f2283fc6d70df241d62e68610a0330ca438a486b90d62032803c45508753e86278843a9f3702e40ca84d30a7e04e404e83c10e5e1a0c3b64f8980b241ca7a7c43b1e970f9c7c44f4588a23e8279fc13d21953cf6137865c9e6b045409e90749e671bec3884f3180da00240ef4f2f87c612242778f9a9e5316647ec4efb8aea0fca74ac05107ed30fe2c883f69877112486c47c1831a11242a384bd0f81023e224808e96db012404449d788de12c24e7c4bd214d271e12680828d1f063483f46898d1e10b434449a5817204c24bac3e500d2401a342c6810d0a10ea4b4c6f305b9259e61f8c3a92c7076416d49558c7e3a6c040494f90161fe249fc3b9051d24ae104822e923b1bbc16e49178c162f0a47ec31711db1c0c17548e386463ad246fcf6510e5235e27f8562919f1bdc38848b987821dc2454c3b9067d228e1dc868c913f00a400b88b51786080240ad0191fe9038e03a8c5301c604fc8f640478086446440a80468fbf1f7c0f0489187824482436c80b1df521160c68d3886cf18d470040e380f201d445a920706ce038c8ff87b71e7e) (ReplayFast.packedGroup 6 0x19aa9bfc67b26fb0f043b6537b8dfe3c742d55379849a09546be42bb85763e7a9bbd3711dca4dd69b89374a6e74ddc772937126e54dde3bd87830eea2fd29bac78f184d4dc63ca877f26e14dce3bd877317e14dc63c58c24a6df1ddc5ee536d8ee61df45ef536b9b8637542408cd0a6d31dec3c18b8098930fb47124c47988e15dc2bd8c48a3ab475404850bf82a242fa9b3c4cd02ca14129b2c67f04364cfa9b1c7b522053e9e26b8fa69e4705347918f36a5d34ba4865536182d209a48a6535fa31a453432a8508a6bb42ec3f6535b88de10129acd24122614d5e2698079200f0f94803535584e229f29a9c2f7267d4d4687d904a939f479c74d89cea4e7155c939534f802a01a476883f69fa3186c34d8fd0a69b1a6c7de5333832a14ea7d4cfa926654ab612a91e70f661ec442a8839201a1094956534b9d36479a81ec52b20794d260b391cc9fff02043d987b110aa20e47ff863ea5d305c405c92e92131430e37d90c2a68f1814389534586461be438a42df8612032416f4a7b8c0a3b3a1a3ca7b068e4d14547834515214d161ab834b15354d0e9a1934517ba1e0c60853458f021e645fb53438f2a1e4c3bd8be0a037013c17382029ee315142a48e589cb73dc472d41298c4615ca083c1070252037480d53398e7a3dd2999c3e3223930de61b8c91029a33f261bc15102aa30da292c5250a3a10ea989c59f00a607fa95bc14b00f94abe2a9929ea52711dc08480c084c3012c130408f80b2023a93cc6fb0e29499e1db83b10e6949160328459080d049e3e781269f5f01dc22f8faf1d1d471e13182390b2607f28d1c6212239428624d918ca013164432b4ff58fde0ab2779c299015927964f281af034e2aa24f2ca3703562792403c7ef1f79078602281e08c5f11040c18f9d1d4220843dc8f8700b201c42a8814309861f448e984e9001e18bc4034e1d88c202a26d1c28b08be188435c868a9a932acc1a78a9a9a5709c40444d1f81661f4268dc0ed063603ca687d0530e9a197a684c06508b20f9403b92af080e1ffc2df91c693f3163c8274913827e34aa10ac2151b5227e49928c790d3210fc489916b1ec2368a10ac21518a5340e20e8c88991f0bdc17d83d6842b08546d489f9104a3d8434c843f122610747324827883a3892412c4191c3916be330805100ca11641f28077017240dc0194587827e40221aec06508b20f9403b92af206e499a10acda913f2161c7b08d03104e085403291a308b2101c2d78699087e186c8d7882510ba4a4c13d8f5702fe30f4642814306b9209e4fc8da90b0e340c7b08c8f00ca116420385af255e3d840288699235e209442e929304f63d5c086855b096612341fc8ed90bf217f409d8b3b00d6209a681cf611a0608542868699087e244c23188230f5a3fd488d813f1a3e42846844d0380ca116420385af255e3d840288699245a46bc41188250f5a21747fa9293027609ec76c8f57091a466a2c3c9f91b52161c20c8c6c8b0f343c34c843f1226106470c8d1b2382106423188230f5a3fd488d813f0b0e340a68dc4190d3210fc4898e19254a118c41187ad1fea054c09f8d1a88c710fc2314d0f8d32106492292b710461eb47fa911b027e35247798d0ea48b106434c92b710461eb47fa81531b1d42263d59148a0133a7c917800f21113e9e05c833524f138e60ab93128b0f05c402782391c72097c17392450b0e470c245802d0e9603ac1ce8fa7057a3d5a779d25724523bcc8c2421580ca116420385bb0b7e4abc25783e500ee014405c8195245600cc99181cd0b3208524fcd32513f236a463c933319cd244e489910485830b047ab49f9999636a44fc9008a347154464249f9a666046c08a86990aaa468c09e89f9032a30f24fccf5705820af44fc81a9147143f636e90fca34704540328459104e16bc2035009a67236a4999811500ca116434c861b255e101c2d79009235e209c4118825027605447b6885d252609ec7ab810d096611d42378c850a12468c1f950098a96321a413c699235e209441387db10ba06f48049292991f15442a58c8ea6833bc4284533f8ada171a99ec7070dc14cee1e18f569c3b107470e53399b52106466f933318d94cde0a88c6ea66b053c4f65333887e3cdc3d6882308c54cc624a9052a2bf163c8af532f8b661b4a996c0b902f54cae09f8d24a48b013c12f823905ce03cc01691c2a14308e42cc8e38842b1174027924503fe3ecc82281c7042a4282994c47d24214c9e0ca809ca1e7134c0ca90f2a34715d48d15325882636a2991c2b901394c861968138a63f16441f94859830e216291ac2670b2248d291cd2390139118e2aa869f08c54c76269819502654c6e0ca921ea63302e493c53178986050c7da52c18e7a4b0298ac313045d4c4e3a184eca6231c0c178516f808245ba563c5690c561b542d24a95958e29d40eb8a94a61f24440eb8920a56f46ec70d41e185ae07823efc15905ae1f7c041485390a64ada10ac077050e0852986c57b1cf131a60a08c68a6170404828530988ea12ca983c6250ed94c160aa8d1ea607075c2f68848a603075c6ba51e18a4612ca3a5c74b23c14bfe0eb8848a5fb1b5c31552b98aaa37e2206c40d082e4ae297dc48b017603b297cce4120de34f2873d0e7026d4bde2408e66a5eb0dcc09c52f39bf6095c6b852f1842a086418052ef84ce)) (q (ReplayFast.packedGroup 6 0x167c81890fb0a023cf23e0c4a30f814cae30d844b103d4ca611c81fca6333a8c0475301a65242c2976d36d26ee2fe28eac5d7260121d643a8f7a9d570f447764e9b9dda3f343bc878b0f223042426cf7b1d363aaa41ec27d089647522c0c565109a20f42c052a787a22c0294cc5df136d4a5629883c3021a1dbc36e84b89eb3204400a90130c520fd41fb846f1fd90eae1d580f90f4120ae2cd882a9b0b14ac7e9486b90d61c32627cc4f14ee17d45684c4f8bee17c453a4ad79b0a095462743ef80863d641f748ad87ce0f8c283849e887322b455f8439157922b64568ad70f1a2b42456c79311591cd639a8f4aa507134c98c4d8d9b1a314a598cb3109c62d5a90dc3e30cb616aa8e8d2ed23dd47263ba8ad8a3170ecc15e83da857f0ecc15f83da9b130b4478c432f874a0cba6a8cc551b1209346a84913922631ea8abd32b18dd439e04480a69863439c99b8c30982f07e460b4e0b8e5a3b023e1cea10f8532d60a181511969297e7058a5e988b324c637857d1889439e0aa814d19c12b1601f8ac4a09b1e243bb8ba49ee34de4649824f18893a4e30b8e930c1936369538d8c9e2f437c1ed4f0d88d2158a3edc5470fb5397678b81431a75396e2408cb8982f3c346194adba436489c29d4ac582b6450c3e480d48bdb17842f68ac4959b10a48e84ac19582305c5668abe95832b6c560877d15ad348614d8d20982f1e243bb8ad8968f305c5a345e78bce17bc82645e7959217dc53845db8bce176a70bd2370159363e6c781571b3938461da81a095a73dc472d4acd8ee62b0a469c06908ae4a0a465cacf0f0e1dcc56a48ad8f122b4a21cc78715990d9e218850486ab232c456843906aa196c1b388d29a4308248c5486f84124c5418986e910dd31a66238c72988308d430b4c1d904a397260ccc1918d2310260cc13f02a634825a6c5930c2d2b3e5698ad70ef62b6a566cad70f262b022eec5dd1a42050c7034a5f881a38442098e168bbb055c0a08d408ba7174c8ab85df0bee2d322ecc5dd14be29cc2ec8a7494bf17cc56645dd94ee2b442ee8ace92bf0ed40ce49278a72297c6fe435586aa249c4af835111a5305e2ef85f714e52d3e1db92948ba7455c60e85e316a906762e9819c968f29dc2f18ace8bcf17542f34b4382fa4a640ba4ab9957217542f785eb169d2ae655c85df0bc62d1a55ccb430bee305a2edc5db182a17c460b45db8bbe176c60c45e78bce17ac60e45d3a1ce04c22e8c5d30ba230649d98c1689c3138c2708982956f17bc2ea8b4c94c717d42f385db1685297e52f8a63156e14545614a638a26144455c4a5f94c2297c2878a62a3230c948e49190a16f19ec1484681886a14fc340937ca04f18a421d483ba6c620ea3edd02702a220ec3ed81bca12f054485b4fe9898e0f8c03a816f1fe612449af9097225e3fa23e0c0590f814f3e7519072a79b25c489053cb899a4ec27d2c7111d9e1bdc32b4969a20a05547d2442f8c4205a426682690d7210bc869865a869b0d340628968a7931cac3b551f38d6e11aa761cffd06c61b843848202993b01dc22f8ec2908b47cc4228c9c83c70c8c7c641dd807601b2002c1e3000a077266dd3c919b6356a9e4c229044a37829e3c57d0af238929e2cb5b0ef62d7a9e1c495231916b636a85aca78315ac0e653bf8dbe1b6c26c53bd8aa6153473153bb8daa1b6c2d552d58062073436f86db0ae24b529dcc6df0dae125a9dbc101276b14a40d053b38bba2d1a9d8c3e52761174e9d993b5168a174c5a653b58bda178460a53b38be617642f28b42a763113421d44018ffe00cc200810f096d441e2f7930096db05b45b650df85f60bd411f482b87c64374415419789a6441c41f81972692437a9d7d0dd22214eb686e864b20953d3e3a386450e9a3d3a9d5c62108b6412a9d4c05121760fda9d3c051187d272e09f89cb0f56461a429c853235d4e96395937ea747155c227846aa7431c0458e50a78902429a9cfc28d1d1d2f9626b84d51fd92db61388b6c82974adc0a58be4a73b14dc29c84d126fd4e6e18c88eca7330c641804bad8f06304a5c5c36506a62eb25c4c45308d52ba63bf878316a92b9e5738b8915d214545ca4ae797162b9c2878aea971714442898b8aa7270d141af835717614dc69a18ee5a6da3b949b88bf2a3770bdc17f811ea1f341cc87c91baa6e7089466dc22d1ae9152e0aa814d19b5061e0c3854aa6db1d7c9b953478efe4db2830c6bb20c1351e12a8d46a41b01e4906458b8b164e4a91bc0a124bd47761919346a18b02e486242df8dea0b7a847c4cf211d427637d923697ff04345ff41098212427284ac17123b9004e02280129f93131c7e4507980f24252204d0790811433621a90cca72f1cac21d51f5844a00dc82c8e990f5e00248fa5395891a3fb23e6c44900e23a84402800b20e5152e79f854b027a04543e649f98b0627e29c9c1c90b8204a20efc24f03bd4e464b8828ea71f16f482e938d8d0e25c47e9538b8d5e493a9c4c6df0dae126a99cc25b0d2e186c99c50019d9e3ccc800538780a20fd286ac44b21a93f067e087bca70b193c85440bd80ce02f4202810d0eb94e0e2018c01a2aa3bc25ffc5231de12f2e5e58bff17a21e3c6014bff8eea1e0c5e74bcb97fe2f2c3bc8c009b8f4e0c71786af1b8d4e0e35486a51b894e0645a80ea8cd71a542d8861b0886) (ReplayFast.packedGroup 6 0x222a2d2c5a5121250ac44245a583ae23a40d3889a89c322ac45981d7118d0eae1db93b31dc2449c94486d50db61cac4bc8fef0d7616941f18ab922a106ae168811303564ecc77092890e5619ec7d780a683570b441db83db03563d0417c811307561cb49bf876d09c2005474780a689c30b441db83d522f20e1c757811307b60be418f832303563d041d5852b08ce1cb43b6867508061adc35d937f099e131c21a83712262029c270809d0dc2008401182770ae616340758c170bd91386191831f014e0274010802304ee03ac2708c170b4217b65a3915087570eac219919e875711a4233853727d60f9c1d2d3b1096906ae16880ae822745e41c38371076e0b441ed82f91eca044c0d5819d27fa00bc29789788357044c33d83b705a20f6c7b2831f06060be40d58eaf22f20e241c3837107aa0eac3b7852f0a5214c491e85ed0cf619d44bc8507005e00741f180eb111a232445588c1110622bca1a88b30bc203ec1d290da911b305c91b8cb519c204f469245ed876e0b448bc83871d5e0f6c17c811307561dbc294852f1eca0c8c4bc88a111a206d44d34533a0ca31b2270d40d04ed0eae33c86710eca3e440d04113876e0b441ed8f6506460c7c17b82f91d5e45e41c4838706e20f54944876d16ea0eac286852f0a621b5436d872b005e0074a16895f026e03ac28388ad0a66252445088d113a2265c4c580c50dde13840894533868250cc299865104e2305c45988c70bda4bfa299c3e30d961b24a1780a10b9e16ac60b81cf109222ca0d5c53303560edc16883db1eca0c7c18182f91d5e45e41c4838706e20d041ea888d0e56223c0d281a101363e42447c2d1076e06ac1ed8f6505ee1b6c396872b285a14cc18f83031d5e45e41c3837106820f543b283ab11f62564447893b14b622da446c76f0eda14bc294888d111e25e2446c88d151e06d45d7488d8cea1bac44680c5036a0b7458f8bc50ff6178443487208a670edc16881ab07b60c8c7579179070e0dc45198aa30a661dbc29481b5178d14ce8bc83b705a206ac1ed832306e225747b2872d12f20eae395872d076e0b441ed8f65251214cc21d41aba2f20e1c1b881ab0756237457a81a71545237616881ae875745e41b882d1076e3abc0d58a33035f0c8c78c41ab876e0b4475781af0eda19d49bf876f22f20e241c3837106820f541ed8303063e06ac1d584691e7627cc51481a711b90eae1d58bb10f122eba1d5c3ab111b2a943c48a9c87571bac06282dd0ff222345908add161e08341d5488d8dd6031416e87f914b62bcc5d48209075506ae44789e3111a28a40d58a30945319c429241afa2f20dc416883b707aa06bc1858315145106be395872d0db645e41c3837106820b441db83d5035e11a41ed8f3b05ee0c7ca1689f314d6223c2b18561260e1d943654a6b834e2bbc56e8af314b71bac06285e1285127ce54789e31542296c535820b0bc21bac386884910ce075c1d58a9f150e194433d86ca835f45e41c3837115e206ac4f181af14b506ae0da81ab13e52bc68bc8371070e2a7457881a7146150d6105820d14cd03e607c91b6a8672434a18c789120550be30986c8a85b19d489390070b9950ae37580c528533d1c39050dba1b61c821eac31707020f529e3c68704361a32617c15102ae30ba975c6210d6a1a1a974c55325d53f1e2458fc69ad3389c9e38d68a16b402c13e844b2169169635d86b70b4947ae1e5815323d53be677c911a97072e0c9745427886e3272a0ec431283950960a98d1ca0d71d4c83554239022404c00a8ed8a3a3132c8978508a0d747bc83591d0a8433024605878b17b5507e7678f3307f1507621b8656a8371224929cfe524a55066360844d08d546862c98eb69d7b46847518ebc982713242658fed07e6123c60951f5849a47d2609c42b086a3f942dd85730046101a608cc1118261e2c5f054178d72448a940c5c1250150567f284891f32412aa09c2f905ea0692a08c0cb05b92e8e1ca8b711b812e0e5d18b830ee62e025d1c77f0ef22e8a974cba7170a1e2c5d249f980a212449744437899210dc21589f8a1bb43749d5540f82da4732a06c317063e0802a05d4050cb55026136901aa80f1c0424b54058e921d3c7a5540382ce09948a64f85a25e3e12a00c2fb05ea09128cdc52d23354ffe3008e86a62b08241509314a7fb0ed40d253fb84120a7c11753f98c421adc7d253f784d20222964c4bd25914fd626981329df711f477d46958c361a529f9c165099a3e0486281a48a33146413d875f0d194fc608a8cd8a7df093c11293d8a7db11d429584d8a7d7113c21d5171870e0f5a409c81322e1063e1ee918c824f45c40c784c50166049c3dc53e982d613929f2c0bb27c94f9e255840aa7cb013c0b882e7091603ca9f1c44f099e10ea9e9c6c10b1e4f4c32d53e18956157256ccad915622ad43be8aa895b34f8456c8785157d4f863bf8797158541ae21a906b2145475e34e822d23ad4f7e03485c3080d4f7635b868ca7af117c9eb53db8b7a4e0a9ecc69b23ad4f5e27e84f70a023e8a878c6210d7248ca797c48f1e5d1a5634a90f0a7ab01441fc908f10554f4e3a486e0a59301c496453d1864649e29d9c3b71fa54c1e8d193070a494de6377835b05b54dde37d901885db1bf417653638dce1c328aec10f22b92c7637d8b1ca6bf11bc0725337a0be)))) (q (q (q (ReplayFast.packedGroup 6 0x1c7c383874587da26da38fc31b027623c417791cd182d127e1f183e70e12127a1dec13b08620f8c1f38b0e81970d8409d878b078e45bc21883e907c60f9c1f280cb09b6141c284942b17623d944a4940b060a1bbc0628f3b241e265c24e86d50e0a4dfc4db88af074205246338f51064a25bc106811d0f4220243fc8877109e36142be857b0e8a3a0c38f8661077a257208ec0f7023905261d0830503ae08246c287f90f4203dc07e88ef07864ed2065c13b0f221e3c018801d07ca4f74a19942f286206ac19480cb28164c3c80c8ed5286a1be448b92e30bfe138c0a48981130a2504480898703ae0ff468240cb9286032c4c15435a2de0f9496654338f160f8c4a480cb0932262a0d5c1ab1282031444b54319312032c4a3542f87c612629eec3e309324f724bfcfe712fe25ec3bb896aa85b4ccc4bf878112e550ae21883e307ce142437d849ca85350a44e48799135550a63c7879113454d8e3808e129faf4d8c7eb540b886200bc09b915102653d967b2878b0efe2762587cb0f0a114ff638083e307ce125a9eec98f019625329e7c7030e520de43ab537987d20f8c37c86050b454cce99987990f0626c2692c031003a34941015363a6c626c43bf89a6a6c71e5c3c289d4a66727343c289a2a61f0f9c1f284b085770f0433d82ba83ab0fa41f181d303aa252c4dc87070b554c1e37d8496a5ff0fa41f186f90b5518261f483e30b4616ac3049222a2571bdc89548d188620f8c00e83e7005e2354284878b11a24ddc45a86fb224d4b864e289cd0ee62722456c4310df622b2462c78d11894a661d992e0a4cf0af4346513986460edc89c876ca46f18c449051e1803a0b1404451dd9252467e4928787124524c648f89031262250c44189aaa307236445381a711e945be1f18d9aa2a314a41bb4f1787d20f9478b5107921a26e4883894a8c6f26d431b89c885d30fa41f18031003a04842d182e903f52b5e56b8e1ea24f03ac24e5115a22a449c4d887731355449e3be878913b144564e889d50eee269a86dc701093d42061f483e50cee3a22813d30f03a607544a24fe79fce27643c289aa9fcf1e443bc89b09e833d044e8879713553ebe18a93629ecb27543bc89d09ebb0f0c14a4dbf879e0f446df4f279e9a3c9c4864f4d920e0c7c4b94f418f161e444d34f3b91421e2c44947ef8fde0aca793c78712113c5e33a85c49c2b0fa41f289b31e9a2412258c5210961384e3918f4a9b0b0c149bc4d678baa4a62496c4690bc62434a188908915f22bc4964c6798ce24326a4c3e907c600c400e913d0df216a2692ceef03f532d649a89370f0e24e24b7c96f1381319e47f878b121125be4df878b12dd2f1e5e389cd138a1dfc4b94c358aa6155470a4c2f886610c4191926707ad2ec65d889c9138a1e2c4b94c1d983a269c4d58787134530b646a88cd0f0e234260ecc1d13921e4c4e84c1d8f1a1e244e24bc7978e1e0c3ca89d4982b30543c1878f13b130564e6877913912f1e4bf877b12ed2f1603588a497632ec44bd878712ed2ec63ca878f13a12ebe0c6906c97530c7c8c54b918426173249ec31f1e2d246624090b086a742944b2434586a60d141a4892886a724641a9897a9223244448c834b127924461a2834312212d1e1a7891506ca25821a7c34b069e24a2590c2a71231076e00681da963f10cc133940a961f1c2424e4af58dfe168a579c45d00ee13448134aa585f23d721adcd4906860d6c5524af182b245ba577c079099a417256ec62108a24f7255bc50301ce141a551c59319112a86777913c953f01648364a9d89664d5c25a4a87950e17122a5c54b02a6055c0a78c34950f1144535d3c71e221a1a52dc059118128ce84084ea9463133c8df4a2989a246fa4f9c82512b33074709492b925625645ca877b1721278e2088cea935f3b3c2e9495f89e213fc86949598f021e4c5d2492b973a2e843be8b8e91f73c3c17a829491bb0f4459348dba1ba0fda3b4c5c90b9615b43b4845b0d19232655b8b450bc63052460d3cf1e6d22de39186f70ead0b3618f82cd1e3122ce616815118bd22be49c878b126d152e2a58c2f18cd223e269845d26652236238849691171ba438648838dde074c16d91150b6d21061c18f2690370ca443946f3821a4782367c38722f119b627f89ae8c7b04548c145b7853624aa2bfc6f923b9110e18685650416075c37982db0ff21ff442588410fd23bfc2db857f045e4fec30d8443054a19b440d863c8cf3131c28346718df63f12270c3fd08cf0bcc41884a887ab4e5c8924027804e005c07543ab9fce02721d2c309123906ae06580c71115044e08982d1076e45e41c4838707aa0f6c18f8323035601d4138826b074a1b2c36786750756119c4bc85610ac61d942848f4b0e0a184a233c51d27650eae1689179035609c412483b707aa0e1c089826b074a0b4436586710cf60edc1d58d851f5e02b21d5c2d10d9e0edc1ed8323063e1b2c33a86130aea19c403a83ab08624ecc39684cf223a3fb405692371c3e38646e18d67044a405a1d5c6790a6e25e477083e327750e9603a83b705a20f6c191831f05f211a423383ab09c21db436e872d0e560e9429b44e185a20edc75783db063e0c8c03a83ab08ce0c0c1a086750d76138429584030bdb36d42d2c4151b41138635d867512f20f8c0908ab91aea13842d288db034e) (ReplayFast.packedGroup 6 0x10a423584310706141c1a2889900d6240a1a2c5530aaa36aa163c149023a0c8c070820b1e320edc1eb8b1f086200c428182c725fe097c77791c31a4a1be421883e907ce00bc7808841026e478460b88c511990b1e8b7849f0f1a0afe4278982840f250c3c689468293047419181491b120ef408e80e122de10cc2188877129a1bec07c87348293047419182bf077a03848b7820708fa0fb443b8933076e3c64166814907ae0b1c48289b30682248418385e31105081e08e8323057e0ef4070916f040e4ddc43b8985125e0edc78c82cd02920f5c1638901130e0d0448d83070bae220a103c11d06460afc07082071f8a3da47a583450b9e30bc4538889110a0d0478c830711060b1c44342078df6081a1a2c11d064603847b4806b1b12243a08ec0c722de04741b7896b0f1a25cc1de834512da224c1f689650df63da403588fe86df047406382f312ca45bc1f6896d1dde1be447f901900d6224a08ec0c712ee1e2408e896a868b0ef44b6916f26ee0fb44b242bb923e1e34491420b939a1e344d84103924a2524018801d121207ec14d8f6681f30c5c1d8836f07ad038607c875f02064b84070911482071dec3ba89d081f345bc081820b05760bcc1a283a1268a03e21d0c20b05760bcc3ba810322de4d1424f4345931a1dd44c442bb85761dd43bb89a2857727243c089aa84170ef410589b902060c8c8b783ed24f22632105c3bd02060c8c3af843308520f9410582bb1daa0afc8bf85ff12661a444c989b30cce0ff472142bb877a226c401860b00d62412105c77702060c8c271820b24f2260a105c10306461d7c018801d07ca0bcc45a894104163b5415f891722fe4b8c2ff8acd125e24044c089870cce075c1fe8d6e84170bcc103c897122e01ac48041038ebe031c8b7897b12fe1dd4179897312ca0ef485240c7a2de0f1c063875f0ef225fc7b28c1505e603ee1de898d01f30fb44dc40c7818e276407d8f41078e274418780f9137227441f383e50bd645cc433887110963bdc0818b7511e643244b0820709622662103c0fd236e0fa41f282070b9a25bc10683fd115e12a428688b882072ec4330867b0cea22bc4b7820d1d0503e607d8f41078e2ec48b783e501f2082c234840c81f30f1c07d80c713b22ec4104896f1e82274418780f918ce040c1e0867b0ee22dd4286852111e626641d183fd01fa119a105c3c701f6031c4ec8bb11e82274418780f918ce45bc457829f041624a41f28419082211a41648dc884170a7c2fb830f07ca082c9fd84190822073c0ea86c30d823722105c5f7061e1f8c3f5880b10e21c341f483e70da21b8c74b8f0112c108262fc8f1682072ec4105820912de420445740f997620fa41f28f5112de03e410682bb115d03e64e88bb107d20f947a8896f0c0e03e42ef83e522fe040a07cc9d117620fa41f28f5112de177c30388a5068a2634445887101f2040e081899881f30f94290929506ee23cc07c8960868b181c1f483e307ce1c147718f010b5219444b081cf03e60d14424894a81f7031c07d8eef0df2243480c8bc481f7031c8b789b901f650a417983ed13190e7e4258efe85e70f8c00e83e7005e4ddc37d927907420c7489340fb818e26e48b782f30c1624341f680fb13190bce0638f13137245bc018801d07da263437d8f690402441a0a4c5ff1e2d03ee9bb8bc4818f1e440a48565018e3f9ca14937f0daa3da439d40c78aca031c0a4916f092e0bcc1cf908110ee4c3c1e0867b26fe2dd43b886d50a1a40647b483050746129c4808987112e03ec4c044a787da24144d9889b132603ee186820b01f613821cfc2f30f1e127c8b742f38f1e0fa41f383e51dde1be478a9019077a30544c48907113a26f49878f01061a082c4ca895b08da03ec1cf82f310620ff42534565818e05243c7916f0aca1ff424b871f11a230541de887691a345bc219842907ca2dd406586d52032234478a83bd0d15234646883ed120a01ac44d48d1920201ac44b471fa2de3bbc43b80cb0daa1c7c76b487793760fb44c747fd8f221ff22b2c1490f2215943fecfe72852245c39dc90310ee1ff44ce83bd877a1cea43bc87726ee01ac44c47fd8aea240c018801d1e263c5c100894323aa267a24bc3e307ce1bec1d088d1092d159606380e10ac91cee77786051a9115960a4878f119a23ac1d0898909c626d437c9019035a2272271c3ed22dd0ef6328937887430f8c1f384fd260d0d861f292ca860b23a41f688e082933d041e3811d976203868b7846924bd031e3c580c7023a03840d988a081c304ec08e8f411eca502c3c580e1035223ba08ec13b003a00bc08e9377116a03ca08ec13b003a00bc9c040e187864eda065c3c301c1031e06380cb09c61e2ca17811d077a252208ec13b1e823d94a0583c717620d843c583e907c60f9c1f28305123a1fe40d98f3b241e265c24e86d50e0a4dfc4db88af074205246338f51064a25bc08e820d0f41138e09d878b086214244c584e31999032e06380cb0b9e22d409d942b285e0d843c7916f11e217fc3058605199a1cf439d84e31282261c4808985060a24742b281d7251e1ff2478c3e51312138c2088ce890ef45bca1489830c0a213e1f6899c8e3f45bc777860b093f26d41f689888197031c8b783e50836278a063c0cb116a04ec3c583c722de3d047b2940b077a127c4c580c71e76)) (q (ReplayFast.packedGroup 6 0x14544c841f7819603840fb80cb10ee1d1400e877f06a60b443be82bf08d20f641c5838910f907de06588770e8a1dec24f40cb83ee032c10480c7076e0b5416683da85ab031c0158031003a0c7c18b940d0c2e441a166c0cb086608240fb865707c60f948778617058618cc8b341f7a6c607dc0658209093e1e543a241f78e460b34065888303ee25141f6936312810b361f483e7108107de16a872301960824218801d005e4d8c24f83531dc21e4c15f8ea506c24e8c0fb837507160e2409c80f30112305c44341f7886645e432c875a819721c410481f7059a2ec41db802b139227442f8830b05d22584065917910b624a41a78314819700ac1db82d508660d0416e865b060a3b8406582eb11e50c161f483e30daa4eec2d19223047608e41ed42eb861627242f8843307d21434290899901fa212441681cf131a1c1490d42e980560fa41f3872f1e020ddc8a891330e0a1434479899922c6263216ec02b076e0b148f48eaf154a2354a0588a5034e4ed447942cd841230720fbc02b1296031c39d872f12c21c1c10489c913a217c41f483e307ca0c5c166834105d61f7c0fb81cf03e6168c494890d0c2a0d441538e8b11aa24e48fc886f13190b3618b83b70e761cbc4b0871b0e0e274410489c908660fa41f282cd1d1632d41eb83db07020b2c90d890d065e073c40687e70bf10b3618b83d707b60e0458f82cb0c2a0ba2104c2dd05a200ac182820910e227044e885df059a0c3c4a542cd85a20edc757802b10e222941f483e70dd61c8443487fb059a3c04382898d1e060d0418442cd822600ac4948b47059a0c56792890c860b0b7401582d1076e3abc0898305125222944e889b9062a159437388690ff60d5c4a5896306820f621abc2d1061f0c5c78c430585ba0b441db8eaf0226384c9b186e30e061d147c5863511120c141f68867109e2484390831501920d2c7a343059282261448d81d90696212216ec885018e384c9b188711d4a0c143a2863506a60b7418781a9117d0c3e23488d685bb0d5c18787030dc60fb4427870d109206b443481cf10ce1fec37282dd110e030c271820b059e46421abc70311260fb44a0835706b2222c48d4893909e0d5c1ac89211117138c443488992a60fb44ab4887917e0fb44634885910a21c40634885910a25b41f6896526c6031a31ac5cf0bee18d2442c885110e21c47a04887933a0fb44c193631e8122167a087971107384c38086ff0e8918d678b863490fb0224057487b85960c7c78c48718dfe384a3a2c7451315219e1f6889a909f1bfc381894490831c0c370483186ae24522d5c3e907c6193c2d5471f8e3e4ccc4b547fd8d821d6a3f5cdc324fa376a2d8cd751af216c46b647df8866195c0fb865a8ee303cc60b473b87d20f9c99e473585f20bfc1224637896a043429d46359ace38542f589be818f031c015897a81c300ac07089d88c6718cc4949237124518ce31b86350c6626e2288c51113350e868db887c83ab073c0ea4045808a0e82242c43509091c7e2a0942c8c131be430446e58dea5042368c3e727c519b618693fa8bf317cc98a4309861221ea1a6c30906990d7e1af8b8a86271e0c18945e1898e49ca15dc03f057515962f58fae89c70e4433644e1862a222a258c45123e512a60249258894f1bdc7e2449788ea466a233c45727bd0e961db829480571cdc01543a388ae3b321d0c2570fbd0dbe01f92a2868b0be496143138d264dd2163c03922310aee12e92ba83a700ec7c9411d886a490a081c157248d031635d90768057047401580c5183a0b4401882bb003a047401580c5183a44541668f19062e07ec1ec834106060bdc1db90b7020619d41638909124a24dc4a489a7137e0a6c44181d3125a15546ab41038056031488a8c1d023a0edc78c82f7216e0f641a0831706060aec16683e907ca173408182c78f12240c49885e1133d0aee08e802b018a44540898c1c840f04dc60b4103820624da062c02b023a0384063820705760edc06282c707b60c7c1908f2700d62282163c02b040e03144e2811d22de10cc1f282c5233e196c31a9164818b0474070802b040e0aec1db80c70dca1e1c06282c707ae0d041a28907062617dc386886710160dbc8c58cb486df0b148cf88831dfa251c07c895a868b047416580c4858f0c847a6806b113903163c3811d01c200ac15d83b7018e0f641ed834106420c5c7a6889d128e17dc792872123ba21a41c387fb185a03141d242bb93aa1e1c4e64207840e45bc2348e17015d081e168811c80570474070916f064600ac1798207077a362443b420780560bcc08e832301c245bc1038c2f07ae0edc7a586f910ed082e813890511f2076447b420780560bcc08e80e122de081c9a28876840f047401583231e320b2c1a0843308520f948c582c51006173c89c82071e2a1a2a103c2f322de22d410383ed1266241449081491289081e480892f123625040a4c307110500ae08e832301c205241058f190596047416386fb1f8a173c9bb832301c205241058f19076e0f5c58f834107d20f941b78207005622b48b882bb0c12184474583a10f1a227448389350612220a015c149023a03841058323076e0f5c78c8b1f058e4ddc37d8fc506de081c2e783e9085211ac1a0843308620074015802f07ca425407591710c1218441a28e8b07432264184893086df) (ReplayFast.packedGroup 6 0xd44293831122be181a427c115029e0b5c69c884182d22782418cf6119f10d3e230830b069e02b2416c46124bd203667b93011a75201e23080ac90070f441e78dc08fcf01d43f2c4c708ba10c20f0c00d03c11f7ea0180ac8e8b0f749c4862b08611cee05c872fa18a10ea394c47d24b91c7e29d92150a691c6e4e9827d100d1c368c693c320091bf61bd82d28dd3045467946e782ae4ba2342c15102ae337231ac2a116c118ce22d8ec1086112a62548fb9063623b2304c6cd0cbd01ce03990ec8c0f1d4c32b45f98d72099c3a49122803b007457945f1803a41022efc01d23a1174e00e925287ab00741ea45b7803a3e122d5c01d1f41168e00e93ea8acb0074978452f803a45720cbc01d032d03fe00e80fe8a4f007464e4401803a1002292c01d20d1145600e85248a2700748d141eb803a07aa288c01d209d143e00e868481b3007406c44e3803a46aa25cc01d225d129e00e911c893f0074892443b803a41e221bc01d1d7510ce00e89788863007421d40d7803a035a019c01d006510a626992f527e9103e136919887d344448694311803a1ad464e843706210f9e00e91cf01363e021f2c48f0b2a46321f1c59505e10f5e24084e6879b007464e84c909964d721dec73306790d9e25e854309d10d8600e83fb08be01dc1fb83f50b1a4f5c797941a861700743108c9d0d6a117c03a91a3061610dc2dc865706af4f34975435384ca29f21a8c6c31b4616e41854147828e049a1a7c26921fd0cbe1db9120862b427c1d5431184e64442187c3cd164d0c2e00e862108be01dca13903a85e71b6426c41c983fe07f40e487090dc10bae00e80b900a200ca16fc341067a0d1a16ec2130bfa3c4216acf351a450b36311904b277106a64f281b1035a06a44f442bf80f2135c86b41e98e0a3eea0d2c4c310c5042e0b7910d00ea13340754101a48a16ec68440eb803a02e4024883f026643140d294130202042c82b81e901d5035627e84fb0739034630d869b2169000e06a800301a10a5e00e8165099a02e486990c51f02012483c850721c6149ca09930b034909ae142875324c5087687a8462842f007410b821d0065082600e8fd3272e1dba0fbd1531e22174a0eac1a1075503ee2978fd281c31134202934f0805032e9b98de7045a08a46ae40c7a6e63712018c6671c6100be0aa8bae805705e40bb8087072900768b780cb003a031a012cea90cd90076015801d019600949e889d0804b1c2c012401d878e032c07083b70412173c07d801d005e00c416e83db07b200ac4948317063e3c9c1a089d11e4a252a018c01d01f6032c60e402f803a08242e780cb05960af416281f7005600bc4e8401d81f603840658031005606bc16582c503ee243449481d5041600748e192ff0c66355200ec0cb01c208242e7802b035e082c08d82c5125207dc165890d03aa0af449c898d0862229400e83110b6e1f943fd82df12961bf41c18f4b0a12478418788d481f7032c01580fb0049082e1db832307ad0826401802483ef10cc16882c50cb5038606580e083574bdc67c402f921a263449c892903aa1ba4690401d803a00bc7bc419d822a33e2065c02511c61bdc70980cb06c20fa41f3874b27fa067423483bd057d067601788b51ed600741f480cb07ce1d2c9fe80f106a60a5c218832f25fe18241358391026e305c18a40cb833a0d4c37b829706c210c4214802f07ca1d6c3888f6b116a1c5419381f70c0a4bfc23580cb09fe0bcc16681371d3a06ac65c814119b107de1f286f70e2a0c9c45a8f6b052e1d6c0ce88b706c200c400e820104120c2c10581f684130f8c00e83e7005e03ac24e836708d20cba0ceceb506c2028c14b88b706a60f8c00e802f05f20bd418e83290eb60b5417585010e3e03ac104819d05922c741a8892685ab0a5c45b875b05aa1c7c1b383bd069d0b5614b875b005e0ca418e801d01e20d8405188b7086610a41f284690aae13fc19792cf28260c5478a81ab0d0e460c3b08cfa852f0d84219842907ca0d5c23480250dee0d4c1798e13280a103c17b82f5063a0c8c193832f1e2a195434382d506a2370416980a3052d103e75a802485ab0b544b98907054a248a16ac2d5121e1e0c47f4381859609121abc02506c200c400e842907ca0d4c235911f0ca6193c78384a71e26501489e820b06a235842078d7486a71ca41a9420988620f9c214802f07ca04dc0ce853b097208246fe814f028232f21a9c6f71e950d464888951106224ea185c39123110afe15f830b06a50d3e0708877057e1e043c2849f06a60e2c5d9432f86a6127c3c18876862b233445d878311b10c3e2198429182e3e442a5430b8f0a21da182cd331bf10ba60b38d2a85ab0aac59042cd915622ec15588cc83ef10446b640cb8822372a012c0cb003a009421480e1059a2f1c0fb82cb17520c7c1ed83d9076a0e2c1c4809d21cd07de06582cd03ee0f948778bc701c210cc21483e505aa0f6415e9083191e3f7a16ac6ff07d20f8c018801d07120e14a028f04859b0d840fb80cb01c21bfc1f483e30c9e168c30385ab08d21b1c7eb82cd0eb646cc1c2922283ef0d840fb80cb08520b54174846b05d713ec07042e985aa0d8406584691fae0b44166c0cb1fae03841f483e705990b560fb80cb27fa0382166c74b07b1082610489b10a2223d2104c20911ce143c47242098a26))) (q (q (ReplayFast.packedGroup 6 0x170c33b831482bb031c49a807508ae013406590dd114e024400e836720ba019417982410c421c342e091290a56146c343865307b2400404385dd125a0d649b99286819724d4063804d00ca024403a905d02ba032c1e9818f0ca205e48a643d3926a01d482e809100ca01340ae845709721cb436a836705e618849e3868d11ae0a3417c83d30ab61c5c9b840cb926a01d482e809100ca031c026815d08ae12e4396836705e609042ad922d09521a4c1ec90010bba032c59f8b3d0f162c8a2eec5dd04523a6a254c075009a115c82e806502ba1cb431093c70d0e4b54200918482bb115c47b40c782ba24d403a905d018e491433b8f570a5a46121acc3d9100629b2063c367126a01d482e809100ca0bcc12080c68197336c065888b11c9057649a807520ba0244032815d05e7115c2de92eb08161cb49f6415d926a02441b3807520ba18840ae801d061e0bcc20c8d8e861f19647968e0485e7090417993730452362a179c419010e0f646df8a6c82bb01d482e84570c4223d4179409186ce02b449a815d009a0d9c04886b5048201d482e84d308ae188403288e70abe229c0438ad3125a0c3c1ac9373045223621acc3d910062c8a187c04d09aa135c269870d11e244a47428931153905761b380910d6a090449a807520ba134c063c4190abe0f644b58c351b7e2c8a048c935018e01d482e84d509ae02441878f4902ba1c1c3828fb906b105760ae893500ea41741878367207e159c03a905d09a6115c31084d511d60bfc25988d282bb0d9c49a807520ba135c26a830f1e92090406380910d0a1bfc38387051f7210644b5815d09521ab43588b308d5b055c6e04685926a01d482e91b1207d12a66f8814f19c10c3e49a8367018e024422b862100ea41742698657061e256c81f870109524e3c1acc419083a05766f98e2502ba338a187c621126a195c03a905d09a60d9c22b895d0e021c0c25489610abe0f64120830f04521ab45938b3b16360d6495c430f87b223641128685115a0c3c70348d99bc237040ae8cd4818f115c310807511ce2362048c4570c4224d403a905d09ae134c06386591c0a1bfc39b903f2362106404840c78c4224d403a905d09aa0d9c063896312ae3f744b285c1207e1c1c3828fb90832021c4b58a7514d2367c3588dc105ae333a4b5d373045237124b2c45711d60bfc54e88d292c7031c49a84570c4201d482e84d306ce195c4ad903f0e064e3c1208087152a1ab420c86b31b89256e22b85c10ae6072c47540c7926a01d482e84d306ce115c043895b0caa2574381855f018e25867f885bd051a3f4c97540c784822a5435688ad0a9e10640638a6e92bb135c3ac495b926a01d482e80870c420d9c32b89571fba10648d8903f083a1c1c3828df31b8a3ee41128ce305ae29a21b3c93500ea115c31086b904d2417470284b91e5a1962048c62111ce135481f8f490ace1a2c13d895b0882016404887b91f0e107471583671c49256e20e8ca492af163c2c18953a07e41724a8caef1a61253659f87791681252e3a08103079e05fc990836a929310746ba4947883a38fa4a2c41d1cd5250e22b86b915de0a2c4998f5721ca0f0c4a0c1a1021a461249ac935015124ee43c8939883a36d249bc531081524d649280af00ee115c35c828b21ca3d5c1e1820912670a2c7ab84570d724394298918491171d04445487f80b200ba3ebc7f527151f563eb87d50f9e3a8443f493185f24142497c3cf2491243e240890f1ff524b61ec8803010e2aa2491cd4b1246314247bc8f709b211d4469492984963132493c2730cbd034e16b815901a524969928da09247095c6c845438a8612f47d691bc92434c9471a491d8c42412c86e891c923f4864462876f14d5247626783f92326195a48dc26d2441245625c8f1a922311d426c41db8efe2b52069c1db01a5243e90084ec9213133c484490d8a9a32ea484c85b1e9240a2483c7931561241613891ee920710ac9d9868c8623410c18847398aa61ce4274463390b618ca480c3d10aa606fa453c6212042229c32e48ff87a20ac484881be91eb486447a48f997060a945fa936f17ed23de26c92d508f200ca47ad3bf09b21b642d448f38eca1572478c0bb01721362477d3bf086123ae9c8868a91d309bc45f42f38cae12e417987589193298c46448e780f242f421848e5a6e63702470c6af160d220e02780f1265a220a2f2ca7514e2179453b48d9a31a195c38088a691af4b5446ac03308f20302468c5250ede064c9cf8021026123366428c6d090230ca463d3731ba608a46ab46078c0e149a462c2fb1e2225c245fc59f1d7d22ee2ef8362916f09b481448ab80f202e4029825f05ce22ac94e858d225922be2b283aa915b1acc3568de0842f085c2e648ab9f4e442c91448a789721d623aec2511b2d02fe24990a2805b1334029825f02d64b6c3ae81350b1a00b405f83351d850a1624889f90509229600c917490fb189443e48a187864e7a44ec2d702b2000a44dc0b901e122663c781c2912f13ec8044893817e04e2445c4bd0a863eac8de48898e0e4632443cf611b352216132816d2299220e94890e090b7116c42d487d89a210c243bc45d264d0a6e14d8baa90e3470498d84d3032a421a437c26d2359219e04580a890c7118492f8d9a90b7134431484308c0f00745184351822a30ca188c6210d6a) (ReplayFast.packedGroup 6 0x188406d865d0e9e1d240bc81a320ba136423a8f77002a44b40338fb305c2500420441a3802e00a425081ff2802448206dc35f010a024406d87490c9e0ef48df905d08ea461405640db86be02441b38085012209b489181a320ba16741af80ad07a60f3406d81f503ce1cd41df43cd9e261c4c1ca82f50e660cfa1dec89f11850d9e5b680ae8347005c0148aa103450d7e042906713e5080e101835f15a21e5c557435f8f32241a101cabf157a1e5455441799e263b5c0fe40db97060a2c74d80db11f20a949a3878917f1036e06d85450a9e374206dcddf0a92373a063cc0d18161de45ed4091810a080c2ce809100ea4174137905f0b160d7c05680650c0e0d9c0bc83bd079a193c5d983d301b6157c0638a7b1bf2155414543d38cf64cec7e943cd810a01d482e826f08ae188432d84b9237e11d48c2435f810a080c048807508ae2d8c25c8f2c8407024403a905d010a012c137905f08ae188479e902b0cb212e41af901f1e36080c0e38edf1fc2188432c8085205602b40bc812d1eae19dc92243bf80ee019446a852681b7036c0f5439d8ee630321b3c07912a50d7e329891503f90d6e9498032869f1e4c3cc8bf484d3115c134926a86970d2c5578a75053e2a321a5c34b05460a84536434b94ce0aac54443499e06228c19b4313a8420c4c607879517bd0c4e3c7878d0f0e2f72187c7990f022fe2182c7750f1a2f82179c35b151e2a5c1a48a9085d30f0c10442d388ae19d449b428b98224d1c607877917b908de05c823684e32fbc2f58be284d30f0c1df868c84c71c047854091812202ba11bd03f026508c69a18ee918121dfc5ed418f831e1792105cabd157e1dec561418f831e17cc94d418f95a217a456440c7818e2dc41af8bb706962f020c3d36d25da3b94189878717ed049e1f4865e818f0f1c9c98b70812302a435c845705163d5c87283c3012224cc4a04091810a1ae422b828b21ca3d5c1e1823104c60654417823705a6082c2af91210122021411884570d720a2c7ab882f04c608dc16990e5078646040c88b4f032a1dbc8338edd110502462a5817d087102160488921126a01d43108457010a031c35a85bd25d625c427140c7926a021403a905d0996188490680c716da09c40b9875325ce049c19f812705ea0ec4784839c824f0e6c1cc83171e11031e0428621069e48347b080911bf232dc1a78127012224d40428f6100ea144c0638950824f24d40488df9010a032c463824100ea417426484cb0c4248347b090bb077a463440183d927ae123c1788b16818f328466481271b59021649a807520ba021406382710d61031e49a808506ce01d482e818705e60194063418780ea417426984a8810b061c056893504d22db40488187118e090404286ad0abe046c569928b13f9021649a826905d209c403a905d08ae021447a9227097224448c2408580ca24d41388b6d00ea4174310885b24da133c922833f0b823acc370874f0cba3814383818f07360be404280c100650ba649a826901220ba4026895884d30c3c0c3834f126a0244463824100ea417422b830504d2216c267870d10060f640438a6c84d3156c134434f81222562187c93500ea417426a84d701224d744ac426990060f645698b22830f24d4134902d282e1bfc35c807520ba115c31083670b8617743194091861e45a40488935069e0c3c49a8091030e09c453e804d14bd061e992830f126a02441e6818701590f36992893501220c3c1e98417079a36621e9d325061e36920c3c0750a2610bc134910d030d0c3e49a80750122144c82e83d3126a01d482e80910992132c20c841d26ba367a065c07520ba115c28986210d7209a4a0b8fdb0b824e32048c935264a02441878271019610746ba90ff08323592065c935061e09c403a905d01961ac635883d28e2f1d3c32e4709822a32fa187d32501220c3c6a543598e660ce2187c9350e12149418780cb06b2031a386c075009a42ec4534709926a01d482e83d301950d6603a905d00ca0d6417940cb9292024604880cb0d5a24d413888250d63188403a845b121210c2356c9350c4201d422d8431099e216c1388b6d009a408485d90a08bbb1704343852b0805032e0658935012209c499285dd21fe45aa342c11500b242fa2eec0cb126a02445b693250bba01341748187883a3934696818719d5177652f80cb926a02442e185dd015a019402682e900ea41745b680ca8bbb24d403a905d07a6177420c88268bbb24d4048807520ba0f4c2af854f0b8601d482e8b6d0c42090420c896b0bba1a1447a8167198a0544537468584e22c0c32e8b3703b22c6447e83d11645177620e8dc48b8701d482e845704e2188435c85f9205a505c9c6874f0b7a17042d486e108e24842187c62100ea116c218885b0d7209a4187409181224c944a3893520c64c948b540c780ea417422b86211fe21ad406344a980ea41741e9c4570c421ad42de938c86b301d482e84d509ae115c7f886b50b7a3d24146911125d60ce404388d0865701a44754219929a2c8a065c45708ce3ddc96a80ca81230d9c04880ac82bb2d0459f87731679032e29788d6818f16f4179821911d502461b3893500ea4174048806505e6090422b8621018e0134065926d21ba133c8c6815d123a126c08d87090df60f64195818f08160d1429592930aca1a420c7d26d08ae)) (q (ReplayFast.packedGroup 6 0x6540c984970ffe10ea093c46105823d5c15b8127046e44c47818563111d08de230922d0ab606744f44127987e164400c8126826f136c0be8661046e06540c982cd08b20b1409b801906b90b3624b9184858b0ce43988416846f136c2a5817d0236116403b8f57050e0af40c784d322620ce4398904a831f136c230922d0ab606a453040bb80a202ec61f8db68177136c11b896702f61984175818f12160b94413807700ca014401980bb09b6259c0bd845927aa0b3406f851f1b260b44162855115250b4643e854305a20b7a166c87d27aa0b34885418f80a21164032807705823d5c9918287057a0adc19b9037006602ec2a18e01068e3c4c6de85d91da6063a2a1d3d510564cc2175c66104c908de330806505d608dc2d79245230a16fc75991ed0b3212340739329245612cc17c82b725410b9622c9036846f019417580511efa099492291850b7e3acc2b78ed90e2e0b9424a882f046d0996028835c8113328c70e80750f32198423088e70d3224e43f692110b2a161423e808904ca1f7c442914d0276150c31684db07ba126c317862b08e2401a317c62f1a710226473921108fa1fb42ba84db0e5e022434c843f0aa218bc8e988231f0e38e468640898fda1614908862d0cc2022486093568e5f1a6430d84db245a46bc429882304923db48a6863902761d0c2a18dfc81131fb42ba804d02c202e4044824910a648b45f284550e5d203620e880c91cf24e48318db691cb123484748d98d864c7c61f859104ce0054972935b25dd235e82a88e6821f043c6dc48d38586197a087c10f12761e62396ce71045235da087c10f1b3511066da8235846a1102394c0671b6d08d635e845b202616f425784ab1eb21a1c4b88765046a3fb430844418d7a1cb2087ce1d021e235c2a888d3088242bc3dc92111f0e1ca246bc10f0c5e32cc46b8413194d235e32d88d5883a32ba469ccb308c2019c658410f9a26043c3cc465b8fda161490880752026196c42d81e8821f10746dc8db520262044908810f08de3d6454e47cd897a1f32399c7330861234634d8fd104fa215c3fb8fbc8e371a6c38d48cb89a64d6221ec43d1cdd231e1288d9491870b5c0ac80cc91773a8c86a48b7a0ae223407648ad9d924162453c73d1ba9228e890823090a32e742a087970f1224ac5bf83a5173d0dbe0ad873d20060dbc3d8842510a10d6e202903706b5227e2098e3a9117104c72148838082271a43fcec9055921c608a8cd090c3045466f455987961562262c16b099a3e04862920b24ad050622484c502821f547cb40938f72024a23bc47508ee04da3e5c4490f950fee24883fa904f10747384825871604c23e5c03710fd1e662098da08f030454663476b849e4f620efc2270af2077a3b4c41318f11ce62098cc68e5b3d641d147178ffe4a34079470d96ce0a7c5bf43fb87f646342c68fe5009a01d40b78ed9208e22ea383c18d10c11bae0a78a348db718345c886168d730bfc9e046b5806e465a358c11523e91ab67cc92808d0338ac2bc8d6a8cef060c7cb465d8926122c2e9465b8b7a115c60090128c7b1fb490891850b0a183e1ee81e88c0f116403284070b763ca40268d088be7304c98f845926a117a69d39193263d17965938b550f162d5a2eec59b0cad0c161828bad17bd175e22590ae8b87050c1eb87cb206916760aa91491d8e243a2c5d2651e42461a2c1d18b07663efa2afd3c90ed61cb42184559822a49820e8c27b03a1153e2098d988a934c647bd44e3916a061a102c7410409136651e806b1659132e5938ae916b112a6767818685371bdc14d817889432e743bf8b7e8887188c2e64231a68608c422187970f0a308a221c23126862fcc3be8bee83b72b440ed8aae887310d426584c9237e195a217c1e7030d04d681f8134882f0d6419b8079086107ce0f983952192061a1a4d28506911026215938c87d3130439c4311886a240a185c30b062107de2e781f6822f1bac08b41e79d9e079a187c78d061d0c163c7830487a7095c49443cd8b2622da1b2c45d10e105261b28148877f4fe403342eb80f20baa184c6f506110ef62c193d2873b175c22143818ace2a1a08bc1170c790d9e0b8906a86bf09448f5435785f61da21a7c07126550d1638588ca832f01e40cb42d3885a1a0214dc8b51d6a08ec0fe420582be409206dc31f0701032e36b86db0eb102ae93b829b1645021636b871280cf249404280670156115c2de92eb0e461ad431089710b26162c0658345040a183c45a86f7210a4f9c37040cb8d6a115c31085bd06ad02ae03386b50c4202142c986568153140c55b920480cf02a403380850b16115c31080ab1ec63f6a055c08500ce02a431080ab1e7a02ba055c0850b1616747f2905d0a4e02aa054c0670196250c05440ab80ea02aa048cc09073a302a033c56300ce0214048826d0b16188406d86590cba1d3c3a486e108ae12ac26785371fde14d400f82d281b7036c03380850c0e02b2170c4cf145107fe18f891a83cf3c4c5e181fc83471e341a740db8122019c31080850b1617e481591bf0b3a12ac319801f1eed019e06d8067034601d4056905d154a079a0facfcd0eee1e245ae41e7a61246120d1c0af01b7019c04884570c421ae42fc8ee124cd019e2ac8067010a0244136858b0c4201e482e84d509ae40fc8df871680cf0d7c042809104da) (ReplayFast.packedGroup 6 0xb5c0218003019a0fb40068044834b13340d241cd8fba077a0d2c1690a0d037e03b845901be0d72080d1e51fd20fea015c41d0055037e922835b1da621da06ed3731aea1dac657402b9b6a0cdc0158c52813f06945b2402b842a218c01586070f3100ae08088630f3200ac10a8f29013d00ae015821481130f7424d862b08e210c2015c8630f32019403a8455105a022401586ab053218b4026863d0cb60fd479483f711ca101c2ba85851fda16fc26884b9039a10c401986190e62037c06e914d049209d431d839710ae0f1c3fb82b5044a0b046bc433780f60402178c581236900ae015879885bf134c21841a5a1362df2015c82d01120a640158806820f40f4287402b805636da06dc8e509a208f2015c863005604042308067009a418c1ae402b90c61184033806508b201dc4168089053221f4080804d20c60bc499b903120be09bc16f8735280206947ab8877020e0cfc94e897522163a1c06d9399081600ac255919285bf40c42cf845900ee21f403282de85e304044319063009a11840338459105a022414c937304820bc419b86b31cd24d5436683d911b90cde9b9804d08c2019c03b82990d4636c43f384c726aa43ec8c686cd283e0f642f885e485e3218c0809063105a0224026846100ce019422c8077066e21dc178835a866f418c22c807710fa1184033806505320bc419b835321763b4c9f3435389b6418c22c806700ca46349c49135081612ac8c98608866f4eb43f642f188b201dc43e88e526b90406230882d1efe022204fc09f009a0402176c5bd08ae404c8aa84b285d7045466542e5a30e060c45d429782d2417c14b42cda4e206ea10ac21508c23bca164cc3309023212132c4cd02ca1cea12cc45b095616f47f1421d9a8615ec6854215883202220a7c3d9100628e2093c2291ab1027e3f3804d00ca01dc7b087ed242249148c2858509123acc0f484af00661c94398821d018102266c38089024e053c2a782150826027c6534215842a227c02683530826046c12c816904c2099439c81151ada1bac6fa42159ec2227a0a7c14f042a366a143c85b11ca08f20a7c127013e053a132c2f1091e22220a7c1270112053c6cd889f04ca104c6538413050e4d84720428784b2104c026816f27ee369a132c413194e104c721804d06a61a647b0811b04b205a48f182c90e72045499a8d9284b31ce420993011a51053e09380891b3609646d8814f11aa4404658414f9ec2046c0a7882726c220320a7c04d06a644047c183e51c0206741788cf91aee4c040a782d7108234f212cc2e504ca096416688d50d32016487c894484b301341a98f8307ca3d84178811b04b201341a98d93050e35e467d8169022a1baa12cc7ed0aea0f9402683531f060bc430d869905d6364c64f8cad04b24692175c69900b243e46fe8cf51ae64c04427426585ca39a4655922d235e2084750826485cb24e422a804d00ea3e0c3f692110aea36c41a98fe9098e12248258fed0e4a1cc410e8d93050e0b0412c8d4e8583155442942879a7e33ec9808cb2843b48440b492550cf213945ff802122f5049e6cd81270f32085620e8440824f366c0448e1d024e227c3b482151fd608742098946843b104c91a89231ef61eb441184631c850856445841308c2085472041279c3a02246d88127043a0b04172882705d610f414342eb887e0a1e2aa846100ee1164176803705d61584887813b050e451a175d24507e60bac7688f5705df0bfc93d42ed891e122487d85112096162427a921d0592195a175d2451da60fca172c21d1a050b0610e845900ee131c82588270c4643ec1609185098e0b92160c45900ee131c825806505823d5c15b9365081612ac4158d0e85cb12ac29185110e9a140a10ec0770be63d846458e75006e33e40a6821c824f049c6dc42dfa62607242d393e6859b10747394287883a1a7c73942659f1236ea11ec3631ffa1254356910a846f1b5c78e41a5a8023e7a09bc7ff0966135409940898112361a087c39505ea0bba05dc183034902266cd810f0112027c6cd810f01121e6409b80ba831f1cc4399413788c2022410a85510f3202240c782370236198426d823d182e05dc09b817f059a23648c2819d0a4627a209bc4db08b201dc23082c11eae0a1c15b8136847b11843cc8089031e116403280770cc2136c0ca922b05823d5c1438137826e36da11bc461011208543cc8089031e116403b8db710fa4f5424693a8831f118404482150f320224330823d023636dc26d88d904ca305c0bb82371eae0af40c7426591b21984132817f0599099622c82c11eae099436f91352489099608692ee847b4614028806500ee1ffc01982651e523acc92241eb868e193417940bb8176049e2308214821b166c46b40bb89b602ec09381eb02fe0b340868c8b19f2069469e410da30a043492285bf263e1b0c168846f047a427c25942cd883a33dc6448551022a3c8a11bc45900ca01dc3308461245a156c04c8a8b059a068417d83c31586199c11b8aba859b0bfc086840b046f171c99f88ee83d7049c08d84db02fa152c22c806500ee0b047ab9323050e0af415b8337059a461494982d11c0208dc1a384af05da31040f583e285a34c7c2c890c30c2d0b3608d84db02fa152c3308461031e209c09bd3af0ac621f43b6853a824f046c26d817d0a96116409b9185024e))))) (q (q (q (ReplayFast.packedGroup 6 0x11ac46d85dd06a9196e13391228c873d14228805100520fdc31488f3210518f635d84510b7a100c343915520650cae22885bd0656204231ccf45003e157226ac07909aa17c2317c73d0d4a18e2307d3a30d7e029a304c079099a10c22eecf610ab916a628386210a9e0e4432b447780ce1144283862108ee247c136912286ab11c41aa45838dfe159c2d444f98c42019c22880750862141c27c80872245074e033862103a6029a1a4c1a913b60d2452e456580ce11442838621263e225c88f447794d62314890446194d61dbc20482fb1e2110ee9d186c5014d0436028844d270e0fdc246810c84d7133403c8431017e09aa1aad1930bba126a044d38901110d2608881b903650d0e5548469155d05be95f86808203114408040eb82de058407590e682cb11f49c340e781ce05920d9c9f715ee06cc530433580f24f2a15ccf53127e04e211ec6ff00ea129c313885b098e08f43ab42b79faa4e8421e42898aae131c43291d8850f0f4439e883684bf1144797921084b311441769013017a11dc96f8136847b05cc8f290a90a1108e611c942282cb114403c84cd02ca02e47c09099218a10ec19a920b1f8e03bc9e79262847311449ed40e78aae114403c82b681b74f943a5401f9022007c00a8021202612bc2de86bf018a09643448289057215943878614805301441fb939507e9009e22888e5047208f4455825f05ce039c14380db0eca04ec014802711be160c29f4133847204cc4b380e6856f216c26680791f8e4d9a073d38708a21afc073846a84734e1c028848d08c20fda0fdc23920c1039e246834300a208f47cc88f30d1a0ae415b8287005207ec8e180e706921d6c1aa44618e0a114435f846b046a403c7cc85670d0e118429084028c0f226431f4473803211ca214d389218104ce1a19387057e123411e402d82fe00b2058c0b1026604e421486fc878b05fc1e245f39d8e479a1acc4db02aa22ca075c0b902c2012407588b722fa482c1ac45e588d22b02129c69b04fa094c7de87f11eda4b422ecc253141d065e227819685bf113c16f45c38526287a1acc161017204cc1ac92508b631b1c11c91c7116a2d322d7c07b02aa455a239c3f707ea16142ca849b08e64ad22d3c14d0d1d166e0a9825d0e7e3dca1f8c5cf07e24e248618e8722a5135e5228469149d09d61fa827507ed135626a84d7237e44422cccffd1fb1160e76d91c28b0341f47ce457b8afa4b02220c0730f7243da132cf2904ca1102168d3a705a1034e12b80d281d7058407542bd857a160a2b7c4c30b850f962a683e4857f1b7415f4409886a102214bcb6d052d156e47480668aab22fc03340d181a24baa2a8cadd00cd153e75f8066896312c403345078d6e019a0abc1571295034e01f80d2892b123ca0a40eb80f203aa1dec3bd1d6d118e30d8c5887cb1a843cd431588ba0c521b0c05306c10d8e25c875486871b6436a849506c50b1e7998ecf13850996794805301c20fd47ec84ab0b42126a020c041267109867a48eb683c3186c12d86971df1074e363931f203a40241ee8267203d073612b8af10f661ebc3f087c7113a3bec0f081cc82b31cdc93f400382b22bc43e48002839b010446140d188a2019a059cc53042a02cc0b484cd01a208540528d4f1b0e0bac015410b8796092c15640b3842a02cc0858d4e824b4fbc6db410b81ba09f48868249044a402c3df87f507a20ab206ec0a51b0d02ce10a810b01ba05cc0528ccb039a345c059813d2162204c23e8fd51bad0376052812519b203746684125824a073608a802a824b345c6c981d30f86175a085cd071986060c2eb8115016642c409e87b90f7a204c23e87c50f9e1f646b982c7024a06ec7ea83431ac50346886810b107e43142ab867906fa3f22015c03b00b208943d140018002328c6da80d100564794052841b1b8637bc805822d04fa1a741e587ee82df042c227826481a300ac4f940ad9f824352015d1e50cc2034401580a5039a02b413e900b0f7e1fd40b78dff266e1c6c738416fa3ca37dc99b934d1ca502b60528dd8805700ac13080ac805705a40b7802a81a3479433080d1053202b40e6869d04fa402c11687bf0fea0acc20a83cb1be9034633080d1014a073428340d1819a09840b4816f08c5000665183e51b6a000420d8d9a80031984026800126aa02b40e680d11aea37646ff80dd84fa089480583cb04963fd2068d35501a2141c8eb8415049637d2068c4151ad9000633080ad039a00046ec80dd1ce1000606885070002150e20a8e408a0f10546e540d18cc235646bb85b101a1118e1fd930107c50f960528214805700ac98083e488c311342039383002a0fd222ac3d10fdd11062268fd900a603841fa858d08de12cc21fc2ff0b8e4552113c6c72745002613e89d3216619aa000c2270d3a093c004800110790026113827d0d3a093c004443d8aae19e220ecc6d082231e220ccadf11722b9a015c02b19e1105e0158e5e882700ac73043fb805633ba1f2c02b1a690f8e0158d1086bb00ac6d6435b805636ba1a9c02b1c6d0cde0158d4c858300ac65441cd889a01d43f6804d01c20fd481b84890a5e12cc16093a30c861b22004c83d055e00240e687f085831154263843084eb4e243074215805636a20efc02b1cb103360158dcc815700ac641409f8156027a022c18320d900360c687da8007) (q (ReplayFast.packedGroup 6 0x344c50189ff0c1202340d240c5818a0854629804300ea040442d80dd00a60fd42cc847d091a04dc665410181ba36cc38386851b26503c6654027804e04ca062c0430c5a03140808c531b6201d4794845b00a6131c7d48fa3047a0fe2080c215018a155c6d840c5808608540628c53020236c2062c215040a010c228805307ee0fd42c6810318a6031473181c119e5040e62e8dd5018b01d424a408d8c4e4e12034c11500930f444b440439b360036034872905da01240068147018a0234292807b0116029c8fb91410f621f64021914f0836141c69d84c30306154c81281030e6e196c6c9408d8b7a02320a3c00d009201ec03487290283022c307400d80d2012400680e705da022c0a0884523ee20548a084490f563a848ac827b1fe21a620a0c2ed0c4201a4394807920ba18f434c850705da115c0a3914e81cf39b43e58e66801b0bb403487290092022c006836f01a2188428383a3081a1eac75080e713961a62073cf891a71034673689cb1a7903160348db6811b03140684069803e0854024807b0c5a0bb4006808b0d76029c31c80e727463d1411c88450a8204ec0b891411b261ec43ec892e80930a1c10a8423084a007c006804905320bb404586bb102216f47a2832b004201a480985410c52189c0a080c509561a2413d828f22fa1b8482b813b1a260f44046414181160bb47a28541001a08e4422816d1a2636cc0a08d92884b0034176801f02c23d1411c90130a464422211c4a3050d104e1028d86881b461c8a091611a7a054c124850706ce34721fdc05f088a39b40178e6686df01e422880e7099a18842184353a30e344a075c04901d50a1e1438d8685db3684164c4111b350a1e10a8205814a314a0a3c3df028d07ee2838e1e833f3ed4212862e82d30b842a74147a112206475092c90c3214620a1c73d0aa63ffa071c6a923bd03262dc903e801b00346cd4067822a0164143868e801b038c064800d028e149465c803d0a0e019c8328183230e4e8c40a87b119e6154c20f87d9204a0814480873719b205a466840e3819200340a38525197218840338451186601d4352843119e612ec0cf8cd101c6339c31e841b19ed038e0a18183088a1f5448040c9801a051c0fd8525028a01ec03384510a0e188408d93a3093205dc17680e3117a220406488b083f700340a3852500ce114431082c903f601d4176c43100ce188420d841109621504176863d1a7615bc73242ed9c7615bc69442c98a0e4e8c0334147999600340a382ed0932016403384510c42046c4608e63022a0b24240889508610bb60a38059001a019c22886210c1205148a087ab1d423a7c045884520e6108c69c416984ce505a0a3c059001a019c2288621028e05a403a84310593019c3108411057218f41768698857338f43428e3a833f029403341478116003403384510c421824422819f0236141c0a383e3120a0f6408a880313e9051e03384510c42182428392331b260294643814718790a1e2a084b083f714946428919187905a664382c9212e3212006c00d1b35021e20d84111ca500366db8ccb001a007e20d8db4801b007c00691430f6220e40ad86c2801b021c00686bb274636c2043c01f00f6219a00fc2150d76007c006845b0116021c20881690b7a20447a280c50806008403485410a361a2415c856f1a2505a62408dcb026f04540a88286810f0854006801f0116046c35d84111b4216f440880c500d24e8c3448dd5051e045435483d1076628e200fc00d042a029400f841c801b332c0b48137010e00340fd8ffb0aee39aa0fdc41b1ced00360438137001a0dbc24081fb06a6375a0fdcffb0aea120402392cf03f635ca1b7c13702d2398a143c553050d021e0b4800d026e1bac73184810932375c643811b022a054485889e71a72059c04385d91bf904de0b4813705db1a148a7413782d2003434281371f121ee43e78f3f1a6d04de20886bb08a211ac2a08059011638ec08a85bd10220bb4809868f22aa008423a813b218e04da1aec41118f50d4e12a836e801b0fec1ae816908220d4c00690130f82077a1a9c41b081a104c22b86b6801b0d4c08a800c82d305a4665425980f60f8a0b4c51702d2160412c8699883639aa12cc059011604540a68f37259e1eac3d88f451d423a7c3ec85411ff2070c69c83cf04b205ac6c9458194b605a228bc3fb02d20164460835c82d3332c0b4841b0a2e0704735451782d2085420884a305321aec08d81c11c7a1a6408a91e50d52053a251c29907c7022c05341c1822a06347c4907b038105a620883e30dfa128c6eb8c5d1b96022c7c487b908361f3c6ec8f3f1a2e05a412c44a38dd6029422486bf08a2022c63c8115031a3e243dc841b0f9e11ac6448f3f0a8230f42c0813b04b10f8e066835d015611241ef924d0d7a45a440890130ac20e8c251854d227e186428b83e28dfb33440528c328dd702946434519889206342a384bd0a3243aa366c8c11b651b0e24090d08d3705f42a583d9155d1a6635d869927461a6a1b7c6a906dd1ade61d88348d67019c22885070c42164453588c504111ab6380888c8d57019c22885070c424f3434346a580ea129a351c6d9258d1a7e2348b3c8d3b3ccc76783f28d370bb436c90148d33119c2de86bb20c23ac43064681a2164e1a33cd3a703a519ae310845100ea412c026850707ea) (ReplayFast.packedGroup 6 0x366a016c02d0026366a016cdb3002e3d840128215021a17b2012c0370049004e0098db2804b36c40a58d128027004c0028db1006e0164225802e802736cc0018ccb000a004c225827d10ea093414c82e51a26480c04584c51a9d004e0c68013002f000c6654013800a112c40a81531b2608542a4824900260d9c36286c123f9004e22588150276022c208801301a239049f9844d0179004e330808f0f721eb42a4825b1a9e022c2628352800b039c6dc4003829a097c0018017003e366a001c025000a0854009808b00f6029c2d894190a821b0408a80171b36353c6d880030b3a099c6c94025800a0854045807b087636ca002c07b0116029c10a8013089a1b1c23582150d8e001408a8059007e3cdc3d787a700da08843d888390fb21eac7508017029a15040128249005a070c0e88f5e805b107c2258e6f1c424e8c1eb8e68804b150408a814d01021ec43ec81bd038606240c58005029a02043d88839042a1b1c00b80251cde388473a93a30d8639a2012c11500b200fc0a680810f5e1e9c036830d0f563a843d98855042a1b1c2e7844b1ebe09fc6d993a3004a005c6cd8db70af636c200bc01700b21b3200bc059042a00140a6807b0116005c21d93a3014e0b3c3638db51b7236dc22582bb0d2a011440a8d931a9e00b4689401780f6022c0538013000a030c10a8265029a01ec02e85cf01c21a7413a84ab095e005400b80e5017603740a283f3271210a474382df02b705dc2f341458b5a159c7688ac721520bec16f876d02ee179206ec5cf01c212ac00a84af01ca005c132844d07e211ac1f9851b158e4ec205dc5cf01c212ac13a8015095e039400b844d0d8a20ac1f883f280bb0854009844d1b6a1b1c02e8c3f0b22005420284ab05a217a4469405d80260014061821504ca36e46db8db10082353a002c04300260854073805d0b9e1a7403d80dd011a11340618005028a06747338d770176154c0298fd91a7a25a413a85a1086e0afc1e384030eaa19bc33e8186828b039c03d8215008603747f585251ae202ec683405d81ce01ec10a801300860374061808b028a01742928e65017634ea0a2c043011a022c7388235014d00160e7805900f6085402180dd011a00fc0618229000a05140ce8e6703ba1e9488141458086004c10a80e70b9e1a7403d80dd08ce030c04585070a4a05140bb80a7189e364c773824305860b2c2fc8319242d039e03d821501ba023407381418aba12c2002c00515e10376045860f01ba029a069c0431b7102d6328846a816302c452685ef140902c62f585f713fd01c60358b5880bb15940e9401380b21b3402e80130896198412c814d042a00fc03d808b089e131c2ab8059022a01149d1843b0d261b1c02f861b1e6e20543d987af02fe21743d391d90a6e01b43af90c9021219a409c85e31a75017e2a18e7080bb36c4058850d0026112c12c8299029a00fc88187ab0f5e1ed475088170f4e1f1c02e8da100be3a9c13f8281082a04540368071097e130405a8ac5060e20243cf88330fd2129411783ff05b24cba05ac4c1097e045424184dd12d20c3440488330da612942d983fe80e30a0413f844b00be0f84038881f0c3e187433183ff016a11fc2418eac816b00fc56280cf02b60c1c05a86ef100102c6009803f0162050488187ab1c7a2064750844b01a5050671d80b18026017c05888c11cc502c601f805f089600bc6d940678c36097475c401385da00fc0a080130162111402f80671cd200bc7374067829a00fc03d808b011a0fec0338679082a39aa058c01302820ae2009c14105da09640098e43011a390471d8525017634a2009c013011a030c03d808b0162074c6db40b1811a00fc8378d130a4a10547384013807e39a411e91030f561ebc3d387c71d423a9c13d803f029a111402f906d02fe134c1f0821500e204540368415044239cc3638f291af2073400980b11c0505061768259029a085403d8257050a050420a93a30d8e39ca142c0c30236131c7218115011a39049d590f10a4a05d4440425784b2053406e82571ca2097e224818d1029095e06e805f118239ba11ece69017634fa11cc08d1b6d034e2a384bd031a1f3433290ea808b053401f8044800b1ebc3e387b30fc208a412b82d701a63bec002420586b606960468728811f3e74047844b1cdd067e0468db8824f08b4093415b82b628ca0b6d18f082d051e12891a6820746ec8e5410180ee22ba06ec10101ba040c8788d9302a604cc04081378f563a847c48db28267095c6a74103811a010c7368d7700b200dc83987bb0f4e040c738822900da3d840ce4103811a016439480431e8a3d842a0819d0b4e33e2080c08d040a1ca206ec08d0086419c6db40c589de4842046c08d01ba353c88d87b110721ecc42a825b018a36c4021821502aa04046da8579033d04060aa8f450a821cf48688efb1ffd0376046807b07c6010c10a8f29011a01ec31686bf018a36c46da87cb220a01646d987af0f4e037401385a481bb00dc7948db50236332c08a806d0bee17d41638a4e818b023410a807b0116016401b80c50c1e36ca062c04308920634460906d199604fc1428d12811b031410a8c531a9e02340528d87049e08946c38db1008601341fb8575202d02366a78075008611440528d8704be08947a282411b6a1a9c2bc8f610086046c6659301022a))) (q (q (ReplayFast.packedGroup 6 0x3b1c7ad40bb88ee153a05cc6570bf6061a059c215015b114c002400d88ba113c00640a780ca014c06f8fd8814b117443e409391520cfc1dd809c80130024529408f96b22d543b98b56811b0854045c0a10009021e5968777165501d61e88f1e80b31c041b1404d8a0e445a025c16301dd011e1279016808720ec918402d80ee1f9200bc52322f500060008282801f2fa41f68bd0801b0004160400b80720032004ca510ee6293a002c0011945000e005843080030014007800303be01340078005000600040468e69001237ec02c900b27de1eec6b887a7281e47349a48cf3027634dc01c811503064c04858806d015a38641f682a5005900260018001011a00141298e688007022c0018017001e002405991e50002094c6c94017833e000600b80470002073c001808b016636e200bc017096236da00bc0471b6e003c03a801708ca012c0218621018a412a025c047011600040e78003002e02cc2ab8541001e02946db8ddd1cde3e240e087bd19f61f645b682971a2619dc70140479b6e003c00b80470cd6010a023c04b008d01360528dd48097005c0078001000a02946ea822504fa402c3508454808f00147344045810e38ba015cc73082231f200bc001000a077c0d2835b0116073c00180b28003085400b800f1b6e00040028db08003417c137804b014a479488691e309f200ac00086c10b26466427f902f08d500ae7018cfb1a7e217c6ee40018116000200bc003188600ac6bb8075000a35c4289801680570cdc0018c43014a00ac0228d731ab23d840e08cc2808b00146b8402b8086005a012c7610a9a2f8200bc0050006022c6b880b31af1004e1b184b925f9003608a80ce801712140398534800b00146dc800f001601d426d8043047218842838b6d001a216c86e918d203e195a006c2390086002c2ee84b08017002c0468db7001e002c021804d042a114403a84db0c42141c218835507e9002e6dc8005800a00266c38215014a003a002c009000a04946a74009801209f4007900b005608943df81150fea042c6658b6d1b2500266a78005808a344c0078215014a361c0078215014a0014a078009008600340078215001609f4225800904de366c20d80171b6a18648d0400b8012034a002c00909b612640218045001e0854052808b0236002c0028d231972345c72d811504fa170a002c0590016112c0048d1f000a337a005c009008601140128cfb123234fa004c045001e011c7f580090cc2023400993011a79002626d8215001e01140238feb1e520294132805f011e002c69d8d290012345a047c00f19f64c0469f407d8dba134403986370a6901ce268872b0861017636f862b0da1011e7f5800f042a503c0528046808b0174022800f1b3601cc046855b1b6d01ce10a8f291b6a136c13285a480cf045467b405d842a003c9a480a502c2417c023cdb7011a0032022c215001e022c1f58045000900366db8db91b2623446c3400587d6136c24c800d001e0854052808b1b720a4c6658d87023609f40024045a69202940cb80ea80832d642348b40805b42e480540278d42496a007c00318a5002e013800b0896003c013c4c30c36112c220834f000e1f4c8d44017802e002c007c00f0fa1005e0c180730125001608a8481143d000e10a8003199600b46898017000a00dc02c844f004e112c26980b902aa441483687b30f6205fc40787d910723fdc90f8d93065a0b148be81570e821b9c1e7813308fa0da40278fc2805b005c0918037004e019c95b40179b62005c002807b011610ea00bc005005a010400b84171bb6155c0228e1f083605b43638e70808b005c01680031061005e10a8017004e186c0168005008a3fcc248857521263f542f087370276364c12e8954808b009c2258045030604fc40a40459b3600140168215002e1044022813b02a63f5421e8d9308fa122c6898da10e96011c94183350ae2353c1be85692035011610a8017008200b4013844b000a20540bf8f811a2e106c1138d3a8083009c225827d1b6e095443a402d842a36c46db8027089644143d58ea11ebe09fc0aa8815031606240bf87af0f4e1ecc407803700b2010400b80051b36017420d84d3243e3fdc1968d93005a1d0c12e836b06da0f240d687a100da1f8c0eb866c8083000c6658005089e010402883f7008a47dc01b802700fa019e3d58ea100bb175c6894045800a00dc013844b0cc202e426993570ad218ac02e87310e7604e409d817f153d010601386610bda01441fb8585000a3ca4227804100f20b7c02e84d3006e1cec315813b0e5601f4751804480bb3e9c3154041806e009c8fb92f900fa1eac75085d71a6e01046834045800a01e416f84d300a2113c013844b0cc23e740bf921f0a7e46e42978f5507e9009e002800300f608146dc808d0086096435f80450026016401b8f611cce009c0aa91051c821eac222906f1d4241b47af8d3d02fe09ec03c84d3243e3fdc321885b1e060ce41ab8688808b36e40028205008a022c03d860e808b36c46dc8043096215040028525000600dc88187b11072332c689816524b900fe882802f9e422402016c25d2696019a012c0431c41004e67d808d19f1001600281371ef500166d98013002e221c0098d9b000a00b400b803700b200940178db71d7a09746c988ab1b0d00be9628db6805b004c00b802d274e) (ReplayFast.packedGroup 6 0x3d147ec83f70482014408d8293016236d214bc22d1b690a4e6da84150f010a3e374815506a10a2e8a98db4851327ac4f6863113dd0a1e1f9800502b6114c2ae80771e5d056e0028001003a056c2ab83f3050e3ca41fb86bb0fda014408d8c1702ee332c144911700fa09dc6c6811513bd0a2600290e92326133c2934287800a02840ad80011d2a01f41f98f330aae305c0bb8db50bce0a167ec82408507153c28386210712195a140cb0316161e24584415b80fa01dc7a280010fda3f641fb83f3048201447998fa91b6a305c0ad427f869a253c1d4427da1be3e7a13ac00501324e72137c28b04de1e243be879717f109be13787850f22309a137cbf50eee2fda0c8c07d219e06420cfc19f209a01ac50d419f80fa01ac0cf426780d6284c50e877714350996532806b13bd04be03b818f025e4b74370425f80fa09da12ed0cf1de1092e116808b0496051c12887d70f65092e03e841b045a173c1e5834118da3fac6218241049609cc5804259800a01dc2298557098e000a113c13f044d095e72584111c51094e1a28acf23922b420eac1d5000908f617c908a83d312f435a41bd800a134c0ca90c9037a0a520d5d23b0009068e18981a303561e443c48bee8357068c5f887971841010e01b8042818f0c140634191800a0be417e81910755054e70381531921012e171804a82df35d495f8c6902de06ac12d80bc838329e456581d7153106ae0aa8c72831b0dd441241678ba236d209cc59f0b22090207ecd69257e4c346be40e584ee363453240cf9492291c3bc8a3680cf06241ca4057811600e40028001009201f41fb83f31eaa005486788768073000403e806700ae00142698195027211cc01c4057800a065492280671eae16fc1dc4039800200e4024c00509a605140ca845d0a7e03748649238807300140248067007201f400084d3032a042409c90c9111e1504877805680cf001403280eb2489012603b80050002134c22e8049047211a444790f3031a43240e084b48093001401c8b8900fa150402b841100924b340338dca8093001403e854100ae117403284050a420122033d1050f621f640aa82eb255d015e66f8e1900d2370a024c00500ee12648ca811b000201f422e805726d60fb417580491cd2036435081ab149621f47a4405782360bac000807d147e290402b8e690d42375202bc78312d100e603e80010932046c4668c8d18ba0d4420e82390d4228fa000c00500fa149410a80cf000200e40ca84d3051a11740a280dd021204e41628ff7263a059c07e811b06f6039411e86730c4e007403382591b1a015c7948257083903f608a8871033a03f41a8406780ee001426980010a1e223c10a8195051a117401c814501ba042409c82c51fee046c98e837b02ce039411e867f0ce6189c00e852500fa43bc02b842f04820434033825880af363456b80531fb207a41fa4039800a49140028065102203aa000c005032a117404e8021263a08540508061002a48f47ab80cf0a4a0394000817d058a05b4781875b06ca45f42348f5509c603c2000c00508ba48f40ca809d00424c74072813b042a028402b8023002a149403e84d31fee0ccc1bd811b07560c0c12990f30a8200046c691db03ce4a5c110825d18560d4401c806d0f521f6494f8c5c84bb00dc421887104aa0672000c005042a134c0a2819508ba14fc33e90f308d248f404e8021263a039405080cf0a4a198403e800502363d5c00083511422285c50a8a07141a0ff41518c5a8003046c000811510e2067407ed2ad19e500065088a1713e228545038a0d01fa0834151800084a700140ca845d09a648f419983ab042a3fdc08d809d00424c741bf837b028a189c07280a100c2018c01180151eae033c292807d1eaa094c447846907ea1a242e491db1b1a107412b886104b3285c50d878f1419095e966841122ce4ab46e5425380ee001426982150a4210cc5c44243942627c40d88a0c819f01dc00284d3032a11742ab91d9094e43cc423850f0c4e48f4067810a847b0dfc81c423980ee001403284d310ee11a42d193a5111d08d63a981b78d82103a0dac00500ee117426385570e9612ac00141b3800a01dc2ab845d098e0adc001407780ee001206cc2551099035e06b80d90a0906a61a481a9036606d40db89f4845f04dc32b4229880e170424a42278b0e408a102c1870f6e08220efc5052496142a059c0b3223d07762be864083a70f1c13d82a3053e027c2348b0683a31aa492741cd8daa4bf20e0c195112506f609c8021242506b63548f74834b01dc8d89245230a44dc3378f570a5a168a0cfca3713d2135c52483d90716065e3b98a46831b0be417e82ff07aa1c7a0c5c2f7063e3f7a0c4c18f067d060e3a0825102ad05b60ca888f1e06232a0b2c46917c101e603c82de82c30f640bd8aa882af154c0aa85f309d1052e25c8ec4828b01dc2298430826f18842214133842a049600280a118a5028e00282150146361a086c5cf08d226bc46440eb80ee0b7c9b2887680fb0854051800480bb113c263800300fa0174075410b9faa11bc86640eb896a0a2417e876c81cf1bdc3aa40e587620dcc1624087810e1e443c28b5e81bf391420a8e7681bb114c03b843505a601cc29f40d388a601dc7a7850281a32e2400240cf82d60b12064c5250e9e032435540c588a601dc2af40bda3ce)) (q (ReplayFast.packedGroup 6 0x12161c0770a1d0b067cd8004857f21e400242bb80ee12e215cd11300090a9603b849e853f01dc219419383260012149c07d1bd90a4603e86c8815f01f4057428f9d1e001204ec09d0009025e04b800480c7018c002406180c20012146c45f00090a1603e8c6284fb01f46f1427980fa376a13bc07d1bd109ce03e8dc284cf01f462f425d80fa334a12dc0770861096603e86ca849f01f4148424580fa3462120c07d1a2d08fe1468004845301f41ec41e180fa0f6a0cfc07d04f1066e03e8272819b01f4066419980fa09120cbc07d047d065603e824082b701f46ad414380fa357a019c077006504b60ca8004824f066c002410b8332001204ac0950009026604c80048137026c00240e380fa3182044c4590009019603280048077022c794808918860224045803b1ec2321201dc0e301120064112824f000615d4045835103a200ec3f887f30fba3cc2071c0890116000c2c88c8a8113000c2c8808901c63d8473340e38112000c2c88f291aee000c2c8819d006e00642ba8225049a3dec058c7b324d21eba044c0191e52000c2ba8f8f0f661ec43fa87d901123d142a080b102161c241e880e2821747d466180e1829a4a7a06ac6e923ea35c2058cf611b6102260018575003203640448f611cd1022600c80030aea036479482eb23ea35e2014c07d1ba9006603e80030b22376c00c80890116000c7948575006a3d142ae8077000a01f479480030aea022c0448019006a1654229859106c6007401482771b1a21c408d88a7143500d603e8d5f18ca379412d81550285006603e808900324e8c35d8ddc8033001403e8077011202c47b0808b000616542c28f290aea114c00c8d5f18ca37ac66b825b22363f942a6814d022a1ecc3d8843110aa1f6430c86070c750066002807d00ee02c404580030b2216542c28f290aea114c43c8fe5092a10c41fa86191f3209dc6c68019006a317403f847b0f6612dc42a82f905fa2a9431f871504121cdc5c14089811202c603e80030b22376a044c07d0116317403e86970c36000c2ba8f290b22022c04480a11ec202c43d988551a8e18ea058c07d22363cdc66040a180fa317c6f181e11ab5022603e80030b2215d4209803722061ecc42a92c11bb5015e0029185006e000c2ba86a700fe1ecc765885504f643647ab8619092e0512001c12500060fdc0288cca8007022402b80c3022a01f408d80031b6a056c7ec83f304824e244ff80b10baa430c50080e10b8902260448ff31995022603e80570006053408a8285000a01dc7f9811b000636d40ad845313fe27741f984f7016217542188eeb26a6280202bc07d000636d47ec8126800701dc002807d1e520fdc00a845300ae0274028811b006a00641f980a102b6000c2af80890912123c06a81970e6e12e427a84fb0862447c5c486190eae1a4c3a5856d04ee3634309810b127a04b20cbc077000a01f41f983f7002a114c02b809d000602847948019006a01440ad855f011203542478489033e04bc0cb8d8d0d82197a0cfc00500fa0fcc044848f09123ca405082770d824154804412f80ee0014229818f012604bc1dd82c5054a11a4955419780fa2e0c1ec8f2b27d208f206ac07700fa046c45a9279064e0c8c17a823d0c1243ec6c6827701aa4fa427285b709fa2e8c1338087013d035630490fb0c32123c244811b025e0b1415280d502561a4c39b810b025b283450e87851425042e0ce8f7506a10226002845302b6000c1fb805107e6157488f80890215033e067812d14b21e4451e412d8eee1e1451d410b800a01dc001855d17121a4c22983f3223e01640ad855f07ee005402b809d00a2046c0508197021605dc0968744832f157414793bd021f29240cb84d6821701dc002845307e6000c2ae911f00b22e240ad855f0bc9000e00283f7002a114c02b809d00a20fcc050815b033221dc0cd810b07ba4e240bb8c170eda000c2348017054a173417b92791d25000e00280772712114c88f8b8900b2179437d90c30452000a02cc07700b1042e002807d07ee00542298057013a0664028811b07e63ca4050815b04b2155c9d1802d0a623d549af911f0d2616ec30085ff0216363413b813b0a0209bc14083c7033d015e002807702b6114c04c8057021e4764039937c821f001403b845300ae0fcc12e810f04fa11a427792dd054909f6002825d01320fcc4eb845302b63ca4050911f00fa09ec6c68277083236ca087c3f302b63a2415286c108d2043c17b821124f2184a087c00500ee01f4229805707e6123c244809907ee014400c8f290142056c37085d3031e12e45a18277057a043c148425d80fa056c867829e80af015c2ae800500ae0fdc02883f31e52056c229911f04ba022637d808884bb001403e938904ba4614744827d0c25097603e825c80af00141fb805107e64e241ee80991e5202840ad845300ae05dc60b937d05722e2429d85390526430c2f242b9800a01f49c48469054a3a248c290c304fa185a152c6110c1a0c9c93c429388e2442c8c9428796be2d443338b14811301dc044406780ee04ac033422988e23f9424d415b850e3d140ad8f3307e5056e0ad8293000a01dc22984b9050e01941f9822909622dea14fc00507e63bc48c2415b800a01f4143815b052649141f99185171219d47788aa504dd0a6603e82f705f60f6a149c07d050e) (ReplayFast.packedGroup 6 0x6c27f8230803707c40c9831b205e153c3a687470036059c838809c80370d1416c811f067207f407a90451852006c07692fb03910ce610881988637018c8968fb3063206620b3c1f10a9e1964817874d013a04746c9834718524264177933f0332059a08ec11d0479064e817854f07aa08c40f8902f032a44443a3856109fe022c8a98d751b260eec18d83471dea0ce481c90d30326008404e431b91da4c4418d826b183209920f8c215015a000c059808b27460c2c1a784350c46105c27d83670c9a13fc30b86db1a1e0b7c25687ff0a7a257c94281f1060a4e6c077805483e308a411d81f1068e364a0f8cc2903e203b220bc21506164e8c002840d8452061a1a7c0ad069e50740a2440b832e3f7a203cf99028906e6056835303720bec2e44143898e050a202cd430b16325a201c73d0a8a12f41ef84470ec2186c4d6842682d305a419f44018576039a1ffc01f07f7105470643f9a1fa05121fbc08d01560fdc12a80a287ef09e48f880aa831f063c04943b387060ecc896809c83630aa40d8829d15d90fd65da884917dd041608283f38652047a0f7c1ef0bfa06521f8c60304260c9c0cc43eb947601ac59543e1964e1e445ab436d946e01ac5914361970a2e043be8b7c86b7093c04e435986ce19340fe4007898e155c0168003017e50640699093211e001c3268d0e82eb00b42ab8175052612121abc12d11950d1617b82f5049d02ae09280aa866f106c7a28db48623462c18842e9885611820b0c96702c101762ab805c859f195426a42b7a0fe3f7a0d9c0030365074e14e81d28193032419f4013885a004a14bc3e108ed094e2f2825284eb003413a418b8646062a05ec15501790a4e00182b6843b4afc10e4107851a041a139cfcf014504f609e8f94834b0afc0d240b5815a02d2044c089087d001e3248006837b06f47a1425d89ea1ab2125c28d253108b60468aa2843f0a349e342198bc208520e8c089206d0736031821e838b0a3434541b9851a1a420bec28d0d0d050e00685348273003429f4115851a1a32072c00d0a7501ce006807281b3019489440d5825a44c2066c22d014502c603280890815029e1ad80031c41021e045835680fb073487e849c80df0db41ac814d04b901b62ae8230806b014c14981430afa00d202fc435208e415202dd03f03a9014e1398003019901462839122803305f40bd804f1135004617285388017021c10c40078ad22bd2001c1250022000c14b80a28007028c0088db50016000c0568051000e0064382848900a60044001857519f21ac46bb8361014e017a029c589059d0066028800b000615d4029859f00b6481c17590651a9e00dc126801880b7000c03e811b0452016c12593f080b70eac11489fa80a7014400380030aea016c02983f480b735dc3588cf880af04fca1240519ec2002e00180ad0016167c02b830d05be016c0289387091a0d1425986b9066d016e005805b0006167c2ba80d480b7016c01b91030f621f640aa80030016167c0368709255d01b6001859f0b124e1c340847d014a010c6b9405b80ae0b7c186800b000615d4056824d0d623a640e28ccb00a24e1c19b848d0689015e0088db5082a38ec001800b0b3e00dc88187b30fea35b4126938a801736dc12a800b082a015c6d0400b802236d2003c00704aa105402b8ce6800f3e3c3d787c70f4e095401b8011000615d40a681150d6201b4003805b001611f41fa80531aea015c6b6403b9f1e3b240e840198162220a008c1250076006400185911e5200449568d768023000c2c88db7000615d40928019007647d408a824d006e440c3d98011083e21540aa80ad08421a4c2358541229611f49c38cca8023049400c80030b2216542ba80ad00de47d408a8db7199603640089387091a36e425d8f9904b501be7948d4e802300ec0928019049a000c2ba82251d3200448fa8115006e440c3d888390f661fd43d5815500de2014665938708fa139c27581b9202101f603e813881af01f4072407780ee035a062c07705d100160628004831f01dc0c7418980ee0622075c0eb0009040e03e8102834b069400240dd81ba00120b0c07d02c105160a280048127024c00243e780fa3f2a0b6c16d000900b60168004829701dc0a540a7814e0012052c077014a0012069c0d30009017603b805c80e701dc039401380ee004a1f1d31d00090d8e03b836282030404002421780ee085a1f0c0770d650f7603e8f2a87b701f434d435980fa0d621ecc8770009053e03e814e859b0b34002410780ee041a1ebc07d10e10f5603b855e87a701dc32e43cf80fa249a1e5d26b00090f26450800484d309a400243bb80fa0f4a1dcc8ff00090c2e1858004875701f440143a380ee18ca104c07704110c5618a8004872b0f9c002436186c200121bdc07d0fd50dce03e91ca86df223c002436d80fa22ca00ec01d00090da603e8aa486cf01dc2f8436580ee177a1abc07d1b190d5603b83d486a70eac002435180fa3aba1a7c0770b550d3603b86d0835f01f40d7434980fa35421a2c077105503fe03b80fe867f149c002433780ee100219ac07d1b8d0cce9cf8004865743cc002431380ee1452186d24500090c16684800485db4a9400242e5a13e001216fd18500090b6603e90ce85af20bc00242d3a60a0012168d23d00090b3e03b851085973d5c00242c7a426)))) (q (q (q (ReplayFast.packedGroup 6 0x28c00d813b000e05cc05591410f621f643d787c70f661fd40b5817106820f44054825500761aa4112822b04460bac01e841103760b346948181030a339c09e87a11e6a1bd4846400780ae006c09d808d015645043d887d90756007c10a8007016e10440e181bb0a9a05fc0168e6d1c82476415f82cb00e64df2016c0570146006c09d808d015645043d887d9075602dc0e1854d08221ecc3fa8007118e00f435482cd1bea00b471e40b7800e028c04680ab118e02a4035803a8153001c6db401f803e015a03ec0031c3d00b62cd8619005901de2dd830c80bf186c0d6405d827e4b64932401d804200540308d1b023e03b200dc057042a02b400d8609099a001c001801d00ba141419b807c80bb007408d800707ee04cc8b087b10fb200f410a80ad0036182426680030a8211a4208841b1b6a0174284847d00fa0fbc15f857519ce1e04720814d0511017630c800707ee1cdc02e80a3035a038467c405d87ae001c0d6819c803b001c099801b042a000c1ca90991f020074234805d2452432c02f81030ea2206c20d92b11b69017e84c91452195017620d8db5042a025400383f708fa124c24584fb07de15d4097401d80363e041768215072a001c1fb813322c21ecc42a800326ce007423e919d24ae0fbc208833706f60b7c7218d6d215a390200ec21526ce3e0404a80ad0c12133403b857107a5006e10a808b01560854045801b00060074299800707ee00dc04087af0f8e017410a801b0006001c1fb805f0152216466f40a9842a000c691405f842a000c70d405d842a000c7ea847d05aa332a00ec01b042a04cc02e84c70aae06cc149801d0572050c09382a52745017600d8db3000e0fdc01e805f083636d402e841119ce2164694405d857e017202fccf910b234f202ec05d0c36089c689405d9a7e216467d401b842a022c05582150116001c00d825f009e067c17383f700ae45843d987ab00ba106c6da80d30e2e0b7a02ec7f507be085404580070036097c0cf83f70146017402f80b71b69017610a800700ba36dc6dc861b1a2648bc6d9405f9ede013c9f282e7042a02b406d805f01520d9493792bd0b2e03fc10040a9892613bc203405f815a0f4c285405780be085200dc00707ee015c054801b026602043d987f51b6a028c05bc0cd271502a66d0821500060b2202bc057015204cc09f84111a5102a605480a28037006c10a80d3018202da069c30d0b760afc0da843c816f085418685bb0b7e0afc0568065031e006c0018007017e0c141c9839901d20b8c45a81df032e11a495940a9842a02b4032818f00ae006c00383f70116000c05480c1016e0afc16f830d017e16ec1cc874b08ea0fe2060c215015a01940c7801b05ce4f94027839307361d2c38b80d9017d02de003812126e60654582821d027e311a054c0ad005a155c10c83d30ada0c3202bc2150006348c10a808b20b5006e00d82150116015c055401b800e0fdc11483ab14fd001e00d8007042a1b042f6400785be0c3400d82150d8202dc00180ad011a141c060802d098e029400382390c8e19149b2933f015205d416582fb0532019a060c2df061a006c10a86c1016e141c06082cb092e467406940c1a26a0b6482440b788d2006e10a8003016e0b7c0df8193016e0b7c00d8753031608549d180ad023a0f540c388b50006023411a812b023e49e438a80b9219645b436c82fb05de030402a810082570b7c10a80d1015a006c3a982f50e1e0d14095809d00424b5c0c4839709fa13cc23d9055028904ae17a8215274602b400d8753034204ac304864b02cd02e605c8714832702dc16f801b0ea6062c10a93a3015a04741ea818705f20bfc38c8715046a02e60cb82b6816f08549d1818b023a02b405b84b72156018416c809c816f085400d875303164e8c056811d07aa061c08288b5000602341868193046a16ec05c8305016e01520c9cfa526a61c6208ec21500361d4c18583bf0239062e10a93a300360da40c9818b067e0c2c14b84c9039312cc16f418b842a064c9a2829906d24e8c056801b0316019416f80bf1de2481a0c5c2150006006c0df82350316102a0dfcdb508360fea0c9c21505320da49d1801b0ea6195c32f804d086a188c36781e326820b7c2e686db0bb636d205fc369057a384404e40b7803602fc8b6405f8006366a00dc215274602dc114805f00361c6408e40b780be022c056801b05ee0bd410480b708720cfc0a2933f081a0c9c767814f919236d205bc22909520f3a02fc1f10616022c00d913b016e0f3c2c785fb22be1c54186814505f212dc0a780bf00bd02de0f8830b227622d400d8593233210e432b82490c4a064c110823b046607b40f292791f1a04ec07f814f014603442a083ab0452022c056826b067a03c405b8301037e020462941bf8f661ec43fa87d9055a06fc13d83c481ff03fc29e41938036164c32b862303e222d418588a50c22053c02780bf042e03c408282de829f046c1d5822905d6053c51d87751479059e17b8327026e184208ec0ad040a061c1e183c1000a1d9c1658621067e0ba402640f58d5e09ca00dc21501a2059c07a84f1067e13fc3a68215015a05141b382290c46193400d8eb5119e0bdc17a8327058a0474165907482cf03d4278833f09fe0854056814506ce08a432683451f1a006a07ac5570429006e817854f07aa) (ReplayFast.packedGroup 6 0x282034c0072512085404580030452002c03886a90d423a047198c9b1cfa162c0aa80691a8a058c1294071a51208540058071018b11a406280d8818f031c52c878914ad031e3bb877d14a903161b48e8d016e0246035810e80e3001c944800b0aba02dc048400980d6002201cc3b70201005e00380711e1a001c0058071013600e40478299042a005c2ae40b9800e32640178e7a815331d42088c7e805f055401f4017800e022c001809502fe147c00b8145014606fc3548615026e02ac733802f1c3d00e6038800b00d6026c1ee83210132002401c8a23144a1dcc513409b813614a4062407187ba0c8418b800b00e2033403580990152291c5108a2d148a05243b98787142629240898a4281530ed404d8099015229543c9877d14a2296407d835481531e343bb8789149e288c52b8a2f0226052450c4071801603641da809b06d20854001808b00e204b40624071800e05fc0d0853105be028c05591f7007e0462005c00b042900c619183dc803f031c00f400b806202e407f800b00e202a437c901901a6040a054c0b901fe00c400580a9019d03de0038db0819f01c40a2867d0c22028c76a83d1020502a6003800b086a02a4189855c815300c402683f701fe002c03880b90cc2022c05680a9116a033c5f88b7f176a2f8c12f819f0dde075c1839085068200ac16d86830ff20e7c5f540cf809a0fdc330808b015a033c3c88b8f180a2ee412f81d71b0a42143fc802b10961a0c77f8c06819f001c02683f7173e0f9c12f834118361d7c5dd9085073a00ac3418c1e81530f8459d40718cea1aec1868003037d00ae1e480fb0139002e07f803100e211a435d800b019a01ac05180cf065204149bb813d05be02a40038003011600ac1e880f70aa64b4c0a140f7800e2f5c4b48c4880e3001c03880ff017200c433080ad022a007c0be8097013208fc090810502360fcc2ae82c101ee1434051818907a22c9c5f88bf3177e2be411582230e3a0ebc1d0876280e303fc05c8031086a047435d801f00e2001c194810510e604e42ae411d81fe02e40b9801f1daa01c608e812f0ef201c45294173814605cc07f8031015a11a4339866f001601ac9b980cf039a0ca493a835282e700c417a82fd01fe02e438c83f30d760486090801e81ff00c40458323035e03fc1ee918b07620ccc2a88021002a008c0ba8435035605ca0bac3cb0646092c35d8fc50dae06e20b9c00701fe0ec41918369045222d4746927925c603c412f8177073502e605180310d2602e4026833f0c42058478a817d0812147425841618c420afc7d240b98d5236da05ace49010b104471340398542028a018c007007200c423480b505ea0bec17e855d07e61c6409380b900ca0b2c163918b024100e600380b505ea00c493c846905f60bf404580ad010a157445a83f30e2a1c6437c82b7210a45dc01c82c7031e05dc08e83970755021617a80ad057a0ed404e801500464b8a034cd011d0238cc8538c9a806302d417a80ad02c20af41da809d002a008c97180b502c2034417d82bd076e0ed416580ad013a00c4051808b000615fc04286c107ee097c0348171172a2c0c5b28b8d044a0574333873d1b0505c6001812b8aa60572034c08b04be0fdc0518003174e2e4c5858b6917362e5c112866702ba01a49568d828063028c0018fc51e26172c33886f9210a4dcc018812b16662d245a882870baa0fb4718403196722d045978b37162217541f680308257001c7e286f90ce21ddc59a8b5302562d2a0b5c0a300061abc3508e31082239520b0c0b505ea022c05681610d2605ac0634161816a0bd404580ad02c2007c0b5c3d507860f0416392790596008400a800701460bd417e88b507e61c5407886d9096a02ac19581f902ee0d2a0b0c0a307a202d4042830d0006057417e855307e60db20aec00702334b3408c412b89be0fb42ea8e2481a70f44051408585ea0bec2ff80850b8d02d605680ff020204ac06380b50145031e349830f018d02d61e880ff025602b4080801f001601ac0678329027a4ddc0548105044a088c06680b517be2f545f383ed0de2050c2ff80d317d9050e00380030aa6389209ec6050df21c4a05ac007025602b408080ff0016007c03580cf26ee02a408282df019a000c05a8be109be046400784110c0a391a08cc0071b3902d6003812b015a040407f800b00d6033c9bb80a90dda0414194808b0eee2f4c236813d06de004413a818902c20bfc04f8bab177a0d0408c83ad018602d45eb83ed090e21b441440b5816a1814148413d8eee033c9bb80a9020a0b7c09e90ef07da18145eb413d800e022c001813d0ec2095c4b48c76827b001c63889691c4504ae0568101025504be528806b16ad0476234811c825711a407f812b0e2a1c6437c8611025e086c127412f81fe02b41a9881b024104ae194812188d2028c1e8811d89b20fac3ba8103947201ac5934101841201cc3b640ff86460782076c2a7055229b2074d2c504f103861209229199500be0aa802f2281036e2838621074605f42b3854e81b307d40ae40d387fa0bc2060c007280d02de00393bc815302a405b8bfd0ef22fea05bc7850f22300a054cbd1179e1ddc5e44069800e154c6224057800e04ec103403da6d21282016c55300d1007e00f80c70f221e14612401f818e2fcc3bb8bf080370e2c114400780ae)) (q (ReplayFast.packedGroup 6 0xbec107821304220854056808b0016005c00983f7000600140cb80ad0116084c39b825b09760c34055815702b9004e00380130009005e002874f0d82005c3248eb51d25005e05683bd04b61b7c267805a8017097c32686550e921d3c12d8129207e1b8426781d480130c7c14c8196800b0024002831f053208a40f08073032e002c046840f0d8202ba005c02500160014004831f078e0f745d482cb0146088404683f7015e0ad400187f10f5a3db400b80a31f1e118c00f402580160014004831f078e0f740f0807317520b2c051887b0442154404683f7015e0ad400186bb0fe204543d68f6d0c32005c7c7801fa01a007a00bc049220a02a2005c005053208a4004831f07ba065c0f0807317520b2c051887b0d261aa4350840f011a02bc056800300161a2430182dd0096094c1c383b28017395c2088e32800b0854092802501460024110803b007210446d38043015a002c0048005002e040417d82f500e606dc0cb404380720094004822100d2141c02680510c4203440f7804302f901a620880a30076390201cc0a30012088401d80691dde00e4026807c8073002403480a3044200ec0018e1f000b00247778327000a44143d9881d0fea028c017817f044200ec1e88553015a002c03780850cbe092413682ad032e09ec01c408587e23bbc110869308d23da40b291df05662f645eb86e3041a199c2ea85b480df0024193870b0ebe04043ce82fb00e61a4c207819680d3028c0048221007602b4005801700d2040417d82f500e6065c0db807c80d3028c00b8009044200ec00181fb0346387c021c33f009a014428e81ef081100160028025815a00240328025002e019c1e48209008606940d1406787aa0b1c080402587e20c32002c0a30116000c0048221003e00ec024802500d2001400b8213048e07bc1174025800e000c05180090442022c00f803b00920f44056800b00a2095c350806f08d21b040398101002e009477789a101be019c56d407385f60bd40cc406f800e0144045800b0012197c5bf83491dde07ca002c00301460024110808b003e00ec024800b04da065436080b300d2061c306864b028a0c4c204800480d3001c00180a300120884045801f00760124005826d032a1b041e880ad064e3bbc93c8197009a0bec12b81010d422f2c5f183ed1b3900ee12a803a803f001c00f404b81520554024c0070169007e1ae8c6e80170854003800b011605ec4b3801f075600245548ab30f121e345588aaf1dde0fc47b4860b15562ab437d85d5154e050a00fc3ab000e11a4005808b12ce05ec001800915662abc3c3877515622ad41938eef24f222d419d8aa705e637ba005c007003e1574005403985f60d4a016c2fb05ea065a00fc00700120854001808b06ae00048648049002e0c9c1f8909d020a22d438a830d0db2042425a83e305fe00640cb400b800e002c10a808b02d9002e10a800b001202b400f81a304120f5417d82f50d76066200fc01f0c16034200fc3271dae066436a82fb0edd002e004826f122e007a004c009001600b410a803900962d6c3cb8795167e11a45ab404b8f161e3c3c8869f16a900e60058b2916561e1c3c48b2708d22c8a016c2150012002c00b802d015a000c01c83d502020bf417a83c1024e047c16580a307a204ac1b64039834603348fd402d800e026c2b1855d015a000c234852100860c4c06e809d037e018c7ef867d0c29005e137818708d20852004c01700720da40058e8d005a0024047402d801600b4035804b0f0e1dd45ae404b80164f12016c02d14b21dec52a402d8f0e1dd452b4017807200b410a801700160edc056829902020344025831303ee19f430a8db48097019408382ca8087148416f4039814600e410a801708d21a4c01683690532002c02180d91d1a012c048404388d202b400583b7169e044c039937f02020a3c35d8fb107ee4dcc1404039842a11a401680ad002e08a405285070d82028c01c800b01ca0364267937304da46fc56d402d842a002c0219289005a1a4c062404b80d6031a016c04b002e085402180a32512002c15e82cb005a05ac9b9808e805b005c10a80ad008608a401682bd013a008c01092890116002c1368e051f62470c07c838300ae094a025c017042a00b4021829900161b0415e82cb1fbd010e0038215005a022c00180170452002c19f8051009a141c9d984090d9e0dc413682530266055402588f500862694037404b800e01342b3833f0116000c15f858f207e244c20885ae8087001c10a802d067e4ecc00580510d9e094c114826d06e2141c026808b0006005c9b988f5011e26943578c36805b085404580ab000e00b400b806907ee0f1c10a80a30006010c71391610f661fd40258e4905960afc13d8e790d5e0ac2025c0070109010e0038f8f0f661fd4904827b0596000c08c402d80d20854051802d024a00dc1fb807f0f621f643d987f5000602b42a992ad02aa38b42088e4f00ca0afc1dc86af1cfd00b610a808b0156005c0348215078e44143d887d90f661fd42a289690222010c23e8155014600b401b805d255a022c001822907ee028406780fb009648a40b186bb0e5a035a07dcce5082233b2067cd2f0822349a025c2291fee012c18840a18116000c056822900ca0f2c15f83b903c20cd43578405009633fa034c069014501c60ad827d0afa) (ReplayFast.packedGroup 6 0x3416b8303063e0c840098ba517322dcc9818b0c8027004c00e8a0f16ee09fc5c3401d8dca1fe43fd880b10d20ea45058aff16f20334270401395fa2dac5b780cd10d60ea2006c00506ea04ec06a832f02460e1410a8009068206340108333004a0d44181800d002628240d38ae08027004c50781a715c9004e37287f910160ea457181a71415003657581a71439002610a80a3006a000c01c804307a20ad43f887ad0012441401d40098012004c01a8039001a007400287490e9e010c1e882b50fe21eb402280410116315a022c08b0006011463b84110836320401f8c98808b001c8b091051c51010e01c80350012004c045800d0086011462b80418a9a0102022c24d008a354c020c76100810116003854d0aa635ea021c00d000a1cdc022824d008615346c040458116316201cc00d0071010e003824d1b0207a46bf4039800e1a4c2ae80d0806b001c00e801f001a1574059401fa6e6028a00ec007003a0a440358003000a4dec3518009001a007c8a9803505be02242594035800e0a44001800526f6022c39b80a302d64dcc5a280fd02de011200fc007015a1004002401d800e0024009800d000600149bd801d003e00e405683630dee184c03583d1006a17340b882ff0532047c1b64035800e0f44001800526f60074351806505be009405b8e8506d90096056805a803f001c0458053006a007c01282850806038a01cc007000600149bd80ad06c61bdc309806b0d460be417b81c90b99008e003808b02ee305c56c401d800e02b40218004801b001c0048005001a0854001802326f6007401c804388d2100430b4039800e085400280230026022c39b836f0072012c7b880430156399c01b805e8097085404580498aa6001439b80ab255a1ad42618d3c803b001c011806b042a000c002937b0012007417b82910b8e053a011c215003a003400287490e9e008c1b384cf0dc2159c024806500d202c2024c0050046195410a87490c9200341b384cf04c21d3c370856b1d9e012a011c0050e9e008c38882150012007401180050e9e1d2401f800701460854360832906460c7417b8003000a18440b385cd1d6e4ee41e8839101de28ac665403f80925062011c2150012008c36086168047085401f80050e9e007417b800d004601940288645028a0b7c034c52d068a0272028c65920a64cfc25580b08047028c9b98215007e0024009801d05ee00142e5816b004617442658b45160e35d41c281d91635008e00382150012004c00e82f70b96028c9b9803f000a1d3c3a4808b001a11a4322836f069a2ae43708d751cba012c0118345013a3aac0bf838b070a02e453981c10cce299a00ec0051d6a0074045825f007f0014329865500d1007600380030012001400e803f26f60144759861300dd01ae00382370009014675a8004807f001475a801d000a1d243a78023001a004c004803f20aa1b841de856b0396028c82982e526e611a404e918b1d5500fe002834d0c8a1924034401d801a007403082fd05fe042c1ad401d800e022c001800d0012001402886a3007e0e2c1ba83dd2316035404e83f7023e030400e8c1704c900fe0028eb5000e000c002805126f6004c004806f2566184c003846906de022c001811f015647dc1fb806b02fe0b942df80a3007e0572035c24300d62c24776877f161901be148828a80a3001402886450c923ad4034c0090c2e0a2a028c0050e9e1d24006834d028a0ef43708f0f00960194051805100b70f748c5809c80a30014787801300120b7c28d804da6e63aaa025c007000a1d240098009014605ac9b9804b08d23ce42b985cb05323aaa025c00700f2022c002865916aa0e045ac84cb0efa0e2c59d8a75021a3972009c007001200147a18723052a3d740de83a5058e4df417d80650042005401180a3042a022c00986df0dae1d5431181450626011c1de809f11f605ac9b985cb0252193c42881b1164d011e0038003071a0e44329834b182e09740794013800a3d0c10a808b0e46004c12f874f0c9a0d343704013800a0a5417d8f43058e01942e682f5042a028c391937d001a0e94004800b0e9e1b84705834d06ce1914009816b26e62c4c583829d164d004e91280048017001c001800526f644ac1fb83d11602184c9b94009800a00240168294801308540058319064e08840ca80090026028c00287490e9e1b040688049008e012c360808b0b9e314c350910506821ecc3fa83d123be0fd2025ce430822029a023c007000a1d243a786c101a20124001804704ad0126003807705be4f8437040478d82173c1a086a1024a011c12683d107e9011e350800300761ecc3fa924e8077001c8b08d9c8027001c04580030442004c13d803900763dc402186a1055e1fc43d68f6d008e389c8b08c92808f05640024043800e022c7b88003000a1cdc73e8d7f192a38a435481dc8077022c01d80430116000c9568c77189615f402340439936360c1e89105049a21fa01dc08b0d4200ec1e882b30fe21eb48828c8a80771a84002873707a20acc3f88f6d010e49fa01cc007011600d400f8413004b09e407489ce803f001c03880528027001c00286a30012002c19380ad05ee0654009860104620d8c36b85cd05be1bcc165401793521c82009c003061a057404580ab015a001439b83f70026096c25d815680170654002819705fe))) (q (q (ReplayFast.packedGroup 6 0x5415d805901ce00ec234836f0046406c7f081c7064a3b6c0084015800e002410a808b015a000400d912d001a01ac00286a30e4644ac13182c70eda44b416381fd003e005419280211d4a1474161809c802b0c5400a819880433f840108393035204b47484021800e010c0bb84d30585007e0fe912d041e084480d83d90086063c1c9401d8792448200dc215000e002400286ff0eaa1c943938144801b001c004806b000a1a8c000838507120854056800d029644b40fe8ba9013900360038215015a00141c48385001201ac351800107ba0c7c0a581fc801300240028375070a0e2c000826d0e9200342cf8593237e006c19f816908ea0b7c05d401b800e0014327864911c60e9410a80ad028a0d3416784710aba02dc05f8035041500360028009070a000413681ff225a009410a4009800209b4002874f0e9200241e68593042a1b0475b8623007e0a6c36d4009842a0024000826d011a0014056800d0036193c00e8eef1e263c3c16782e11f620d1411e809c803b001c002864f0976002c05180030e6e08c42a0801d045a1ad41e88e7b05c2009c73b401d800e08c42a080050e6e00748ff841b082a0c3463586b51c1d007635780cd0995006e00181bf001a10d4000826d0cb211a4002874f02f20c6c004800b015a074418682df281211d4011819101d612ca006c00104da002400580a3000602b4002874f06ce05140bc86450c460034743830d037d0036000826d0076023400281fd10de41141bc838f00ae03b40ed400b815a00147a1829500ce01cc7d982e106cd0026003800104da00142aa8507067e18842a782e10176079c2ae8269114500060028009042a000c045800100160034283833f0c421d243a7855102fa025c00d801d071a0e4401085b9032a007c53c8a750f0629b2010c00702fa3acc00286e1074611c423c803300aa03bc2ae8f6b15b10076003801b0016002400685070c4205f410a80050e9e000c2a780db0b0617ec036401b800e0024005800d000a1d3c1c480db028100360058009042a00040458005001a1aec12f83f700260e2c0188a81150a1bdc3bd8a828027001c1fb8005051a100401d400d842a001400080a3011606549b9803d001a0e441e88a6c801b001410a808b000206540519373007a0fdc953400b800e002410a80010146022c0018005001a1a0c009937b2256097c00a819526e6035c00d800a802b1a0c33d860c8027085400480a3001a19ec0028891067e1474068400d800e005400082150116000c004828d000a0074283833f005600840308063005a448417a800d0722004c0bb402d800e141c31081c50e9e0cfc00180550a4a133c705852b21b6159c2dc897d05060654023401d800e005400082150116000c004800526f644ac00e86bb007221ec01691210086080c189867d0c19010e003837f05a205da020ca7f15061e5454040398012085400e86bb000a0054000803907160e2408d83f705d6277a00ec001042a022c002819526e6007401c803d8716035a00ec00726e6065410a8003000a4dec045846904be0fdc5818b050aa603f200ac007000a1c8c10a8009051a0074351806b0eaa098c381803d0146010435d8675053e06540158021002a03cc1c8800a8083001c002801d0d46085403582630e461d54381803d22560004004828d0072065415f804102c6022c001804902b90106002820301de3a941b98063013900f6002838b076e0d44077403986960e441fb8039007a1c3200ec001042a022c0018009051a0014283833f0c42071425d802b00ca008400a806100c6028c00e801b07220e3c2d4858305ba0ef425884710a8203c40888041000e001439b807506910076006825d1a3500361808197076e0d2a000c21500060024002801d067e0974003800d0012007400080050caa1d3c310837d071a08540458003006a010c2a8821f0132012c6188c170192106c61b404b800e04ec0458005134a03bc1b98f6b0c2e454c72e4043800e0cfc09d828d000a00ac44886830a4a382c60b92bd025100d6003813b0116008400a809502621dc200ec001042a022c12f400d8002085404580090a0e097a000c007042a022c000834902aa314a000c2150012003400080350086011400e854f0c42058478a817c803b001c00e8008808b001c14680050a0e0d8a021c007051a001401d836308d212c201ac0070002003410a808b0006002400287230eaa141c19f854f006a004c35588f5112217f405180b30a82010601c803d16fe074c5b3403d855618d201ccb0715f60a8c5804035800e153c19f8507000a1c8c29284cf1e92028c0ca80348003003409d82150116002400286d50e021c0c37b8393007200f40008376807b00ec23486bb032a0134051403b807a2e145d28795174100e6003813b051a305c01d8092801b001c09d8215011600240028385001a305c01c80310e0203bc19080250077008400a80f28073001c10a808b001a305c002838502760024283833f0a9e18843a4824b06a20784077831f08e23d240518035803e238472e4031800e007614683630009003610a800506ea04ec001800901aa004c035800d0dee00c409a400d800e0014004821500060dd409d80d500260a3400683628027153c06485830d5500360038215000600149bd837502760354197812305320e141a086e30e02) (ReplayFast.packedGroup 5 0x4c03d87371c0e054c2a6805d04a2051c6a087b30f62203c40e87d906d60f94486855903860cb473d817f19fa04444d2854f0032066a007c0070266028c005800500020854056875b05761d6437b901f1e5a08a436082bf1e86185c0078027044238241af877b1799002e00380150052001c00a850d02660004169801b00164bcc04087b30fea477c6b8401b800e04cc000850d05a600540028215015a1d6c15d87590dee08a403d86930d42006c19f852502f62ac4101877b0a3a2ad200dc0071cd10056003850d000a000410a80ad0eb60aec3ac86f7045204cc03d87370146005434986a10aa60b4c35a84bb067e05143ae864d008200ec0de817a802f441409940158266028c00a88ad23bd0056003800b000a000410a80ad0eb60aec3ac86f71e3608a4009813300f635d436083db176a2fbc061801722b5002e0038001000a0854056875b0576407c78d8229026601ec006800b0a0e14940bd8aae8017001c00280010eb6085405682bb203e3c6c099807b001605ec00c807909a6064429e83588017001c0008215026601ec00280ad0eb60aec78d901f001a1d6437b8229155e1ff4329846900162b62009c21501a6001c0028001015a0aec3ac86f71e5a028c3578229019a004c1388007000200143ad85cf0006032c28393ff061a0ffa009cb250bd62ca2008c19b0a9d0036003813b12ce152c0278fb68013045c5584001800e00340048001039e0d04002801104920e341c8801301ce005400d801d003e09f41e88a91156203d4424401f803a005400882490012006c01b80830f6220e43ec800506fa0e441c6800d06821cdc2a980bd07d248fc276801f07a200bc9578a9115360e9c1988308803f091406a8276803b001c00a801104920024000801b006e020c3d88839000a004c3aa870101ee4ab4868931700a61204070401b800e0054002800900261d5437f8701002208540018391011a003400e801f04ce006c637401f8aa6104c1e886a9068500760038015000a002400987550dfe1c04008821500060e44046800d050a31d400dc3d1154d005600380090002023400a800500261d54380801b245230e200dc01b02a2023400a8c2a8037001c0468c55002b001c002800900261d54380800102aa04fc0a68ccd24523452009c215015a0aec0024011800e0034004800500221c0c3aa8723002a01140094015800e0024000800500221c0c3aa83f70e461c94393801b05360034004803b028a0962008c001003644b40028011002a00747a14015800e00241fb8215015a003400282bb01ce00ec23480a307a20d82008c00700120fdc10a80ad0002006c0fe800d000a)) (q (ReplayFast.packedGroup 3 0x2c00180a3002e1ecc40780091bfa057c12891c5065a00bc0c1817f0976051492081ea8013000c00b87b1107204cc00287372551000e003800b000a000410a80ad0eb60aec7968003026601ec39b80a3001a37c471181470f661ec440e87d907ca00240088e28801b001c0058e63000e00140008215015a1d6c15d87590dee3cb406580150d82003c36d8007042a0014000875b015a0aec7968133006e01ec2a78249033601fc3d887d90013001c0008215026601ec00280ad05763c6c80f800d039e1d6437b8229002615340e18111003200245484015800e028c0008005042a02b43ad82bb203e3c6c7968133006e) (ReplayFast.packedGroup 0 0x20eac003813300f60014000875b042a02b411482bb1e36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27198 : (runProg 6 (evenMask 217) (s27198,get4 s27198 0) p27198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h68 h72 h80 h85 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u4 := (R (R (R (R (R Z6811 u21 21) u44 44) u68 68) u85 85) u108 108)
  have u16 := (R (R (R (R (R Z7416 u21 21) u44 44) u80 80) u85 85) u108 108)
  have u64 := (R (R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108) u128 128)
  have good : Claims4 f s27198 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z933,Z4947,Z933,Z933⟩,⟨Z1811,Z5813,Z1811,Z1811⟩,⟨Z2680,(R (R Z7715 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4050,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1168,Z5098,Z1168,Z1168⟩,⟨Z2135,Z7007,Z2135,Z2135⟩,⟨Z2847,Z7846,Z2847,Z2847⟩⟩,⟨⟨(R u91 Z544 91),Z4280,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5316,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2374,Z7290,Z2374,Z2374⟩,(R u121 Z2978 121)⟩,⟨⟨(R u16 Z725 16),Z4592,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1537,Z5461,Z1537,Z1537⟩,⟨Z2565,Z7559,Z2565,Z2565⟩,(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,Z4972,Z989,Z989⟩,⟨(R u37 Z1880 37),Z5869,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2729 101),(R (R Z7752 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u72 Z383 72),Z4112,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1208,Z5133,Z1208,Z1208⟩,⟨(R Z2169 u108 108),(R (R Z7099 u21 21) u85 85),(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u64 Z2868 64)⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4348,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u91 Z1426 91),Z5358,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2414,Z7349,Z2414,Z2414⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z773 u80 80),Z4658,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1558 27),Z5505,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2587,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),Z2587,Z2587⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1038 u68 68),Z5028,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u37 Z1962 37),Z6928,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2779 u38 38),(R (R Z7779 u44 44) u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z455 u89 89),Z4160,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u72 Z1237 72),Z5176,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u37 Z2284 37),Z7203,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z2897⟩,⟨⟨(R u16 Z674 16),Z4436,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1500,Z5402,Z1500,Z1500⟩,⟨Z2435,Z7384,Z2435,Z2435⟩,(R u64 Z3174 64)⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4704,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u91 Z1597 91),Z5661,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2632,(R (R Z7636 u44 44) u108 108),Z2632,Z2632⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3835,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1133,Z5066,Z1133,Z1133⟩,⟨Z2011,Z6977,Z2011,Z2011⟩,⟨Z2806,Z7804,Z2806,Z2806⟩⟩,⟨⟨Z496,Z4220,Z496,Z496⟩,⟨Z1344,Z5209,Z1344,Z1344⟩,⟨Z2345,Z7251,Z2345,Z2345⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z702,Z4508,Z702,Z702⟩,⟨Z1516,Z5420,Z1516,Z1516⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z7513,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,(R u64 Z3219 64)⟩,⟨⟨Z908,Z4908,Z908,Z908⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5737,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2656,Z7674,Z2656,Z2656⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3579,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z941 27),Z4953,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1815 u100 100),Z5847,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2688,Z7721,Z2688,Z2688⟩⟩,⟨⟨(R Z298 u102 102),Z4068,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1183,Z5104,Z1183,Z1183⟩,⟨Z2148,(R (R Z7018 u44 44) u108 108),Z2148,Z2148⟩,Z2854⟩,⟨⟨(R u91 Z554 91),Z4304,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1397 27),Z5324,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2380 u102 102),Z7314,(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u16 Z729 16),Z4608,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1541,Z5481,Z1541,Z1541⟩,⟨Z2573,(R (R Z7572 u21 21) u85 85),Z2573,Z2573⟩,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z1005 4),Z4979,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u101 Z1894 101),Z6901,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2740 101),Z7757,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z4122,(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1216,Z5141,Z1216,Z1216⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z7145 u44 44) u108 108),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R u64 Z2874 64)⟩,⟨⟨Z645,Z4364,Z645,Z645⟩,⟨(R u91 Z1430 91),Z5370,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2418,(R (R Z7363 u44 44) u108 108),Z2418,Z2418⟩,(R u121 Z3138 121)⟩,⟨⟨(R u16 Z780 16),Z4666,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u27 Z1566 27),Z5527,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2591,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),Z2591,Z2591⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3780,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,Z5041,Z1095,Z1095⟩,⟨(R u37 Z1973 37),Z6956,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2784,Z7784,Z2784,Z2784⟩⟩,⟨⟨Z475,Z4172,Z475,Z475⟩,⟨(R u72 Z1243 72),Z5180,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u101 Z2307 101),(R (R Z7219 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z2907 u128 128)⟩,⟨⟨Z678,Z4460,Z678,Z678⟩,⟨Z1504,Z5406,Z1504,Z1504⟩,⟨(R u64 Z2443 64),(R (R Z7491 u21 21) u85 85),(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3193⟩,⟨⟨(R u65 Z866 65),Z4716,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u16 Z1618 16),Z5718,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R Z2644 u123 123),Z7652,(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1137,Z5075,Z1137,Z1137⟩,⟨(R u72 Z2057 72),Z6988,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2827,(R (R Z7821 u44 44) u108 108),Z2827,Z2827⟩⟩,⟨⟨Z505,Z4232,Z505,Z505⟩,⟨Z1351,Z5215,Z1351,Z1351⟩,⟨(R Z2353 u38 38),Z7259,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u57 Z2949 57)⟩,⟨⟨Z706,Z4526,Z706,Z706⟩,⟨Z1523,Z5429,Z1523,Z1523⟩,⟨(R u121 Z2519 121),Z7525,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3257⟩,⟨⟨Z914,Z4914,Z914,Z914⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5742,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2660,Z7679,Z2660,Z2660⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z967 91),Z4958,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u36 (R u4 Z1822 4) 36),Z5851,(R u36 (R u4 Z1822 4) 36),(R u36 (R u4 Z1822 4) 36)⟩,⟨(R Z2696 u100 100),Z7737,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z323 u8 8),Z4078,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1196 u85 85),Z5116,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2161,Z7023,Z2161,Z2161⟩,Z2858⟩,⟨⟨Z565,Z4320,Z565,Z565⟩,⟨(R u27 Z1402 27),Z5333,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2389,(R (R Z7324 u21 21) u85 85),Z2389,Z2389⟩,(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨⟨Z761,Z4624,Z761,Z761⟩,⟨Z1546,Z5491,Z1546,Z1546⟩,⟨Z2579,(R (R Z7579 u21 21) u85 85),Z2579,Z2579⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1016,Z4995,Z1016,Z1016⟩,⟨(R u101 Z1898 101),Z6907,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2764,Z7764,Z2764,Z2764⟩⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,⟨(R Z1225 u8 8),Z5145,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7155 u44 44) u108 108),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z2878⟩,⟨⟨Z665,Z4396,Z665,Z665⟩,⟨(R Z1470 u25 25),Z5386,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2427,(R (R Z7370 u44 44) u108 108),Z2427,Z2427⟩,(R u121 Z3149 121)⟩,⟨⟨(R u16 Z787 16),Z4672,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1580 91),Z5596,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2600,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),Z2600,Z2600⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1109,Z5052,Z1109,Z1109⟩,⟨(R u101 Z1987 101),(R (R Z6962 u21 21) u85 85),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2792,Z7789,Z2792,Z2792⟩⟩,⟨⟨Z482,Z4180,Z482,Z482⟩,⟨(R u72 Z1247 72),Z5187,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u101 Z2316 101),(R (R Z7231 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u16 Z684 16),Z4472,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1508,Z5410,Z1508,Z1508⟩,⟨(R u16 Z2450 16),(R (R Z7495 u21 21) u85 85),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3203⟩,⟨⟨Z885,Z4724,Z885,Z885⟩,⟨(R u64 (R u16 Z1626 16) 64),Z5724,(R u64 (R u16 Z1626 16) 64),(R u64 (R u16 Z1626 16) 64)⟩,⟨Z2648,Z7662,Z2648,Z2648⟩,Z3446⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3864,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1141,Z5082,Z1141,Z1141⟩,⟨(R u121 Z2096 121),Z6996,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2834,(R (R Z7827 u44 44) u108 108),Z2834,Z2834⟩⟩,⟨⟨Z509,Z4246,Z509,Z509⟩,⟨(R Z1358 u89 89),Z5251,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2358,Z7268,Z2358,Z2358⟩,(R u57 Z2954 57)⟩,⟨⟨Z716,Z4538,Z716,Z716⟩,⟨Z1528,Z5441,Z1528,Z1528⟩,⟨(R u121 Z2532 121),(R (R Z7546 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z923,Z4922,Z923,Z923⟩,⟨Z1758,Z5748,Z1758,Z1758⟩,⟨(R u36 Z2664 36),Z7691,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z979 91),Z4963,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u36 (R u4 Z1831 4) 36),Z5857,(R u36 (R u4 Z1831 4) 36),(R u36 (R u4 Z1831 4) 36)⟩,⟨Z2700,(R (R Z7748 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u72 Z334 72),Z4096,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1201,Z5126,Z1201,Z1201⟩,⟨(R Z2165 u108 108),Z7032,(R Z2165 u108 108),(R Z2165 u108 108)⟩,Z2862⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4328,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u91 Z1422 91),Z5345,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2406,Z7340,Z2406,Z2406⟩,(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨Z768,Z4644,Z768,Z768⟩,⟨Z1550,Z5498,Z1550,Z1550⟩,⟨Z2583,(R (R Z7588 u21 21) u85 85),Z2583,Z2583⟩,(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3746,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1028,Z5008,Z1028,Z1028⟩,⟨(R u101 Z1903 101),(R (R Z6919 u21 21) u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2774 u38 38),Z7772,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z437 65),Z4146,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u72 Z1233 72),Z5171,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R Z2222 u123 123),(R (R Z7181 u44 44) u108 108),(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z2889⟩,⟨⟨Z670,Z4416,Z670,Z670⟩,⟨(R (R Z1495 u85 85) u89 89),Z5398,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2431,(R (R Z7378 u44 44) u108 108),Z2431,Z2431⟩,(R u64 Z3161 64)⟩,⟨⟨(R u16 Z796 16),Z4688,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1590 91),Z5634,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2621,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z2621,Z2621⟩,Z3384⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3818,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1113,Z5056,Z1113,Z1113⟩,⟨(R u101 Z1997 101),(R (R Z6969 u21 21) u85 85),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2802 u102 102),(R (R Z7797 u44 44) u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z489,Z4188,Z489,Z489⟩,⟨Z1327,Z5191,Z1327,Z1327⟩,⟨Z2325,(R (R Z7241 u44 44) u108 108),Z2325,Z2325⟩,(R u121 Z2933 121)⟩,⟨⟨Z688,Z4496,Z688,Z688⟩,⟨Z1512,Z5414,Z1512,Z1512⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z7505 u44 44) u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R Z3207 u128 128)⟩,⟨⟨Z901,Z4732,Z901,Z901⟩,⟨(R (R Z1656 u80 80) u128 128),Z5733,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2652,(R (R Z7669 u44 44) u108 108),Z2652,Z2652⟩,Z3472⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3875,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1145 u85 85),Z5087,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2109 121),(R (R Z7002 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2840,Z7837,Z2840,Z2840⟩⟩,⟨⟨(R u27 Z518 27),Z4264,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1381 91),Z5264,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2365,(R (R Z7275 u44 44) u108 108),Z2365,Z2365⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z720 u80 80),Z4546,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1533,Z5451,Z1533,Z1533⟩,⟨Z2554,(R (R Z7550 u44 44) u108 108),Z2554,Z2554⟩,(R u64 Z3268 64)⟩,⟨⟨Z929,Z4933,Z929,Z929⟩,⟨(R Z1762 u100 100),Z5752,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2674,(R (R Z7705 u44 44) u108 108),Z2674,Z2674⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z934,Z4948,Z934,Z934⟩,⟨(R Z1812 u100 100),Z5816,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2682,(R (R Z7716 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨(R Z272 u38 38),Z4052,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1173,Z5099,Z1173,Z1173⟩,⟨Z2136,(R (R Z7009 u44 44) u108 108),Z2136,Z2136⟩,Z2850⟩,⟨⟨(R u91 Z546 91),Z4288,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1394,Z5320,Z1394,Z1394⟩,⟨(R Z2376 u102 102),Z7310,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u16 Z726 16),Z4596,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1538,Z5462,Z1538,Z1538⟩,⟨Z2568,Z7564,Z2568,Z2568⟩,(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z995 4),Z4976,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R u37 Z1881 37),Z5870,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u101 Z2732 101),Z7754,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u72 Z389 72),Z4114,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1210,Z5135,Z1210,Z1210⟩,⟨Z2170,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z2170,Z2170⟩,Z2869⟩,⟨⟨Z618,Z4356,Z618,Z618⟩,⟨(R u91 Z1427 91),Z5366,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2415,(R (R Z7355 u44 44) u108 108),Z2415,Z2415⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z774 u80 80),Z4660,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1559 27),Z5506,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2588,(R (R Z7599 u21 21) u85 85),Z2588,Z2588⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1039 u68 68),Z5038,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1970 37),(R (R Z6952 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2780,(R (R Z7780 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨Z459,Z4162,Z459,Z459⟩,⟨(R u72 Z1239 72),Z5177,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u37 Z2285 37),(R (R Z7208 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z2898⟩,⟨⟨(R u16 Z675 16),Z4444,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1501,Z5403,Z1501,Z1501⟩,⟨Z2437,Z7392,Z2437,Z2437⟩,Z3178⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4710,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1598 91),Z5662,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2639,(R (R Z7645 u44 44) u108 108),Z2639,Z2639⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3841,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1134,Z5072,Z1134,Z1134⟩,⟨(R (R Z2035 u8 8) u38 38),Z6979,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2819,(R (R Z7818 u44 44) u108 108),Z2819,Z2819⟩⟩,⟨⟨Z497,Z4222,Z497,Z497⟩,⟨Z1345,Z5210,Z1345,Z1345⟩,⟨Z2348,Z7253,Z2348,Z2348⟩,Z2946⟩,⟨⟨Z703,Z4518,Z703,Z703⟩,⟨Z1517,Z5423,Z1517,Z1517⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R Z7515 u44 44) u108 108),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,(R Z3237 u59 59)⟩,⟨⟨Z909,Z4909,Z909,Z909⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5739,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u36 Z2657 36),Z7675,(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3589,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z945 27),Z4954,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1817,Z5848,Z1817,Z1817⟩,⟨Z2691,Z7733,Z2691,Z2691⟩⟩,⟨⟨Z300,Z4072,Z300,Z300⟩,⟨Z1184,Z5108,Z1184,Z1184⟩,⟨Z2150,(R (R Z7019 u44 44) u108 108),Z2150,Z2150⟩,Z2855⟩,⟨⟨(R u91 Z555 91),Z4306,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1398 27),Z5325,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2381 u102 102),Z7317,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3052⟩,⟨⟨(R u16 Z732 16),Z4612,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1542,Z5487,Z1542,Z1542⟩,⟨Z2574,(R (R Z7574 u21 21) u85 85),Z2574,Z2574⟩,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z1006 4),Z4980,(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨(R u101 Z1895 101),(R (R Z6904 u21 21) u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2748 u85 85),Z7759,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4128,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1219,Z5142,Z1219,Z1219⟩,⟨Z2207,(R (R Z7152 u44 44) u108 108),Z2207,Z2207⟩,Z2875⟩,⟨⟨Z647,Z4378,Z647,Z647⟩,⟨Z1446,Z5371,Z1446,Z1446⟩,⟨Z2420,Z7364,Z2420,Z2420⟩,(R u121 Z3142 121)⟩,⟨⟨(R u16 Z781 16),Z4668,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u27 Z1570 27),Z5535,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2592,(R (R Z7606 u21 21) u85 85),Z2592,Z2592⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3784,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1106,Z5043,Z1106,Z1106⟩,⟨(R u37 Z1974 37),Z6957,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2786,Z7785,Z2786,Z2786⟩⟩,⟨⟨Z478,Z4174,Z478,Z478⟩,⟨(R u72 Z1244 72),Z5182,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u101 Z2310 101),(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z2909 u128 128)⟩,⟨⟨Z680,Z4464,Z680,Z680⟩,⟨Z1505,Z5407,Z1505,Z1505⟩,⟨(R u16 Z2444 16),(R (R Z7492 u21 21) u85 85),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3194⟩,⟨⟨(R u65 Z872 65),Z4718,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u16 Z1620 16),Z5721,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2645 u123 123),(R (R Z7653 u44 44) u108 108),(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3420⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),Z3860,(R u36 (R u4 Z161 4) 36),(R u36 (R u4 Z161 4) 36)⟩,⟨Z1138,Z5076,Z1138,Z1138⟩,⟨(R (R Z2058 u100 100) u102 102),Z6992,(R (R Z2058 u100 100) u102 102),(R (R Z2058 u100 100) u102 102)⟩,⟨Z2829,(R (R Z7823 u44 44) u108 108),Z2829,Z2829⟩⟩,⟨⟨Z506,Z4240,Z506,Z506⟩,⟨(R Z1355 u89 89),Z5221,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2354 u38 38),Z7261,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u57 Z2950 57)⟩,⟨⟨Z707,Z4528,Z707,Z707⟩,⟨Z1524,Z5431,Z1524,Z1524⟩,⟨(R u121 Z2523 121),Z7526,(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z918,Z4915,Z918,Z918⟩,⟨Z1712,Z5743,Z1712,Z1712⟩,⟨(R u36 Z2661 36),Z7680,(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z971 91),Z4959,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u36 (R u4 Z1825 4) 36),Z5852,(R u36 (R u4 Z1825 4) 36),(R u36 (R u4 Z1825 4) 36)⟩,⟨(R Z2697 u100 100),(R (R Z7741 u44 44) u108 108),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R Z324 u8 8),Z4080,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1197 u85 85),Z5120,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2162,Z7024,Z2162,Z2162⟩,Z2859⟩,⟨⟨(R u16 (R u4 Z570 4) 16),Z4322,(R u16 (R u4 Z570 4) 16),(R u16 (R u4 Z570 4) 16)⟩,⟨(R u27 Z1403 27),Z5336,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),Z2392,Z2392⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨Z764,Z4628,Z764,Z764⟩,⟨Z1547,Z5492,Z1547,Z1547⟩,⟨Z2580,(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),Z2580,Z2580⟩,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3724,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1019,Z4999,Z1019,Z1019⟩,⟨(R u101 Z1899 101),(R (R Z6910 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2766,Z7766,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z411 1),Z4140,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1226 u8 8),Z5146,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7156 u44 44) u108 108),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u64 Z2879 64)⟩,⟨⟨Z666,Z4400,Z666,Z666⟩,⟨Z1476,Z5388,Z1476,Z1476⟩,⟨Z2428,Z7371,Z2428,Z2428⟩,(R u121 Z3150 121)⟩,⟨⟨(R u16 Z789 16),Z4676,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u91 Z1584 91),Z5599,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2606,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z2606,Z2606⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1110,Z5053,Z1110,Z1110⟩,⟨(R u101 Z1988 101),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2794,Z7791,Z2794,Z2794⟩⟩,⟨⟨Z484,Z4182,Z484,Z484⟩,⟨Z1249,Z5188,Z1249,Z1249⟩,⟨(R u101 Z2317 101),Z7232,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u16 Z685 16),Z4480,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1509,Z5411,Z1509,Z1509⟩,⟨(R u64 (R u16 Z2451 16) 64),(R (R Z7496 u21 21) u85 85),(R u64 (R u16 Z2451 16) 64),(R u64 (R u16 Z2451 16) 64)⟩,Z3204⟩,⟨⟨Z894,Z4726,Z894,Z894⟩,⟨(R Z1653 u80 80),Z5725,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2649,Z7663,Z2649,Z2649⟩,Z3449⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3866,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1142 u85 85),Z5083,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u121 Z2100 121),Z6997,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2836,(R (R Z7828 u44 44) u108 108),Z2836,Z2836⟩⟩,⟨⟨Z510,Z4248,Z510,Z510⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5253,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2359,(R (R Z7272 u44 44) u108 108),Z2359,Z2359⟩,(R u57 Z2955 57)⟩,⟨⟨Z717,Z4540,Z717,Z717⟩,⟨Z1529,Z5442,Z1529,Z1529⟩,⟨Z2537,(R (R Z7547 u44 44) u108 108),Z2537,Z2537⟩,(R u64 Z3265 64)⟩,⟨⟨Z924,Z4925,Z924,Z924⟩,⟨(R (R Z1759 u100 100) u102 102),Z5749,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2665,Z7693,Z2665,Z2665⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z980 91),Z4964,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u36 (R u4 Z1834 4) 36),Z5858,(R u36 (R u4 Z1834 4) 36),(R u36 (R u4 Z1834 4) 36)⟩,⟨(R u37 Z2703 37),(R (R Z7749 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u72 Z335 72),Z4100,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1202,Z5127,Z1202,Z1202⟩,⟨(R Z2166 u108 108),Z7034,(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z2863⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4336,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u91 Z1423 91),Z5348,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2409,Z7343,Z2409,Z2409⟩,Z3105⟩,⟨⟨Z770,Z4648,Z770,Z770⟩,⟨Z1551,Z5501,Z1551,Z1551⟩,⟨Z2584,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),Z2584,Z2584⟩,(R u64 Z3288 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3749,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1030,Z5010,Z1030,Z1030⟩,⟨(R (R u101 Z1904 101) u102 102),Z6921,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R Z2776 u38 38),(R (R Z7776 u44 44) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z441 65),Z4148,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1234,Z5173,Z1234,Z1234⟩,⟨Z2276,Z7182,Z2276,Z2276⟩,Z2891⟩,⟨⟨Z671,Z4424,Z671,Z671⟩,⟨(R Z1496 u89 89),Z5399,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2432,(R (R Z7379 u44 44) u108 108),Z2432,Z2432⟩,(R u64 Z3170 64)⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4692,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u91 Z1591 91),Z5648,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2623,(R (R Z7618 u21 21) u85 85),Z2623,Z2623⟩,Z3385⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3823,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1114,Z5061,Z1114,Z1114⟩,⟨(R u101 Z1998 101),Z6973,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2803 u102 102),(R (R Z7798 u44 44) u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z491,Z4204,Z491,Z491⟩,⟨(R Z1329 u25 25),Z5192,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2329,Z7242,Z2329,Z2329⟩,(R u121 Z2939 121)⟩,⟨⟨Z689,Z4500,Z689,Z689⟩,⟨Z1513,Z5415,Z1513,Z1513⟩,⟨(R (R Z2483 u80 80) u108 108),Z7506,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,(R Z3208 u128 128)⟩,⟨⟨Z904,Z4904,Z904,Z904⟩,⟨(R (R Z1657 u80 80) u128 128),Z5734,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u36 Z2653 36),(R (R Z7670 u44 44) u108 108),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3475⟩⟩,⟨⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z1148,Z5089,Z1148,Z1148⟩,⟨Z2112,Z7003,Z2112,Z2112⟩,⟨Z2841,Z7838,Z2841,Z2841⟩⟩,⟨⟨(R u27 Z522 27),Z4268,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1387 91),Z5313,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2367,(R (R Z7276 u44 44) u108 108),Z2367,Z2367⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z721 u80 80),Z4548,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1534,Z5452,Z1534,Z1534⟩,⟨Z2557,Z7552,Z2557,Z2557⟩,(R u64 Z3269 64)⟩,⟨⟨Z930,Z4941,Z930,Z930⟩,⟨(R Z1763 u102 102),Z5800,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2675,(R (R Z7712 u44 44) u108 108),Z2675,Z2675⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3577,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,Z4949,Z935,Z935⟩,⟨(R Z1813 u100 100),Z5839,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2684,Z7718,Z2684,Z2684⟩⟩,⟨⟨(R u72 Z284 72),Z4060,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1180,Z5101,Z1180,Z1180⟩,⟨(R Z2140 u44 44),(R (R Z7016 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z2852⟩,⟨⟨(R u91 Z548 91),Z4292,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1395 27),Z5321,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2377 u102 102),Z7311,(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u16 Z727 16),Z4600,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1539,Z5463,Z1539,Z1539⟩,⟨Z2570,(R (R Z7568 u21 21) u85 85),Z2570,Z2570⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3694,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z1001 4),Z4977,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u37 Z1885 37),Z5871,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2734 101),Z7755,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u72 Z395 72),Z4116,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1212,Z5136,Z1212,Z1212⟩,⟨(R (R Z2193 u44 44) u59 59),Z7133,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u64 Z2870 64)⟩,⟨⟨Z639,Z4360,Z639,Z639⟩,⟨(R u91 Z1428 91),Z5367,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2416,Z7356,Z2416,Z2416⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z775 u80 80),Z4662,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1564 27),Z5507,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2589,(R (R Z7601 u21 21) u85 85),Z2589,Z2589⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1040 u68 68),Z5039,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1971 37),Z6953,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2781,Z7782,Z2781,Z2781⟩⟩,⟨⟨Z471,Z4164,Z471,Z471⟩,⟨(R u72 Z1241 72),Z5178,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u37 Z2291 37),(R (R Z7217 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z2901⟩,⟨⟨Z676,Z4448,Z676,Z676⟩,⟨Z1502,Z5404,Z1502,Z1502⟩,⟨(R u64 Z2438 64),Z7395,(R u64 Z2438 64),(R u64 Z2438 64)⟩,Z3183⟩,⟨⟨Z830,Z4712,Z830,Z830⟩,⟨Z1603,Z5688,Z1603,Z1603⟩,⟨(R Z2641 u123 123),Z7648,(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1135,Z5073,Z1135,Z1135⟩,⟨(R u72 Z2046 72),Z6980,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨Z2821,(R (R Z7819 u44 44) u108 108),Z2821,Z2821⟩⟩,⟨⟨Z500,Z4224,Z500,Z500⟩,⟨Z1347,Z5213,Z1347,Z1347⟩,⟨(R Z2350 u38 38),Z7254,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u57 Z2947 57)⟩,⟨⟨Z704,Z4520,Z704,Z704⟩,⟨Z1518,Z5424,Z1518,Z1518⟩,⟨(R u57 Z2490 57),Z7522,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3251⟩,⟨⟨Z910,Z4910,Z910,Z910⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5740,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2658,Z7676,Z2658,Z2658⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z954 27),Z4955,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u36 Z1819 36),Z5849,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2694 u100 100),(R (R Z7734 u44 44) u108 108),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z321 u8 8),Z4074,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1194,Z5111,Z1194,Z1194⟩,⟨Z2152,(R (R Z7020 u44 44) u108 108),Z2152,Z2152⟩,Z2856⟩,⟨⟨(R u91 Z557 91),Z4308,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1399 27),Z5326,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,(R (R Z7321 u21 21) u85 85),Z2382,Z2382⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨(R u16 Z733 16),Z4616,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1544,Z5489,Z1544,Z1544⟩,⟨Z2577,(R (R Z7575 u21 21) u85 85),Z2577,Z2577⟩,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z1008 4),Z4984,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u101 Z1896 101),Z6905,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2753,Z7760,Z2753,Z2753⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),Z4130,(R (R u72 (R Z404 u68 68) 72) u80 80),(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨(R Z1222 u8 8),Z5143,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2211,(R (R Z7153 u44 44) u108 108),Z2211,Z2211⟩,(R u64 Z2876 64)⟩,⟨⟨Z648,Z4380,Z648,Z648⟩,⟨Z1447,Z5372,Z1447,Z1447⟩,⟨Z2421,Z7366,Z2421,Z2421⟩,(R u121 Z3143 121)⟩,⟨⟨(R u16 Z783 16),Z4669,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u27 Z1571 27),Z5587,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2593,(R (R Z7607 u21 21) u85 85),Z2593,Z2593⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3786,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,Z5044,Z1107,Z1107⟩,⟨(R u101 Z1985 101),(R (R Z6959 u21 21) u85 85),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2788,Z7787,Z2788,Z2788⟩⟩,⟨⟨Z480,Z4176,Z480,Z480⟩,⟨Z1245,Z5183,Z1245,Z1245⟩,⟨(R u101 Z2311 101),(R (R Z7221 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z2910 u128 128)⟩,⟨⟨(R u16 Z682 16),Z4468,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1506,Z5408,Z1506,Z1506⟩,⟨(R u64 (R u16 Z2445 16) 64),(R (R Z7493 u21 21) u85 85),(R u64 (R u16 Z2445 16) 64),(R u64 (R u16 Z2445 16) 64)⟩,Z3201⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4720,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u64 Z1621 64),Z5722,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R Z2646 u123 123),(R (R Z7660 u44 44) u108 108),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3441⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z3861,(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨Z1139,Z5077,Z1139,Z1139⟩,⟨(R u57 Z2067 57),(R (R Z6994 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2830,(R (R Z7824 u44 44) u108 108),Z2830,Z2830⟩⟩,⟨⟨Z507,Z4242,Z507,Z507⟩,⟨(R Z1356 u89 89),Z5231,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2355 u38 38),Z7262,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u57 Z2952 57)⟩,⟨⟨Z714,Z4532,Z714,Z714⟩,⟨Z1525,Z5432,Z1525,Z1525⟩,⟨(R u121 Z2525 121),(R (R Z7532 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z921,Z4917,Z921,Z921⟩,⟨(R u36 Z1726 36),Z5745,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2662,Z7685,Z2662,Z2662⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z973 91),Z4961,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u36 (R u4 Z1828 4) 36),Z5853,(R u36 (R u4 Z1828 4) 36),(R u36 (R u4 Z1828 4) 36)⟩,⟨(R Z2698 u100 100),Z7742,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u72 Z331 72),Z4086,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1198 u85 85),Z5123,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2163,Z7025,Z2163,Z2163⟩,Z2860⟩,⟨⟨(R u16 (R u4 Z576 4) 16),Z4324,(R u16 (R u4 Z576 4) 16),(R u16 (R u4 Z576 4) 16)⟩,⟨(R u27 Z1404 27),Z5338,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2401,(R (R Z7326 u21 21) u85 85),Z2401,Z2401⟩,(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨⟨Z765,Z4636,Z765,Z765⟩,⟨Z1548,Z5493,Z1548,Z1548⟩,⟨Z2581,(R (R Z7585 u21 21) u85 85),Z2581,Z2581⟩,(R u64 Z3282 64)⟩⟩,⟨⟨⟨Z35,Z3742,Z35,Z35⟩,⟨Z1022,Z5003,Z1022,Z1022⟩,⟨(R u101 Z1901 101),Z6911,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2768,(R (R Z7769 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z415 1),Z4142,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1227 u8 8),Z5147,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2220 u108 108) u123 123),Z7178,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z2886⟩,⟨⟨Z668,Z4408,Z668,Z668⟩,⟨Z1483,Z5389,Z1483,Z1483⟩,⟨Z2429,Z7373,Z2429,Z2429⟩,Z3155⟩,⟨⟨(R u16 Z790 16),Z4680,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u91 Z1585 91),Z5604,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2616 u59 59),(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3380⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3816,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1111,Z5054,Z1111,Z1111⟩,⟨(R u101 Z1995 101),(R (R Z6965 u21 21) u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2797,Z7792,Z2797,Z2797⟩⟩,⟨⟨Z485,Z4184,Z485,Z485⟩,⟨Z1307,Z5189,Z1307,Z1307⟩,⟨(R u101 Z2320 101),Z7234,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u16 Z686 16),Z4486,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1510,Z5412,Z1510,Z1510⟩,⟨(R u64 (R u16 Z2455 16) 64),(R (R Z7498 u21 21) u85 85),(R u64 (R u16 Z2455 16) 64),(R u64 (R u16 Z2455 16) 64)⟩,(R Z3205 u128 128)⟩,⟨⟨Z896,Z4728,Z896,Z896⟩,⟨(R Z1654 u128 128),Z5730,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u36 Z2650 36),(R (R Z7667 u44 44) u108 108),(R u36 Z2650 36),(R u36 Z2650 36)⟩,Z3469⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3868,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1143 u85 85),Z5084,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u121 Z2102 121),Z6998,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2837,(R (R Z7830 u44 44) u108 108),Z2837,Z2837⟩⟩,⟨⟨Z511,Z4252,Z511,Z511⟩,⟨(R u91 Z1379 91),Z5255,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2361,(R (R Z7273 u44 44) u108 108),Z2361,Z2361⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z718 u80 80),Z4542,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1530,Z5443,Z1530,Z1530⟩,⟨Z2541,(R (R Z7548 u44 44) u108 108),Z2541,Z2541⟩,(R u64 Z3266 64)⟩,⟨⟨Z925,Z4926,Z925,Z925⟩,⟨(R (R Z1760 u100 100) u102 102),Z5750,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u36 Z2666 36),(R (R Z7698 u44 44) u108 108),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z982 91),Z4965,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u36 (R u4 Z1837 4) 36),Z5863,(R u36 (R u4 Z1837 4) 36),(R u36 (R u4 Z1837 4) 36)⟩,⟨(R u37 Z2712 37),(R (R Z7750 u44 44) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z352,Z4108,Z352,Z352⟩,⟨Z1203,Z5131,Z1203,Z1203⟩,⟨(R Z2167 u108 108),(R (R Z7061 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,Z2866⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4342,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1424 91),Z5352,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2411,(R (R Z7346 u44 44) u108 108),Z2411,Z2411⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z771 u80 80),Z4652,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1552,Z5503,Z1552,Z1552⟩,⟨Z2585,(R (R Z7591 u21 21) u85 85),Z2585,Z2585⟩,(R u64 Z3289 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3750,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1033,Z5011,Z1033,Z1033⟩,⟨(R u37 Z1960 37),(R (R Z6925 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2777 u38 38),(R (R Z7777 u44 44) u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z443 65),Z4154,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u72 Z1235 72),Z5174,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u37 Z2278 37),Z7183,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z2892⟩,⟨⟨(R u16 Z672 16),Z4428,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R (R Z1498 u85 85) u89 89),Z5400,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2433,(R (R Z7380 u44 44) u108 108),Z2433,Z2433⟩,(R u64 Z3172 64)⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4696,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u91 Z1592 91),Z5656,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2626,(R (R Z7627 u21 21) u85 85),Z2626,Z2626⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3824,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1115,Z5062,Z1115,Z1115⟩,⟨(R u101 Z1999 101),(R (R Z6975 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2804 u102 102),(R (R Z7799 u44 44) u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z492,Z4208,Z492,Z492⟩,⟨(R Z1330 u25 25),Z5196,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2330,Z7244,Z2330,Z2330⟩,(R u121 Z2940 121)⟩,⟨⟨Z690,Z4504,Z690,Z690⟩,⟨Z1514,Z5416,Z1514,Z1514⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z7507,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,(R Z3210 u128 128)⟩,⟨⟨Z905,Z4905,Z905,Z905⟩,⟨(R (R Z1658 u80 80) u128 128),Z5735,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2654,(R (R Z7671 u44 44) u108 108),Z2654,Z2654⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3886,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1158,Z5090,Z1158,Z1158⟩,⟨Z2117,Z7005,Z2117,Z2117⟩,⟨Z2843,Z7840,Z2843,Z2843⟩⟩,⟨⟨(R u27 Z531 27),Z4270,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1388 91),Z5314,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2368,Z7279,Z2368,Z2368⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z723 u80 80),Z4550,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1535,Z5457,Z1535,Z1535⟩,⟨Z2560,Z7554,Z2560,Z2560⟩,(R u64 Z3270 64)⟩,⟨⟨Z931,Z4945,Z931,Z931⟩,⟨(R u36 Z1773 36),Z5801,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2677,(R (R Z7713 u44 44) u108 108),Z2677,Z2677⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3578,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,Z4952,Z936,Z936⟩,⟨(R Z1814 u100 100),Z5843,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2686,Z7719,Z2686,Z2686⟩⟩,⟨⟨(R u72 Z287 72),Z4064,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1182,Z5103,Z1182,Z1182⟩,⟨(R Z2141 u44 44),(R (R Z7017 u44 44) u108 108),(R Z2141 u44 44),(R Z2141 u44 44)⟩,Z2853⟩,⟨⟨(R u91 Z550 91),Z4300,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1396 27),Z5323,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2379 u102 102),(R (R Z7313 u44 44) u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u16 Z728 16),Z4604,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1540,Z5475,Z1540,Z1540⟩,⟨Z2571,(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),Z2571,Z2571⟩,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1002,Z4978,Z1002,Z1002⟩,⟨(R (R u37 Z1888 37) u38 38),Z5872,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 Z2738 101),Z7756,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z4120,(R (R u72 (R Z400 u68 68) 72) u80 80),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨Z1214,Z5139,Z1214,Z1214⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7138 u44 44) u108 108),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,Z2872⟩,⟨⟨Z640,Z4362,Z640,Z640⟩,⟨(R u91 Z1429 91),Z5369,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2417,Z7359,Z2417,Z2417⟩,(R u121 Z3137 121)⟩,⟨⟨(R u16 Z778 16),Z4664,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u27 Z1565 27),Z5508,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2590,(R (R Z7602 u21 21) u85 85),Z2590,Z2590⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3776,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1041 u68 68),Z5040,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u37 Z1972 37),Z6955,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2783,Z7783,Z2783,Z2783⟩⟩,⟨⟨Z472,Z4168,Z472,Z472⟩,⟨Z1242,Z5179,Z1242,Z1242⟩,⟨(R u101 Z2304 101),(R (R Z7218 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z2904⟩,⟨⟨Z677,Z4456,Z677,Z677⟩,⟨Z1503,Z5405,Z1503,Z1503⟩,⟨(R u16 Z2439 16),(R (R Z7489 u21 21) u85 85),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3192⟩,⟨⟨(R u65 Z859 65),Z4714,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1606,Z5690,Z1606,Z1606⟩,⟨(R Z2642 u123 123),Z7649,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1136,Z5074,Z1136,Z1136⟩,⟨(R u72 Z2047 72),Z6986,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨Z2824,(R (R Z7820 u44 44) u108 108),Z2824,Z2824⟩⟩,⟨⟨Z504,Z4228,Z504,Z504⟩,⟨Z1350,Z5214,Z1350,Z1350⟩,⟨(R Z2351 u38 38),(R (R Z7258 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u57 Z2948 57)⟩,⟨⟨Z705,Z4522,Z705,Z705⟩,⟨Z1520,Z5427,Z1520,Z1520⟩,⟨(R u121 Z2516 121),(R (R Z7524 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3252⟩,⟨⟨Z913,Z4912,Z913,Z913⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5741,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u36 Z2659 36),Z7678,(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3603,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z964 91),Z4957,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u36 Z1821 36),Z5850,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2695,Z7735,Z2695,Z2695⟩⟩,⟨⟨(R Z322 u8 8),Z4076,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1195 u85 85),Z5115,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2160,Z7022,Z2160,Z2160⟩,Z2857⟩,⟨⟨(R u91 Z558 91),Z4312,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1401 27),Z5328,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2388,(R (R Z7322 u21 21) u85 85),Z2388,Z2388⟩,Z3093⟩,⟨⟨Z739,Z4620,Z739,Z739⟩,⟨Z1545,Z5490,Z1545,Z1545⟩,⟨Z2578,(R (R Z7578 u21 21) u85 85),Z2578,Z2578⟩,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1011,Z4988,Z1011,Z1011⟩,⟨(R u101 Z1897 101),Z6906,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2755,Z7763,Z2755,Z2755⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),Z4136,(R (R u72 (R Z405 u68 68) 72) u80 80),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨(R Z1224 u8 8),Z5144,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2214,(R (R Z7154 u44 44) u108 108),Z2214,Z2214⟩,(R u64 Z2877 64)⟩,⟨⟨Z660,Z4388,Z660,Z660⟩,⟨(R (R Z1469 u21 21) u25 25),Z5383,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2424,Z7367,Z2424,Z2424⟩,(R u121 Z3144 121)⟩,⟨⟨(R u16 Z784 16),Z4670,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u27 Z1572 27),Z5591,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2594,(R (R Z7610 u21 21) u85 85),Z2594,Z2594⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3792,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,Z5051,Z1108,Z1108⟩,⟨(R u101 Z1986 101),(R (R Z6961 u21 21) u85 85),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2790,Z7788,Z2790,Z2790⟩⟩,⟨⟨Z481,Z4178,Z481,Z481⟩,⟨(R u72 Z1246 72),Z5184,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u101 Z2313 101),Z7228,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z2911 u128 128)⟩,⟨⟨(R u16 Z683 16),Z4470,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1507,Z5409,Z1507,Z1507⟩,⟨(R u64 Z2449 64),(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3202⟩,⟨⟨Z883,Z4722,Z883,Z883⟩,⟨(R u64 (R u16 Z1622 16) 64),Z5723,(R u64 (R u16 Z1622 16) 64),(R u64 (R u16 Z1622 16) 64)⟩,⟨Z2647,Z7661,Z2647,Z2647⟩,Z3443⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3862,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1140,Z5081,Z1140,Z1140⟩,⟨(R u121 Z2093 121),Z6995,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2833,(R (R Z7825 u44 44) u108 108),Z2833,Z2833⟩⟩,⟨⟨Z508,Z4244,Z508,Z508⟩,⟨(R Z1357 u89 89),Z5235,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2356,(R (R Z7265 u44 44) u108 108),Z2356,Z2356⟩,(R u57 Z2953 57)⟩,⟨⟨Z715,Z4536,Z715,Z715⟩,⟨Z1527,Z5440,Z1527,Z1527⟩,⟨(R u121 Z2529 121),Z7537,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z922,Z4919,Z922,Z922⟩,⟨(R Z1737 u38 38),Z5747,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u36 Z2663 36),(R (R Z7690 u44 44) u108 108),(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z977 91),Z4962,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u36 Z1830 36),Z5854,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2699 u100 100),Z7744,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u72 Z332 72),Z4088,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1200 u85 85),Z5125,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2164 u108 108),Z7031,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u64 Z2861 64)⟩,⟨⟨(R u16 (R u4 Z582 4) 16),Z4326,(R u16 (R u4 Z582 4) 16),(R u16 (R u4 Z582 4) 16)⟩,⟨(R u91 Z1421 91),Z5341,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2404,(R (R Z7336 u44 44) u108 108),Z2404,Z2404⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z766,Z4640,Z766,Z766⟩,⟨Z1549,Z5497,Z1549,Z1549⟩,⟨Z2582,(R (R Z7586 u21 21) u85 85),Z2582,Z2582⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3743,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1026,Z5005,Z1026,Z1026⟩,⟨(R u101 Z1902 101),Z6913,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2771,Z7770,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z434 65),Z4144,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u72 Z1230 72),Z5165,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R (R Z2221 u108 108) u123 123),Z7180,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z2888⟩,⟨⟨Z669,Z4412,Z669,Z669⟩,⟨(R (R Z1494 u85 85) u89 89),Z5397,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2430,(R (R Z7377 u44 44) u108 108),Z2430,Z2430⟩,Z3158⟩,⟨⟨(R u16 Z793 16),Z4684,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u91 Z1586 91),Z5606,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2618 u59 59),(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3382⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,⟨Z1112,Z5055,Z1112,Z1112⟩,⟨(R u101 Z1996 101),(R (R Z6966 u21 21) u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2800 u102 102),Z7794,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z486,Z4186,Z486,Z486⟩,⟨Z1324,Z5190,Z1324,Z1324⟩,⟨(R u101 Z2322 101),Z7236,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u16 Z687 16),Z4492,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1511,Z5413,Z1511,Z1511⟩,⟨Z2463,Z7504,Z2463,Z2463⟩,(R Z3206 u128 128)⟩,⟨⟨Z898,Z4730,Z898,Z898⟩,⟨(R (R Z1655 u80 80) u128 128),Z5732,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2651,(R (R Z7668 u44 44) u108 108),Z2651,Z2651⟩,Z3470⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3873,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1144 u85 85),Z5085,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2106 121),Z6999,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2839,Z7833,Z2839,Z2839⟩⟩,⟨⟨Z512,Z4256,Z512,Z512⟩,⟨(R u91 Z1380 91),Z5261,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2362,(R (R Z7274 u44 44) u108 108),Z2362,Z2362⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z719 u80 80),Z4544,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1531,Z5445,Z1531,Z1531⟩,⟨Z2553,(R (R Z7549 u44 44) u108 108),Z2553,Z2553⟩,(R u64 Z3267 64)⟩,⟨⟨Z927,Z4930,Z927,Z927⟩,⟨(R (R Z1761 u100 100) u102 102),Z5751,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u36 Z2667 36),Z7701,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3670,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,Z4970,Z985,Z985⟩,⟨(R u37 Z1879 37),Z5864,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2714 37),(R (R Z7751 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u72 Z382 72),Z4110,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1206,Z5132,Z1206,Z1206⟩,⟨Z2168,(R (R Z7088 u44 44) u108 108),Z2168,Z2168⟩,(R u64 Z2867 64)⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4344,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u91 Z1425 91),Z5356,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2412,Z7347,Z2412,Z2412⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z772 u80 80),Z4656,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1554 27),Z5504,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2586,(R (R Z7593 u21 21) u85 85),Z2586,Z2586⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3752,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1036 u68 68),Z5025,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1961 37),Z6926,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2778 u38 38),(R (R Z7778 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z4156,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1236,Z5175,Z1236,Z1236⟩,⟨(R u37 Z2281 37),(R (R Z7202 u21 21) u85 85),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z2895⟩,⟨⟨(R u16 Z673 16),Z4434,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R (R Z1499 u85 85) u89 89),Z5401,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2434,(R (R Z7381 u44 44) u108 108),Z2434,Z2434⟩,(R u64 Z3173 64)⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4700,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1596 91),Z5659,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2630,Z7633,Z2630,Z2630⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1132,Z5065,Z1132,Z1132⟩,⟨(R u101 Z2000 101),Z6976,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2805 u102 102),(R (R Z7800 u44 44) u108 108),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z495,Z4210,Z495,Z495⟩,⟨(R Z1331 u25 25),Z5208,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2341,(R (R Z7250 u44 44) u108 108),Z2341,Z2341⟩,(R u121 Z2942 121)⟩,⟨⟨Z691,Z4506,Z691,Z691⟩,⟨Z1515,Z5417,Z1515,Z1515⟩,⟨(R (R Z2485 u80 80) u128 128),Z7510,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3211⟩,⟨⟨Z906,Z4906,Z906,Z906⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5736,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u36 Z2655 36),Z7673,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3491⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3891,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1167,Z5091,Z1167,Z1167⟩,⟨Z2124,Z7006,Z2124,Z2124⟩,⟨Z2845,Z7843,Z2845,Z2845⟩⟩,⟨⟨(R u91 Z541 91),Z4272,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1390 91),Z5315,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2371,Z7287,Z2371,Z2371⟩,(R u121 Z2977 121)⟩,⟨⟨Z724,Z4552,Z724,Z724⟩,⟨Z1536,Z5460,Z1536,Z1536⟩,⟨Z2563,Z7555,Z2563,Z2563⟩,(R u64 Z3271 64)⟩,⟨⟨Z932,Z4946,Z932,Z932⟩,⟨Z1791,Z5812,Z1791,Z1791⟩,⟨Z2678,(R (R Z7714 u44 44) u108 108),Z2678,Z2678⟩,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27198 ok27198)
