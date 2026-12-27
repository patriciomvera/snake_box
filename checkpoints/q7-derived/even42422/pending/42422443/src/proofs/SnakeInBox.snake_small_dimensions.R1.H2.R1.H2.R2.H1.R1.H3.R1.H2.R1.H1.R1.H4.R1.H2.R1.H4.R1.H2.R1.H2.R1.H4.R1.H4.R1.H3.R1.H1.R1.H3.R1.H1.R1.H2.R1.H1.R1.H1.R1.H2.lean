import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s32056 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 141304358985967) (lf 9445525683944693301274) (lf 155655)) (node (lf 864779649745649816) (lf 1135014319085289502) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197744817) (lf 9150593959243499175976) (lf 141300197744817) (lf 141300197744817)) (node (lf 106390194929469984315408416) (lf 108856349327368) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 918828891447050372) (lf 3326221) (lf 792723700276658212) (lf 918828891447050372)) (node (lf 57727649128457) (lf 1026927929907249210) (lf 57727649128457) (lf 57727649128457)) (node (lf 647235) (lf 9298194964217533874272) (lf 647235) (lf 647235)) (node (lf 57731139051561) (lf 720652910756888588) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7822122132367603810436) (lf 3195205) (lf 14764703812) (lf 7822122132367603810436)) (node (lf 1071961176731410598) (lf 1117019164512288870) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698569875) (lf 1112497971423395888) (lf 14698569875) (lf 14698569875)) (node (lf 1144045712696787118) (lf 9445732841830971326476) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10478164982626875818004) (lf 3539325) (lf 127550328864848) (lf 10478164982626875818004)) (node (lf 1564823) (lf 8486403079600620503068) (lf 1564823) (lf 1564823)) (node (lf 53332555767885) (lf 78069889089544) (lf 53332555767885) (lf 53332555767885)) (node (lf 16443547829) (lf 999877188910710798) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597587) (lf 8658083961) (lf 8781641055673546145818) (lf 1597587)) (node (lf 29140078370853) (lf 1026927928699289640) (lf 29140078370853) (lf 29140078370853)) (node (lf 1859779) (lf 9150611975841031946284) (lf 1859779) (lf 1859779)) (node (lf 55531981545509) (lf 129749620490248) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1006739465) (lf 3293467) (lf 990882084149657636) (lf 1006739465)) (node (lf 1044931881915957412) (lf 963880284506996808) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1925315) (lf 120958292295688) (lf 1925315) (lf 1925315)) (node (lf 1117020816129425576) (lf 96766418878476) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10671546503) (lf 3391829) (lf 15570108496) (lf 10671546503)) (node (lf 4362477609) (lf 7822131141761518780444) (lf 4362477609) (lf 4362477609)) (node (lf 52232775721043) (lf 2023512) (lf 52232775721043) (lf 52232775721043)) (node (lf 8657936465) (lf 87970459942926) (lf 8657936465) (lf 8657936465))) (node (node (lf 990879889489035404) (lf 900827138058944536) (lf 1071984262045827160) (lf 990879889489035404)) (node (lf 12953526453) (lf 9371954881531346681884) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811344076) (lf 1044916484389896200) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 113643749955258445145505848) (lf 8781343814799604269076) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 11074183301) (lf 141304359002337) (lf 10738139168) (lf 11074183301)) (node (lf 99517145063557) (lf 1116999921515298860) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466154191170060422) (lf 9371846814931498893376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1062977070778040484) (lf 5903597691702104670220) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 3288604681) (lf 3522857) (lf 130853695766576) (lf 3288604681)) (node (lf 3020201997) (lf 1026937276360065108) (lf 3020201997) (lf 3020201997)) (node (lf 14832738445) (lf 990890333708189708) (lf 14832738445) (lf 14832738445)) (node (lf 8389501035) (lf 122055186694156) (lf 8389501035) (lf 8389501035))) (node (node (lf 828750302635278484) (lf 3514795) (lf 130856782774366) (lf 828750302635278484)) (node (lf 1482931) (lf 9150341751067296202780) (lf 1482931) (lf 1482931)) (node (lf 48934106603545) (lf 135805658841168) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007267) (lf 8560027918612425900046) (lf 2007267) (lf 2007267))) (node (node (lf 122608365609119) (lf 878297595318222876) (lf 122608365609119) (lf 122608365609119)) (node (lf 104466155454618) (lf 7895981169550786134046) (lf 104466155454618) (lf 104466155454618)) (node (lf 123710025162911) (lf 1044923081459761160) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980598971) (lf 792714904183635988) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2751537159) (lf 3195139) (lf 1153009474127659040) (lf 2751537159)) (node (lf 11342766243) (lf 878307492533633076) (lf 11342766243) (lf 11342766243)) (node (lf 57730333745221) (lf 9298167929425630068808) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266394278) (lf 666609716033650700) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 46732801155093) (lf 3408183) (lf 999895880608383024) (lf 46732801155093)) (node (lf 1062946280693858444) (lf 1035951072684589152) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893165199) (lf 16577151002) (lf 13893165199) (lf 13893165199)) (node (lf 1135037413527748780) (lf 76971720179724) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 8043492070650799079562) (lf 3482023) (lf 127550328864836) (lf 8043492070650799079562)) (node (lf 516153) (lf 9371729701549977747484) (lf 516153) (lf 516153)) (node (lf 6241869907) (lf 9395339272) (lf 6241869907) (lf 6241869907)) (node (lf 8121131093) (lf 122055320911886) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214830105) (lf 1134992877333479452) (lf 2214830105) (lf 2214830105)) (node (lf 17114341567) (lf 7822257249148155150376) (lf 17114341567) (lf 17114341567)) (node (lf 53332690018385) (lf 96762392346632) (lf 53332690018385) (lf 53332690018385)) (node (lf 139105067180253) (lf 81369766690836) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 1138821) (lf 140204578824383) (lf 120956614574106) (lf 1138821)) (node (lf 1008911880453062808) (lf 878297596123529256) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197695649) (lf 9150620980841263448104) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345474209) (lf 122052099473416) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 3154370575) (lf 3227925) (lf 8781442902787499622436) (lf 3154370575)) (node (lf 89464347826474012186542088) (lf 900825487919087680) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 876635) (lf 9372081032898448162936) (lf 876635) (lf 876635)) (node (lf 66527500509225) (lf 8117288045344570212364) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7822230220957885309060) (lf 3342661) (lf 15972810820) (lf 7822230220957885309060)) (node (lf 1071961176664227982) (lf 1144050654123114616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133264076869) (lf 135801497911344) (lf 51133264076869) (lf 51133264076869)) (node (lf 8657952877) (lf 8781713105571002810380) (lf 8657952877) (lf 8657952877))) (node (node (lf 88521223397517) (lf 3441023) (lf 999920069864292432) (lf 88521223397517)) (node (lf 9076653869361316282518) (lf 8265096193911231774748) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718556701) (lf 990869989521211400) (lf 68725718556701) (lf 68725718556701)) (node (lf 974951) (lf 990869989521817614) (lf 974951) (lf 974951)))) (node (node (node (lf 872488965) (lf 8658083905) (lf 738678304382681120) (lf 872488965)) (node (lf 88253503491431971867082756) (lf 1116999921246863400) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 9150611976940543574062) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 64328745918533) (lf 129749620555784) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 2214715401) (lf 3522845) (lf 1153011673150914596) (lf 2214715401)) (node (lf 3959808045) (lf 1026930679290298440) (lf 3959808045) (lf 3959808045)) (node (lf 8634058124478226382986) (lf 130853897093128) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1925227) (lf 792710506137124876) (lf 1925227) (lf 1925227))) (node (node (lf 1253401) (lf 3211609) (lf 14764703832) (lf 1253401)) (node (lf 106114751783085) (lf 9150296715071022415900) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511405016791359471638) (lf 16577708126) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8657903665) (lf 8117288046444081840142) (lf 8657903665) (lf 8657903665))) (node (node (lf 52229017165839) (lf 1026904287253135384) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953526441) (lf 9371972895929856196636) (lf 12953526441) (lf 12953526441)) (node (lf 9298154428528259072156) (lf 792718200033984520) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1153058410315284712) (lf 720657309608706068) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 2617319431) (lf 141304358772929) (lf 129753110380576) (lf 2617319431)) (node (lf 125906229502117) (lf 878307492130979886) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 9372062987713613070400) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 639588117464072204) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3309867) (lf 96762929381424) (lf 1204243)) (node (lf 59926672416805) (lf 1135023663659057236) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465223) (lf 1071955127001006092) (lf 5436465223) (lf 5436465223)) (node (lf 68726792429613) (lf 140746884644876) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 101165808427158) (lf 3539301) (lf 140753327095916) (lf 101165808427158)) (node (lf 1482805) (lf 7822194192156302082076) (lf 1482805) (lf 1482805)) (node (lf 66526426882073) (lf 135805256138840) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023651) (lf 7305703364793423233038) (lf 2023651) (lf 2023651))) (node (node (lf 122608365592719) (lf 900805696709787676) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564735) (lf 9371846796239801221150) (lf 1564735) (lf 1564735)) (node (lf 140202699579551) (lf 11006148616) (lf 140202699579551) (lf 140202699579551)) (node (lf 16846250171) (lf 9932767252) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4899282953) (lf 3318163) (lf 8707854082677108604960) (lf 4899282953)) (node (lf 11745419427) (lf 1008913530995081268) (lf 11745419427) (lf 11745419427)) (node (lf 48933703852041) (lf 9298185943824139583560) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 8707529812508821061644) (lf 1908841) (lf 1908841))) (node (node (lf 83418980840614172431630340) (lf 3522871) (lf 990888681219489840) (lf 83418980840614172431630340)) (node (lf 7449468967) (lf 1135030264486920288) (lf 7449468967) (lf 7449468967)) (node (lf 6510223439) (lf 12013797408) (lf 6510223439) (lf 6510223439)) (node (lf 8523735143) (lf 1062926485121794060) (lf 8523735143) (lf 8523735143))) (node (node (lf 1286173) (lf 3408249) (lf 1062977062656868420) (lf 1286173)) (node (lf 516119) (lf 7379535384781250838556) (lf 516119) (lf 516119)) (node (lf 14967087323) (lf 76971719622664) (lf 14967087323) (lf 14967087323)) (node (lf 8389566517) (lf 140747018862606) (lf 8389566517) (lf 8389566517))) (node (node (lf 6509830169) (lf 878297595452440606) (lf 6509830169) (lf 6509830169)) (node (lf 12819226783) (lf 7822320299542938452008) (lf 12819226783) (lf 12819226783)) (node (lf 70925010329633) (lf 1062946276330831880) (lf 70925010329633) (lf 70925010329633)) (node (lf 139104664527069) (lf 9445732846229017837588) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1138823) (lf 9445881521099733975230) (lf 130852219371546) (lf 1138823)) (node (lf 811043) (lf 900812293779554344) (lf 811043) (lf 811043)) (node (lf 1153027620231119008) (lf 8412616112101741101100) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 140752589668512) (lf 108857020432392) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 9961593105864873598982) (lf 3375385) (lf 120957285662756) (lf 9961593105864873598982)) (node (lf 128104447402149) (lf 1008913531800387648) (lf 128104447402149) (lf 128104447402149)) (node (lf 1794253) (lf 135800423710728) (lf 1794253) (lf 1794253)) (node (lf 136904835915977) (lf 8781370831999322030092) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5838675991) (lf 3260743) (lf 120959567364166) (lf 5838675991)) (node (lf 3288719401) (lf 7822320290746845429784) (lf 3288719401) (lf 3288719401)) (node (lf 102762974726248130400632852) (lf 1071955129416925232) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449944145) (lf 81373390077966) (lf 7449944145) (lf 7449944145))) (node (node (lf 88521223348365) (lf 878287699444989976) (lf 1153043558988234832) (lf 88521223348365)) (node (lf 3825639449) (lf 9371900838335818137628) (lf 3825639449) (lf 3825639449)) (node (lf 105181121517887267174711324) (lf 1152999578522468360) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2023655) (lf 9445723835731228196878) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1409392645) (lf 70926889590849) (lf 792721499911225376) (lf 1409392645)) (node (lf 95119098552483) (lf 878300894926897196) (lf 95119098552483) (lf 95119098552483)) (node (lf 56630687899719) (lf 9371846811632964010042) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307766132963) (lf 1044957166320730120) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 5436088335) (lf 3178789) (lf 11811717168) (lf 5436088335)) (node (lf 1342130966160048162) (lf 1117002671837872200) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5436448781) (lf 1112477078286237708) (lf 5436448781) (lf 5436448781)) (node (lf 876643) (lf 8707655913298387664908) (lf 876643) (lf 876643))) (node (node (lf 84626873552489231146975240) (lf 3277149) (lf 17180917848) (lf 84626873552489231146975240)) (node (lf 864788446912544936) (lf 6420223628153316507676) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1108007568553951430) (lf 135805524607044) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13577299093589848621104) (lf 8781370833098833657870) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 88521357615255) (lf 1144021517937393688) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711622825) (lf 9298275991627431346204) (lf 16711622825) (lf 16711622825)) (node (lf 53332690001951) (lf 999883785980035080) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153058410315186360) (lf 8707583860102396117012) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 4764852231) (lf 141303956119745) (lf 1044923081460056096) (lf 4764852231)) (node (lf 8412490009117514285188) (lf 1008913530592428078) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874311) (lf 9371900862525073948744) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777123) (lf 8117206980551277395980) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14161191059) (lf 3440943) (lf 891809488611885104) (lf 14161191059)) (node (lf 97318390243469) (lf 1026938372113596502) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 1112485874513608718) (lf 6375989319) (lf 6375989319)) (node (lf 139104127590573) (lf 990868890010025996) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 50031738707987) (lf 3539303) (lf 1044943972181000260) (lf 50031738707987)) (node (lf 93091568007182266614972436) (lf 9297933718055750565916) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526426865689) (lf 1112516666208354398) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056371) (lf 8560081961807954444302) (lf 2056371) (lf 2056371))) (node (node (lf 8191210140627843104910) (lf 954870333855924252) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523358271) (lf 8412724190796216795166) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161129118) (lf 990882084149297160) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889492573) (lf 127553281785876) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1171595) (lf 3383707) (lf 9445732852826087604256) (lf 1171595)) (node (lf 15503515783) (lf 1116999922052169780) (lf 15503515783) (lf 15503515783)) (node (lf 1646790) (lf 9372062992111659581512) (lf 1646790) (lf 1646790)) (node (lf 8121032807) (lf 693631313797922828) (lf 8121032807) (lf 8121032807))) (node (node (lf 117110136283283) (lf 3350935) (lf 8781650074967428808752) (lf 117110136283283)) (node (lf 97318524477583) (lf 1035953271707844708) (lf 97318524477583) (lf 97318524477583)) (node (lf 794705) (lf 135800424103968) (lf 794705) (lf 794705)) (node (lf 131407411994799) (lf 1044912086343942156) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 15944730714125) (lf 3506553) (lf 1044943972181082182) (lf 15944730714125)) (node (lf 1564857) (lf 8486340029205837201436) (lf 1564857) (lf 1564857)) (node (lf 14967070931) (lf 1062926485121237000) (lf 14967070931) (lf 14967070931)) (node (lf 16980582645) (lf 1062927584633323534) (lf 16980582645) (lf 16980582645))) (node (node (lf 123705863954589) (lf 900827138461597726) (lf 123705863954589) (lf 123705863954589)) (node (lf 1581121) (lf 9150485872852442087464) (lf 1581121) (lf 1581121)) (node (lf 70925010313297) (lf 655368) (lf 70925010313297) (lf 70925010313297)) (node (lf 1153060609606910172) (lf 90170288537626) (lf 1153060609606910172) (lf 1153060609606910172))))) (node (node (node (node (lf 1204363) (lf 70927023841401) (lf 8781541976481743814682) (lf 1204363)) (node (lf 1017911383462019235) (lf 963877533915988008) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 565315) (lf 8265105209906579554348) (lf 565315) (lf 565315)) (node (lf 15772475619) (lf 1044943972181000200) (lf 15772475619) (lf 15772475619))) (node (node (lf 927828394254614662) (lf 3522841) (lf 140748495257636) (lf 927828394254614662)) (node (lf 128105521160357) (lf 1116999922857476160) (lf 128105521160357) (lf 128105521160357)) (node (lf 1794255) (lf 1466376) (lf 1794255) (lf 1794255)) (node (lf 136904835899561) (lf 7305649320498383061004) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10671562903) (lf 3260747) (lf 130855172161606) (lf 10671562903)) (node (lf 3288703017) (lf 6198817663272125448220) (lf 3288703017) (lf 3288703017)) (node (lf 134154714497172) (lf 655411) (lf 134154714497172) (lf 134154714497172)) (node (lf 7449747505) (lf 693632413846421518) (lf 7449747505) (lf 7449747505))) (node (node (lf 720662262378037388) (lf 878297595049787416) (lf 1071986461069115472) (lf 720662262378037388)) (node (lf 8120705081) (lf 8412724189696705167388) (lf 8120705081) (lf 8120705081)) (node (lf 123709890928797) (lf 891794094777597960) (lf 123709890928797) (lf 123709890928797)) (node (lf 113643749955258445950943320) (lf 8781713106670514438158) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 4630683653) (lf 8658034753) (lf 8781442900588476366880) (lf 4630683653)) (node (lf 125906229436579) (lf 1008913530458210348) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 9150611983537613340730) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307766132901) (lf 1153049056546455560) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5435924489) (lf 3375401) (lf 120958090969136) (lf 5435924489)) (node (lf 1417261) (lf 963886881576763476) (lf 1417261) (lf 1417261)) (node (lf 7315628109) (lf 16577036300) (lf 7315628109) (lf 7315628109)) (node (lf 16040943843) (lf 108861046964236) (lf 16040943843) (lf 16040943843))) (node (node (lf 84628054252200188107210760) (lf 3277151) (lf 130856648556636) (lf 84628054252200188107210760)) (node (lf 105564995944616) (lf 7822176177757792567324) (lf 105564995944616) (lf 105564995944616)) (node (lf 9076798001593970114710) (lf 12013207632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958563) (lf 738668408778031118) (lf 958563) (lf 958563))) (node (node (lf 88521357582479) (lf 756690503801831452) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341787) (lf 7822176178857304195102) (lf 4228341787) (lf 4228341787)) (node (lf 105784551419033653416149022) (lf 87965493886984) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8523833403) (lf 738671708118220820) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13355835527) (lf 1157564759124213952) (lf 990879885126402080) (lf 13355835527)) (node (lf 1368103) (lf 1116999921649516590) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 9150548940839411433544) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608413863) (lf 9445372553860781031436) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1220629) (lf 3473717) (lf 8781541988576371720240) (lf 1220629)) (node (lf 96768634421388) (lf 1135024766928781398) (lf 96768634421388) (lf 96768634421388)) (node (lf 6375989263) (lf 12013699092) (lf 6375989263) (lf 6375989263)) (node (lf 1135037413930598572) (lf 8560181039900245147660) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 87421711769747) (lf 3342701) (lf 120952453726276) (lf 87421711769747)) (node (lf 1098979476296319140) (lf 8264925057125391384604) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426767385) (lf 666609712007053320) (lf 66526426767385) (lf 66526426767385)) (node (lf 9224480056518695862450) (lf 108861181181966) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214846493) (lf 1026906486276390940) (lf 2214846493) (lf 2214846493)) (node (lf 8523341871) (lf 7822194198753371848744) (lf 8523341871) (lf 8523341871)) (node (lf 53332690051161) (lf 1153011673150554120) (lf 53332690051161) (lf 53332690051161)) (node (lf 14020102025499227553884) (lf 81369229721620) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 9887797121271134789636) (lf 3326217) (lf 96768029491236) (lf 9887797121271134789636)) (node (lf 26940786647049) (lf 900827140340645946) (lf 26940786647049) (lf 26940786647049)) (node (lf 1900745) (lf 9298185950421209350228) (lf 1900745) (lf 1900745)) (node (lf 8121032805) (lf 8781343810401557757964) (lf 8121032805) (lf 8121032805))) (node (node (lf 117110136316053) (lf 3473729) (lf 9445804919216218685488) (lf 117110136316053)) (node (lf 131403519221903) (lf 1135032463510175844) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698586323) (lf 98417297195044) (lf 14698586323) (lf 14698586323)) (node (lf 140203773255855) (lf 8560280119092047478796) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 51129505521685) (lf 3375485) (lf 8560280150977884684358) (lf 51129505521685)) (node (lf 1564851) (lf 7379562406379015110684) (lf 1564851) (lf 1564851)) (node (lf 16846119067) (lf 720654007852449800) (lf 16846119067) (lf 16846119067)) (node (lf 16980549861) (lf 8191246159524894654478) (lf 16980549861) (lf 16980549861))) (node (node (lf 106113677893785) (lf 1026907585788018718) (lf 106113677893785) (lf 106113677893785)) (node (lf 11806492703664705503264) (lf 9150539916047970631720) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 53332287299617) (lf 15570108424) (lf 53332287299617) (lf 53332287299617)) (node (lf 70927023726687) (lf 792718202181648410) (lf 70927023726687) (lf 70927023726687)))))) (node (node (node (node (node (lf 286739) (lf 141304358887647) (lf 10335322138) (lf 286739)) (node (lf 1008894837821505688) (lf 1144001176099864606) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197744801) (lf 9298167911833444024360) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345490653) (lf 5369266184) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 918828892453707914) (lf 3211535) (lf 8117360116132747804708) (lf 918828892453707914)) (node (lf 89462576903014139050622984) (lf 1116999922454822970) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 745551) (lf 9298276029010826690656) (lf 745551) (lf 745551)) (node (lf 8121032777) (lf 7305631306099873546252) (lf 8121032777) (lf 8121032777))) (node (node (lf 7822230220957885309074) (lf 3227973) (lf 14898937924) (lf 7822230220957885309074)) (node (lf 1071953480082833550) (lf 1135033563021803622) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8043744303020015894674) (lf 98418102501424) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1144045712428351662) (lf 8707908114877520871436) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10478164982626875817996) (lf 3359103) (lf 129749620555856) (lf 10478164982626875817996)) (node (lf 2023615) (lf 9150485866255372320796) (lf 2023615) (lf 2023615)) (node (lf 68725987057749) (lf 891790796242665480) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443416757) (lf 1044913185855504398) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597603) (lf 70927023808609) (lf 8781713113267584204826) (lf 1597603)) (node (lf 55528357437477) (lf 1035920282600914984) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042054213) (lf 9150620983040286703660) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930430971973) (lf 140746078945288) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 2214715405) (lf 3326235) (lf 999889283538616356) (lf 2214715405)) (node (lf 1044936279962468516) (lf 1008916277022687304) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1925339) (lf 127555362160648) (lf 1925339) (lf 1925339)) (node (lf 1049465172316979368) (lf 792710504794947596) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14429708439) (lf 3359063) (lf 15838576720) (lf 14429708439)) (node (lf 401449) (lf 7895918118056491204636) (lf 401449) (lf 401449)) (node (lf 52232775721031) (lf 14765416540) (lf 52232775721031) (lf 52232775721031)) (node (lf 8657936433) (lf 720654010268516366) (lf 8657936433) (lf 8657936433))) (node (node (lf 1302559) (lf 954870333587488792) (lf 1153049056546455640) (lf 1302559)) (node (lf 12416622761) (lf 8486529180390187106332) (lf 12416622761) (lf 12416622761)) (node (lf 8265136760400524181660) (lf 1062930883167813640) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141303956283625) (lf 6051252713483388846100) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1105927) (lf 141304359002305) (lf 120957017227296) (lf 1105927)) (node (lf 125906229469349) (lf 1135014320024813612) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 9150593972437638709312) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1099005867797004452) (lf 6051171644292049518604) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 5436088329) (lf 3162411) (lf 140749300564016) (lf 5436088329)) (node (lf 7315234853) (lf 1035944475614822484) (lf 7315234853) (lf 7315234853)) (node (lf 15906480269) (lf 1044933529236733964) (lf 15906480269) (lf 15906480269)) (node (lf 8389501029) (lf 127552744914956) (lf 8389501029) (lf 8389501029))) (node (node (lf 87971199107220) (lf 3375461) (lf 140752387571806) (lf 87971199107220)) (node (lf 1532083) (lf 9297915703657241051164) (lf 1532083) (lf 1532083)) (node (lf 53332287348809) (lf 140749501890640) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007251) (lf 8707601871202370748430) (lf 2007251) (lf 2007251))) (node (node (lf 105014032031887) (lf 878300893853155356) (lf 105014032031887) (lf 105014032031887)) (node (lf 137451705688242) (lf 8264916051025648255006) (lf 137451705688242) (lf 137451705688242)) (node (lf 140202833862815) (lf 1062937480237678600) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114816747) (lf 8117360107336654782484) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4899020807) (lf 3227907) (lf 990879885126467616) (lf 4899020807)) (node (lf 11745435815) (lf 900827139937992756) (lf 11745435815) (lf 11745435815)) (node (lf 48933166948361) (lf 9371954905720602493000) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076843046387410583718) (lf 666609716570521612) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 46732801187861) (lf 3424567) (lf 1044931877553176624) (lf 46732801187861)) (node (lf 1433647) (lf 1117015862219309152) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1112516661644951578) (lf 16040845519) (lf 16040845519)) (node (lf 1957999) (lf 990868890010124300) (lf 1957999) (lf 1957999))) (node (node (lf 8043618172539944263818) (lf 3391859) (lf 129749620555844) (lf 8043618172539944263818)) (node (lf 466983) (lf 7379508363183486566428) (lf 466983) (lf 466983)) (node (lf 8255152219) (lf 76970377445384) (lf 8255152219) (lf 8255152219)) (node (lf 8121131061) (lf 127552879132686) (lf 8121131061) (lf 8121131061))) (node (node (lf 4362346525) (lf 1135014318951071772) (lf 4362346525) (lf 4362346525)) (node (lf 12819325103) (lf 8264979106917989695528) (lf 12819325103) (lf 12819325103)) (node (lf 70925010329689) (lf 96762929217544) (lf 70925010329689) (lf 70925010329689)) (node (lf 141304224719085) (lf 990873288056635412) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1204357) (lf 140203773386943) (lf 122056126218266) (lf 1204357)) (node (lf 1335331) (lf 878300894658461736) (lf 1335331) (lf 1335331)) (node (lf 141300197630113) (lf 7379562415175108132908) (lf 141300197630113) (lf 141300197630113)) (node (lf 140752589668572) (lf 127550328700936) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 5301854223) (lf 3277077) (lf 11006410788) (lf 5301854223)) (node (lf 89464347826477860678582280) (lf 900827140743299136) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12175328519692063703106) (lf 98415686025224) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 136904835916005) (lf 8191075021639542636556) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1237015) (lf 3162439) (lf 17180917828) (lf 1237015)) (node (lf 1450033) (lf 1144050657881211000) (lf 1450033) (lf 1450033)) (node (lf 51133264076821) (lf 990890336124108848) (lf 51133264076821) (lf 51133264076821)) (node (lf 7449976913) (lf 9445795892225754628108) (lf 7449976913) (lf 7449976913))) (node (node (lf 121506840682651) (lf 3473791) (lf 1044956066809086032) (lf 121506840682651)) (node (lf 1515577) (lf 8412670146501176623132) (lf 1515577) (lf 1515577)) (node (lf 105181121531399715726983244) (lf 1044913185854963720) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 974935) (lf 999877188910776334) (lf 974935) (lf 974935)))) (node (node (node (lf 1409359877) (lf 70927023611969) (lf 8707601881097975398432) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 1135014319756378152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 7822320306140008218676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930162274341) (lf 1044956066809085960) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 3288457225) (lf 3359007) (lf 1071946878650351652) (lf 3288457225)) (node (lf 3959791651) (lf 1035937874786959432) (lf 3959791651) (lf 3959791651)) (node (lf 1679437) (lf 140749501890568) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 8117360102938608271372) (lf 7449976939) (lf 7449976939))) (node (node (lf 18143619751945) (lf 3227993) (lf 15570108504) (lf 18143619751945)) (node (lf 106114751783081) (lf 9297870667660967264284) (lf 106114751783081) (lf 106114751783081)) (node (lf 122609976631495) (lf 16577790056) (lf 122609976631495) (lf 122609976631495)) (node (lf 7047094321) (lf 8191075022739054264334) (lf 7047094321) (lf 7047094321))) (node (node (lf 52228882915343) (lf 1035935126880305176) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526425) (lf 9150620974244193681436) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976408625308) (lf 10334978056) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445854497302812360888) (lf 720657310145576980) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4764803079) (lf 141304224751841) (lf 130852622024736) (lf 4764803079)) (node (lf 125906229436549) (lf 900827139535339566) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259987013) (lf 9372081002112122585152) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616135) (lf 7305550241306580729868) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1812111379) (lf 3326251) (lf 1044931877553078320) (lf 1812111379)) (node (lf 59926672416781) (lf 1135023667417153620) (lf 59926672416781) (lf 59926672416781)) (node (lf 6376005711) (lf 1153019920293822476) (lf 6376005711) (lf 6376005711)) (node (lf 110016824868412175078228012) (lf 891789696731480076) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 101165808427156) (lf 3359079) (lf 140753461313646) (lf 101165808427156)) (node (lf 31339638464533) (lf 8412490002516081475612) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769429) (lf 135805658841176) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023603) (lf 792711605111881742) (lf 2023603) (lf 2023603))) (node (node (lf 7010483411371519295630) (lf 900805692213452828) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592315) (lf 8265096195010743402526) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194702) (lf 90164517175304) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16846119099) (lf 9932832788) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 40134926082057) (lf 3326211) (lf 9445723845626832846880) (lf 40134926082057)) (node (lf 15503515811) (lf 1026919680415924276) (lf 15503515811) (lf 15503515811)) (node (lf 57729796874249) (lf 9371972920119112007752) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274597) (lf 6051225687487578062860) (lf 7047274597) (lf 7047274597))) (node (node (lf 83418980840616371454885892) (lf 3359035) (lf 1071953475720118320) (lf 83418980840616371454885892)) (node (lf 7449600047) (lf 1144037459983581280) (lf 7449600047) (lf 7449600047)) (node (lf 663631) (lf 10738393120) (lf 663631) (lf 663631)) (node (lf 7449927727) (lf 1071933684510752780) (lf 7449927727) (lf 7449927727))) (node (node (lf 18143888236565) (lf 3424633) (lf 1071984262045827140) (lf 18143888236565)) (node (lf 319511) (lf 7822257242551085383708) (lf 319511) (lf 319511)) (node (lf 14832853203) (lf 990868890009567240) (lf 14832853203) (lf 14832853203)) (node (lf 7852564565) (lf 891790796243107854) (lf 7852564565) (lf 7852564565))) (node (node (lf 53330676293657) (lf 878300893987373086) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325167) (lf 8265042157312772997160) (lf 17114325167) (lf 17114325167)) (node (lf 53332555800657) (lf 1071953475719790600) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445872513900345131228) (lf 87971265249306) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1204359) (lf 9445881518900173848766) (lf 140747824168986) (lf 1204359)) (node (lf 11208532131) (lf 900827139132686376) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620231053472) (lf 9150485875051465343020) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 140752589652128) (lf 108857557303304) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 113811198697607) (lf 3408153) (lf 127554355527716) (lf 113811198697607)) (node (lf 128104984289447) (lf 1026926277485690944) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925325) (lf 98417296834568) (lf 1925325) (lf 1925325)) (node (lf 136904835915945) (lf 9445453618654073847820) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5838659603) (lf 3162443) (lf 122059079008326) (lf 5838659603)) (node (lf 4362477615) (lf 8265042148516679974936) (lf 4362477615) (lf 4362477615)) (node (lf 134155184283858) (lf 1466436) (lf 134155184283858) (lf 134155184283858)) (node (lf 7449944113) (lf 8707529813608332689422) (lf 7449944113) (lf 7449944113))) (node (node (lf 121506840682645) (lf 878288798956634136) (lf 1062977062656868432) (lf 121506840682645)) (node (lf 8120639541) (lf 8265105201110486532124) (lf 8120639541) (lf 8120639541)) (node (lf 105181121531399715324264476) (lf 720657306387382280) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2023639) (lf 8707863079980758712334) (lf 2023639) (lf 2023639)))) (node (node (node (lf 2483134469) (lf 8658067553) (lf 792721500716531744) (lf 2483134469)) (node (lf 99517145063587) (lf 878307491996762156) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217821735768226848834) (lf 8265096210403906191418) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 128108474425509) (lf 1062971565098647560) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 5436219407) (lf 3227941) (lf 108863462883376) (lf 5436219407)) (node (lf 1342130966965370924) (lf 1135017070347386952) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6241755205) (lf 806241099718197260) (lf 6241755205) (lf 6241755205)) (node (lf 16040960235) (lf 8781442889593360089100) (lf 16040960235) (lf 16040960235))) (node (node (lf 84628054144109948558278664) (lf 3342685) (lf 122060555403356) (lf 84628054144109948558278664)) (node (lf 97318457409704) (lf 6862945485923151052828) (lf 97318457409704) (lf 97318457409704)) (node (lf 1108007568553951382) (lf 135805658841156) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13577380159482652917808) (lf 9445453619753585475598) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 88521357615247) (lf 711654512359882780) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622809) (lf 9372062967922403770396) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701855) (lf 738678302235164680) (lf 69825498701855) (lf 69825498701855)) (node (lf 2056315) (lf 8781370836397368541204) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764917767) (lf 1157564759124410592) (lf 1062937480237973536) (lf 4764917767)) (node (lf 8412526037914533249156) (lf 1026916381881040942) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453641) (lf 8265105225299742343240) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608643271) (lf 8190993956846249820172) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10403111059) (lf 3522863) (lf 891809489148756016) (lf 10403111059)) (node (lf 130304007577765) (lf 1026938375871692886) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 12013649934) (lf 7449731143) (lf 7449731143)) (node (lf 130307497500845) (lf 1044912086343778316) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10404368998033204142098) (lf 3178861) (lf 1062958370958917700) (lf 10404368998033204142098)) (node (lf 101716973625493) (lf 9371720694350722990108) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769417) (lf 1112519965414375528) (lf 66526963769417) (lf 66526963769417)) (node (lf 1859795) (lf 8707655914397899292686) (lf 1859795) (lf 1859795))) (node (node (lf 8191210140627843072142) (lf 963877533110681628) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341807) (lf 9298167906335885885470) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918370892693662) (lf 999889283538255880) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 114852675792889672658419804) (lf 129752305074196) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1269899) (lf 3178761) (lf 8707908125872637149216) (lf 1269899)) (node (lf 8486285992611741450374) (lf 1135014320561684532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15570903238) (lf 9372081006510169096264) (lf 15570903238) (lf 15570903238)) (node (lf 7047274569) (lf 693631314334793740) (lf 7047274569) (lf 7047274569))) (node (node (lf 99516339658901) (lf 3375425) (lf 8707908134668730171440) (lf 99516339658901)) (node (lf 131403519221927) (lf 1117018061242564708) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 1112518861070893088) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 1062926485121859596) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 51129237069845) (lf 3539321) (lf 1153030364848586822) (lf 51129237069845)) (node (lf 1515687) (lf 9150422815860589019164) (lf 1515687) (lf 1515687)) (node (lf 16846151899) (lf 1071933684510195720) (lf 16846151899) (lf 16846151899)) (node (lf 16712114405) (lf 1071934784022282254) (lf 16712114405) (lf 16712114405))) (node (node (lf 106113677910169) (lf 954870333990141982) (lf 106113677910169) (lf 106113677910169)) (node (lf 11806208975238511067168) (lf 9371846801737359360040) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 53332555735073) (lf 720904) (lf 53332555735073) (lf 53332555735073)) (node (lf 1139548161054703836) (lf 738675006653104154) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1335435) (lf 8658083965) (lf 990876586591518746) (lf 1335435)) (node (lf 1351717) (lf 1008898684836642856) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 9371909854331165917228) (lf 581699) (lf 581699)) (node (lf 15504007331) (lf 5906235400) (lf 15504007331) (lf 15504007331))) (node (node (lf 927837190347636870) (lf 3162395) (lf 90165322743844) (lf 927837190347636870)) (node (lf 128105521225897) (lf 1135014321366990912) (lf 128105521225897) (lf 128105521225897)) (node (lf 1925327) (lf 2023432) (lf 1925327) (lf 1925327)) (node (lf 128108474212521) (lf 738667310071709708) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10268893319) (lf 3293515) (lf 720976) (lf 10268893319)) (node (lf 4362477613) (lf 6346391615862070296604) (lf 4362477613) (lf 4362477613)) (node (lf 1098999269653364884) (lf 1466448) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8657936489) (lf 8707556835206096961550) (lf 8657936489) (lf 8657936489))) (node (node (lf 990879889489084564) (lf 878300893584719896) (lf 999920069864292440) (lf 990879889489084564)) (node (lf 3825541145) (lf 8486511165991677591580) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218653) (lf 81369229328392) (lf 139103322218653) (lf 139103322218653)) (node (lf 113643749955258445950943288) (lf 9445795893325266255886) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 4630814725) (lf 70926620958785) (lf 10737975328) (lf 4630814725)) (node (lf 99517413531813) (lf 1026915282369413164) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007083520135) (lf 9298276008120105762874) (lf 127007083520135) (lf 127007083520135)) (node (lf 134706081079461) (lf 1071986461069115400) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 3288604685) (lf 3408169) (lf 122057602613296) (lf 3288604685)) (node (lf 3288703013) (lf 1008922874092453972) (lf 3288703013) (lf 3288703013)) (node (lf 6241755149) (lf 98415686483980) (lf 6241755149) (lf 6241755149)) (node (lf 16846282987) (lf 9395896332) (lf 16846282987) (lf 16846282987))) (node (node (lf 84628054252200188107194376) (lf 3318163) (lf 140752253354076) (lf 84628054252200188107194376)) (node (lf 434227) (lf 8264898035527627112476) (lf 434227) (lf 434227)) (node (lf 53332287348821) (lf 127555362160720) (lf 53332287348821) (lf 53332287348821)) (node (lf 111830139851395718072385586) (lf 7305649321597894688782) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122606352326807) (lf 878294296783290396) (lf 122606352326807) (lf 122606352326807)) (node (lf 8254873627) (lf 8264898036627138740254) (lf 8254873627) (lf 8254873627)) (node (lf 105785658228184424664121374) (lf 87966299193352) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114833147) (lf 8781388850795878055956) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13355901063) (lf 1157564758855778496) (lf 999887084515360800) (lf 13355901063)) (node (lf 3154452519) (lf 1135014320159031342) (lf 3154452519) (lf 3154452519)) (node (lf 48933703852101) (lf 9371909869724328706120) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143526599) (lf 5903624713299868942348) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 29138736029715) (lf 3506485) (lf 9445624775231123537968) (lf 29138736029715)) (node (lf 129754184655012) (lf 1144031966183538774) (lf 129754184655012) (lf 129754184655012)) (node (lf 7449731087) (lf 98416223518740) (lf 7449731087) (lf 7449731087)) (node (lf 1067481769849749676) (lf 8707754992490189996044) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 102815008792731) (lf 3285391) (lf 127550328799300) (lf 102815008792731)) (node (lf 1098979476296319124) (lf 8412499009715336232988) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103971162662587912732344344) (lf 720652908340805640) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2007157) (lf 9530114062) (lf 2007157) (lf 2007157))) (node (node (lf 2214846489) (lf 1035935127148740636) (lf 2214846489) (lf 2214846489)) (node (lf 12953575611) (lf 8486276985408123666472) (lf 12953575611) (lf 12953575611)) (node (lf 53332690051153) (lf 11811553288) (lf 53332690051153) (lf 53332690051153)) (node (lf 14020102025498824900700) (lf 81369766592532) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 112711552835717) (lf 3178765) (lf 792723698934480932) (lf 112711552835717)) (node (lf 57727649128485) (lf 954870335869190202) (lf 57727649128485) (lf 57727649128485)) (node (lf 647245) (lf 9298167937122211463254) (lf 647245) (lf 647245)) (node (lf 7047258185) (lf 6051252709085342334988) (lf 7047258185) (lf 7047258185))) (node (node (lf 117110136348821) (lf 3522881) (lf 13288128580) (lf 117110136348821)) (node (lf 131403384938639) (lf 1144039659006836836) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 135800692539428) (lf 14295916691) (lf 14295916691)) (node (lf 1144045712696983758) (lf 8707854071681992327180) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 51129505521677) (lf 3391869) (lf 8781641079862801956934) (lf 51129505521677)) (node (lf 1466535) (lf 7896107269240841109532) (lf 1466535) (lf 1466535)) (node (lf 9224371956933029675162) (lf 738668406630367240) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549845) (lf 9445624756539425865742) (lf 16980549845) (lf 16980549845))) (node (node (lf 123705863938201) (lf 1026927928028200990) (lf 123705863938201) (lf 123705863938201)) (node (lf 96718788228421268019740704) (lf 9298113868637915480104) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010214945) (lf 15838576648) (lf 70925010214945) (lf 70925010214945)) (node (lf 115457138711704186634747966) (lf 792718202718519322) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141304358887615) (lf 10335420442) (lf 9518817198302440767492)) (node (lf 1008911880453079196) (lf 1144021518340046878) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115288670369) (lf 8486529186987256873000) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212065) (lf 5906137096) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 7527046286980775231620) (lf 3244303) (lf 8191147092427720228900) (lf 7527046286980775231620)) (node (lf 89464347826477860678582308) (lf 1135014320964337722) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 876623) (lf 9372063005305799114848) (lf 876623) (lf 876623)) (node (lf 8121032745) (lf 720652911562194956) (lf 8121032745) (lf 8121032745))) (node (node (lf 7822230218758660702340) (lf 3260741) (lf 15570108484) (lf 7822230218758660702340)) (node (lf 1071961176731410574) (lf 1144040762276560998) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1744981) (lf 135801497845808) (lf 1744981) (lf 1744981)) (node (lf 9372022478413690945710) (lf 8781695091172493295628) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10478164982626875768844) (lf 3383707) (lf 130849266401360) (lf 10478164982626875768844)) (node (lf 1368215) (lf 9298059818845317169180) (lf 1368215) (lf 1368215)) (node (lf 53332555767837) (lf 78070694395912) (lf 53332555767837) (lf 53332555767837)) (node (lf 991351) (lf 1062927584633421838) (lf 991351) (lf 991351)))) (node (node (node (lf 7158066364012550996100) (lf 70927023808577) (lf 6493992592248802672672) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 1035935127954047016) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681115943860034904130) (lf 8265042160611307880494) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 59930430971941) (lf 120952453791752) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 3288457229) (lf 3391773) (lf 1044925280483409956) (lf 3288457229)) (node (lf 1044936280432255142) (lf 1008916280780783688) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1794187) (lf 135805256138760) (lf 1794187) (lf 1794187)) (node (lf 1117020816129196200) (lf 7305703363693911605260) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14429642887) (lf 3408215) (lf 15972810832) (lf 14429642887)) (node (lf 532529) (lf 8264852999531353325596) (lf 532529) (lf 532529)) (node (lf 103367511432038939215151174) (lf 16577691740) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7315529777) (lf 720654011073822734) (lf 7315529777) (lf 7315529777))) (node (node (lf 18144022454287) (lf 963877532842246168) (lf 9445732885811436437596) (lf 18144022454287)) (node (lf 12416622745) (lf 9150611967044938924060) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811344028) (lf 1071938082556772360) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 136905641238713) (lf 87970862596116) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1006706695) (lf 141304358969569) (lf 122056528871456) (lf 1006706695)) (node (lf 125905424130181) (lf 1144021519279570988) (lf 125905424130181) (lf 125905424130181)) (node (lf 1646665) (lf 9371954901322555981888) (lf 1646665) (lf 1646665)) (node (lf 1099008066820260004) (lf 6493893502061884063756) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 5436219401) (lf 3244331) (lf 891809487940780080) (lf 5436219401)) (node (lf 7315234829) (lf 1117009265149542484) (lf 7315234829) (lf 7315234829)) (node (lf 129757137707148) (lf 1112516660705427468) (lf 129757137707148) (lf 129757137707148)) (node (lf 7315693613) (lf 129751768203276) (lf 7315693613) (lf 7315693613))) (node (node (lf 828750302635278484) (lf 3391845) (lf 130857453863016) (lf 828750302635278484)) (node (lf 1466531) (lf 6420241642551826022428) (lf 1466531) (lf 1466531)) (node (lf 66526963769431) (lf 120958292295768) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007219) (lf 96766553096206) (lf 2007219) (lf 2007219))) (node (node (lf 122606218076303) (lf 878304192388087836) (lf 122606218076303) (lf 122606218076303)) (node (lf 1126004372998078618) (lf 9371720695450234617886) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699612375) (lf 1153009474127265800) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114816731) (lf 9445525680646158417940) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 2751668233) (lf 3260675) (lf 999887084515426336) (lf 2751668233)) (node (lf 11342766215) (lf 954870335466537012) (lf 11342766215) (lf 11342766215)) (node (lf 57729259970569) (lf 8486529204579442917448) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 8117234002149041668108) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83417800140907063963435012) (lf 3473719) (lf 1062946276331094064) (lf 83417800140907063963435012)) (node (lf 3288719375) (lf 1117015865977405536) (lf 3288719375) (lf 3288719375)) (node (lf 14966972559) (lf 1112485875721568288) (lf 14966972559) (lf 14966972559)) (node (lf 7449960551) (lf 999876089399083020) (lf 7449960551) (lf 7449960551))) (node (node (lf 8043618171440365453450) (lf 3252619) (lf 1062971565098647620) (lf 8043618171440365453450)) (node (lf 466967) (lf 9150395794262824747036) (lf 466967) (lf 466967)) (node (lf 6241869851) (lf 891789696731021320) (lf 6241869851) (lf 6241869851)) (node (lf 8389566565) (lf 129751902421006) (lf 8389566565) (lf 8389566565))) (node (node (lf 53330676293661) (lf 1144021518205829148) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325087) (lf 9150422822457658785832) (lf 12819325087) (lf 12819325087)) (node (lf 70925010329681) (lf 990888681219162120) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224719069) (lf 1044916484390387732) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1335429) (lf 9445881521099734106334) (lf 127553684439066) (lf 1335429)) (node (lf 303139) (lf 878304193193394216) (lf 303139) (lf 303139)) (node (lf 869299194036617376) (lf 7822320301741961707564) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709958095008) (lf 129749620391944) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 5301985295) (lf 3293461) (lf 11006509092) (lf 5301985295)) (node (lf 89464347826477860678565896) (lf 954870336271843392) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1695949) (lf 98416222961672) (lf 1695949) (lf 1695949)) (node (lf 128108608659657) (lf 8560009903114404757516) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1677910035) (lf 3211591) (lf 13288210502) (lf 1677910035)) (node (lf 3288719405) (lf 1144052856904466556) (lf 3288719405) (lf 3288719405)) (node (lf 48933972254741) (lf 1112510066051481648) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449976881) (lf 9445804899425009385484) (lf 7449976881) (lf 7449976881))) (node (node (lf 86322065875085) (lf 3539327) (lf 1153042459476590672) (lf 86322065875085)) (node (lf 4362543157) (lf 9150539909450900865052) (lf 4362543157) (lf 4362543157)) (node (lf 105180088500219139439820828) (lf 1062927584632881160) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2040055) (lf 1044913185855569934) (lf 2040055) (lf 2040055)))) (node (node (node (lf 2483101701) (lf 8658067577) (lf 8781388857392947822624) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 1144021519011135528) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943859833552900) (lf 9371846808334429126708) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 107598678076773038304280644) (lf 1062970465587003400) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5435940873) (lf 3440927) (lf 8781641061171104284708) (lf 5435940873)) (node (lf 7181131823) (lf 1035937878545055816) (lf 7181131823) (lf 7181131823)) (node (lf 5436448837) (lf 1112467182681440268) (lf 5436448837) (lf 5436448837)) (node (lf 893035) (lf 8191147079233580695564) (lf 893035) (lf 893035))) (node (node (lf 48930482233365) (lf 3178845) (lf 15838576728) (lf 48930482233365)) (node (lf 106114751766697) (lf 9371657643955939688476) (lf 106114751766697) (lf 106114751766697)) (node (lf 118211661586583) (lf 15839158380) (lf 118211661586583) (lf 118211661586583)) (node (lf 13577380159482921549904) (lf 8560009904213916385294) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 86441664369572614550798350) (lf 1116999920173121560) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16711688377) (lf 9298194926834138529820) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 84667764260872) (lf 1826911) (lf 1826911)) (node (lf 1153058410315284664) (lf 8117288049742616723476) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1543626759) (lf 141304224751809) (lf 140748226822176) (lf 1543626759)) (node (lf 6641602578041397330052) (lf 954870335063883822) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 40136939708425) (lf 8265096218100487585864) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214782563847118798886) (lf 639588118269378572) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10134659219) (lf 3457325) (lf 1062946276330995760) (lf 10134659219)) (node (lf 59926403915789) (lf 1144030866671910996) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449747535) (lf 1153057303689166860) (lf 7449747535) (lf 7449747535)) (node (lf 139104127639781) (lf 76971183210508) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 32437673631771) (lf 3408231) (lf 108857020432452) (lf 32437673631771)) (node (lf 11363716797751741530148) (lf 8486276978811053899804) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332287332377) (lf 1112516666074136668) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056419) (lf 792711605648752654) (lf 2056419) (lf 2056419))) (node (node (lf 8191075032088930599054) (lf 900827138327379996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592303) (lf 9150539910550412492830) (lf 4362592303) (lf 4362592303)) (node (lf 8265145767599913156766) (lf 891802890870751240) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9372081034554964132026) (lf 120956211920916) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 79791760605869319544422404) (lf 3514795) (lf 8707863089876363362336) (lf 79791760605869319544422404)) (node (lf 11745419399) (lf 1026927929504596020) (lf 11745419399) (lf 11745419399)) (node (lf 57730333745161) (lf 9150620998433449492552) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755045) (lf 6493947545257412608012) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516071190675) (lf 3440955) (lf 8191345257408394657840) (lf 99516071190675)) (node (lf 7449468943) (lf 1144037463741677664) (lf 7449468943) (lf 7449468943)) (node (lf 663629) (lf 16577200160) (lf 663629) (lf 663629)) (node (lf 8523735087) (lf 1152998479011381260) (lf 8523735087) (lf 8523735087))) (node (node (lf 18143888236557) (lf 3449251) (lf 1071986461069115460) (lf 18143888236557)) (node (lf 93696104730989123072213014) (lf 8264979100320919928860) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846135515) (lf 999876089398525960) (lf 16846135515) (lf 16846135515)) (node (lf 7852564533) (lf 78070694838286) (lf 7852564533) (lf 7852564533))) (node (node (lf 6510092321) (lf 837756401438113822) (lf 6510092321) (lf 6510092321)) (node (lf 17114325151) (lf 8412616109902717845544) (lf 17114325151) (lf 17114325151)) (node (lf 70925010313305) (lf 557064) (lf 70925010313305) (lf 70925010313305)) (node (lf 1153060609606975724) (lf 720660608680460314) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 1335431) (lf 9408965512754617893054) (lf 990876586591420442) (lf 1335431)) (node (lf 15235063971) (lf 954855489308098600) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933327044768) (lf 9371846803936382615596) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6913040483) (lf 990900775847247880) (lf 6913040483) (lf 6913040483))) (node (node (lf 113811198828687) (lf 3424537) (lf 129753378816036) (lf 113811198828687)) (node (lf 101716705222821) (lf 1026927930309902400) (lf 101716705222821) (lf 101716705222821)) (node (lf 1679499) (lf 135800692178952) (lf 1679499) (lf 1679499)) (node (lf 128108608430249) (lf 6493992581253686394892) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5838725143) (lf 3195211) (lf 127556637229126) (lf 5838725143)) (node (lf 4362477615) (lf 9371846792941266337816) (lf 4362477615) (lf 4362477615)) (node (lf 120960574963860) (lf 2023492) (lf 120960574963860) (lf 120960574963860)) (node (lf 8657952849) (lf 84671925010446) (lf 8657952849) (lf 8657952849))) (node (node (lf 121506840682637) (lf 878294296514854936) (lf 1071984262045827152) (lf 121506840682637)) (node (lf 4362543145) (lf 9150548916650155622428) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766813) (lf 792714901499052040) (lf 139103053766813) (lf 139103053766813)) (node (lf 2039929) (lf 8707908115977032499214) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630618117) (lf 8658067521) (lf 8560081971703559094304) (lf 4630618117)) (node (lf 125905424130211) (lf 900827139401121836) (lf 125905424130211) (lf 125905424130211)) (node (lf 98530627489893313900199942) (lf 9150539925943575281722) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497681061) (lf 1062977062656868360) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 2214699017) (lf 3309861) (lf 11811815472) (lf 2214699017)) (node (lf 1342130966965354530) (lf 1144024265844047944) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7315497029) (lf 1112485874379390988) (lf 7315497029) (lf 7315497029)) (node (lf 15906726115) (lf 9445525676248111906828) (lf 15906726115) (lf 15906726115))) (node (node (lf 84628054252200188107210772) (lf 3162463) (lf 127558113624156) (lf 84628054252200188107210772)) (node (lf 105564995961004) (lf 7084306414808068325404) (lf 105564995961004) (lf 105564995961004)) (node (lf 1108003719927611542) (lf 108863664291910) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13577380158383141290032) (lf 6493992582353198022670) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 105014166282395) (lf 878288799225069596) (lf 105014166282395) (lf 105014166282395)) (node (lf 9150449853405299277976) (lf 9372080982320913285148) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825364418591) (lf 792721498568917000) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523849851) (lf 6493992585651732906004) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 10134610055) (lf 1157564759124410560) (lf 1071944679626932256) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 1026927929101942830) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745223) (lf 8412679177889687191624) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407277777095) (lf 8559928838321111941132) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161240211) (lf 3391797) (lf 8117459201921619902512) (lf 14161240211)) (node (lf 130304007577741) (lf 1117010364661170262) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302181903) (lf 16577052686) (lf 5302181903) (lf 5302181903)) (node (lf 139104127393965) (lf 1062926485121695756) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10404369013426366930962) (lf 3244397) (lf 1071965570347876420) (lf 10404369013426366930962)) (node (lf 134702322458773) (lf 6862972507520915324956) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287234073) (lf 1153057309863182440) (lf 53332287234073) (lf 53332287234073)) (node (lf 1859763) (lf 8781442890692871716878) (lf 1859763) (lf 1859763))) (node (node (lf 8191210140077751713934) (lf 1008892087766876188) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341791) (lf 9298275992726942973982) (lf 4228341791) (lf 4228341791)) (node (lf 9371950412022486253726) (lf 1044925280483049480) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 14020102025499227619436) (lf 130851816718356) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 1155085) (lf 3211529) (lf 8781713116566119088160) (lf 1155085)) (node (lf 1384489) (lf 1144021519816441908) (lf 1384489) (lf 1384489)) (node (lf 15570903238) (lf 8412724220483030745172) (lf 15570903238) (lf 15570903238)) (node (lf 7047274537) (lf 8559982881516640485388) (lf 7047274537) (lf 7047274537))) (node (node (lf 117108525703317) (lf 3408193) (lf 8781695110963702595632) (lf 117108525703317)) (node (lf 105015240155279) (lf 1117018065000661092) (lf 105015240155279) (lf 105015240155279)) (node (lf 102157552558725185994768402) (lf 12013830180) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140203773452495) (lf 1071933684510818316) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 51129237069837) (lf 3187075) (lf 1071965570348023878) (lf 51129237069837)) (node (lf 1515671) (lf 9297996768450533867548) (lf 1515671) (lf 1515671)) (node (lf 14967070875) (lf 1152998479010824200) (lf 14967070875) (lf 14967070875)) (node (lf 16712114389) (lf 891790796914212878) (lf 16712114389) (lf 16712114389))) (node (node (lf 123705863954585) (lf 963877533244899358) (lf 123705863954585) (lf 123705863954585)) (node (lf 11806492703664705568816) (lf 7896161319033439420456) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 70925010313249) (lf 14764703752) (lf 70925010313249) (lf 70925010313249)) (node (lf 1153060609204256988) (lf 8781388854094412939290) (lf 1153060609204256988) (lf 1153060609204256988))))) (node (node (node (node (lf 1597579) (lf 70927023841377) (lf 999883785980543002) (lf 1597579)) (node (lf 29139809902627) (lf 1008913530189774888) (lf 29139809902627) (lf 29139809902627)) (node (lf 1630403) (lf 9371954890327439704108) (lf 1630403) (lf 1630403)) (node (lf 8634112179769926238370) (lf 120952453726216) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 927837191354310794) (lf 3244315) (lf 891802891542118436) (lf 927837191354310794)) (node (lf 828759099802173604) (lf 1144021520621748288) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1695883) (lf 135802974158856) (lf 1695883) (lf 1695883)) (node (lf 136904835670185) (lf 8560027917512914272268) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14429659287) (lf 3342667) (lf 14764703824) (lf 14429659287)) (node (lf 401453) (lf 6420178592157042720796) (lf 401453) (lf 401453)) (node (lf 134155184283796) (lf 974928) (lf 134155184283796) (lf 134155184283796)) (node (lf 7315726417) (lf 6051252710184853962766) (lf 7315726417) (lf 7315726417))) (node (node (lf 990879889489084556) (lf 878304192119652376) (lf 1153042459476590680) (lf 990879889489084556)) (node (lf 8120639529) (lf 9150593952646429409308) (lf 8120639529) (lf 8120639529)) (node (lf 139103053717661) (lf 81369766199304) (lf 139103053717661) (lf 139103053717661)) (node (lf 113643749955258445950812216) (lf 6493947549655459119124) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 10000375941) (lf 8657838145) (lf 108862389141536) (lf 10000375941)) (node (lf 95119098552453) (lf 1026927928967725100) (lf 95119098552453) (lf 95119098552453)) (node (lf 7896134315035445444742) (lf 7822320312737077985344) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1099008067021611234) (lf 1153051255569743880) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 5436088333) (lf 3424553) (lf 127555160834096) (lf 5436088333)) (node (lf 3288702989) (lf 1008922877850550356) (lf 3288702989) (lf 3288702989)) (node (lf 7315496973) (lf 98415686582284) (lf 7315496973) (lf 7315496973)) (node (lf 1126030764565946594) (lf 9395961868) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 88520954929301) (lf 3440993) (lf 127558247841886) (lf 88520954929301)) (node (lf 483379) (lf 8412471988117571960860) (lf 483379) (lf 483379)) (node (lf 48934106603593) (lf 135805256138832) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023669) (lf 738668409583337486) (lf 2023669) (lf 2023669))) (node (node (lf 105014166282383) (lf 878296495806578716) (lf 105014166282383) (lf 105014166282383)) (node (lf 11585104751532957909018) (lf 9150341752166807830558) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025195735) (lf 990879885126008840) (lf 123710025195735) (lf 123710025195735)) (node (lf 16980599019) (lf 96766955749396) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13356032135) (lf 1157563659344150720) (lf 1044923081460154400) (lf 13356032135)) (node (lf 6912548903) (lf 1144021519413788718) (lf 6912548903) (lf 6912548903)) (node (lf 57729796874309) (lf 8412724213885960978504) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143297191) (lf 6493920523659648335884) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 29139004497941) (lf 3522869) (lf 96762929479728) (lf 29139004497941)) (node (lf 129754184654988) (lf 1026943869671735392) (lf 129754184654988) (lf 129754184654988)) (node (lf 14966972615) (lf 990890334245060628) (lf 14966972615) (lf 14966972615)) (node (lf 1135037413930401964) (lf 8781541968785162420236) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 120407194837147) (lf 3441009) (lf 129749620490308) (lf 120407194837147)) (node (lf 9002839869819446395028) (lf 9150368772665060474908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 738667307118723080) (lf 1794139) (lf 1794139)) (node (lf 8389599349) (lf 9530179598) (lf 8389599349) (lf 8389599349))) (node (node (lf 4362346527) (lf 1116978478823964700) (lf 4362346527) (lf 4362346527)) (node (lf 12953575599) (lf 9150359772062875484200) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329693) (lf 96761587040264) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224768237) (lf 990873288056537108) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 774704907278172292) (lf 3244301) (lf 7305703376888051138596) (lf 774704907278172292)) (node (lf 31338833158153) (lf 1008913531397734458) (lf 31338833158153) (lf 31338833158153)) (node (lf 745549) (lf 8486529217773582450784) (lf 745549) (lf 745549)) (node (lf 7047258153) (lf 6493974566855176880140) (lf 7047258153) (lf 7047258153))) (node (node (lf 117110136283269) (lf 3547567) (lf 655428) (lf 117110136283269)) (node (lf 131404458745999) (lf 1144039662764933220) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698602707) (lf 12013928496) (lf 14698602707) (lf 14698602707)) (node (lf 1144045712696983726) (lf 8560289126291302236172) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 51129237020685) (lf 3416479) (lf 120952453791824) (lf 51129237020685)) (node (lf 1466519) (lf 8265042150715703230492) (lf 1466519) (lf 1466519)) (node (lf 1810525) (lf 792711602964119560) (lf 1810525) (lf 1810525)) (node (lf 16980549813) (lf 78071231807502) (lf 16980549813) (lf 16980549813))) (node (node (lf 123708011454621) (lf 1035935127282958366) (lf 123708011454621) (lf 123708011454621)) (node (lf 11806492703664302850080) (lf 8265105207707556298792) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 106390194929471084095537232) (lf 15972810760) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 115457138711704186634616894) (lf 8117360110635189665818) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))))) (node (node (node (node (node (lf 1106053) (lf 140204578824415) (lf 10335485978) (lf 1106053)) (node (lf 1008911880453079192) (lf 878296496611885096) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197695665) (lf 9150611973642008690728) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345490593) (lf 120952453627912) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1171471) (lf 3178773) (lf 8707655926492527198244) (lf 1171471)) (node (lf 89464347790445215167578120) (lf 1144021520219095098) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 876611) (lf 9150621013826612281444) (lf 876611) (lf 876611)) (node (lf 7047028777) (lf 720652912099065868) (lf 7047028777) (lf 7047028777))) (node (node (lf 7822230220957683957892) (lf 3293509) (lf 15838576708) (lf 7822230220957683957892)) (node (lf 8781505959783715618958) (lf 1135043458626453624) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995624981) (lf 98418102566960) (lf 51132995624981) (lf 51132995624981)) (node (lf 7449976937) (lf 9445777877827245113356) (lf 7449976937) (lf 7449976937))) (node (node (lf 88521223397525) (lf 3408255) (lf 140746079010896) (lf 88521223397525)) (node (lf 2023591) (lf 9371846795140289593372) (lf 2023591) (lf 2023591)) (node (lf 68725987057693) (lf 78071231266824) (lf 68725987057693) (lf 68725987057693)) (node (lf 1040503) (lf 1152999578523009038) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1089541) (lf 8658083937) (lf 90170691190816) (lf 1089541)) (node (lf 55528894341157) (lf 1116985075893731368) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 9371846805035894243374) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 127550328864776) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5435940877) (lf 3490077) (lf 1062939679261327396) (lf 5435940877)) (node (lf 1044936280432255140) (lf 1026930675532202056) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1925259) (lf 135805524606984) (lf 1925259) (lf 1925259)) (node (lf 1117020815994978472) (lf 792710505600253964) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 7895918115861830975622) (lf 3539287) (lf 17180917840) (lf 7895918115861830975622)) (node (lf 97318524526761) (lf 8412426952121298173980) (lf 97318524526761) (lf 97318524526761)) (node (lf 103367511432038939215151126) (lf 14899634270) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8657903697) (lf 720654011610693646) (lf 8657903697) (lf 8657903697))) (node (node (lf 52229017165851) (lf 1008913529116033048) (lf 8781713156148537688168) (lf 52229017165851)) (node (lf 16711622837) (lf 9298185919634883772444) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811278492) (lf 738675003700232200) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141303956185273) (lf 720657308803399700) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1543577607) (lf 141304358969537) (lf 127554087092256) (lf 1543577607)) (node (lf 99517413499013) (lf 878300895061114926) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 9298276011418640646208) (lf 44535120453701) (lf 44535120453701)) (node (lf 1099008067021611172) (lf 78074720927756) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 5436219425) (lf 3260715) (lf 96762392510512) (lf 5436219425)) (node (lf 26941055082509) (lf 1117009268907638868) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 1112518859728715788) (lf 1695823) (lf 1695823)) (node (lf 8389500973) (lf 130851279847436) (lf 8389500973) (lf 8389500973))) (node (node (lf 101165338640532) (lf 3457381) (lf 130857722298476) (lf 101165338640532)) (node (lf 1466515) (lf 6862963500321660567580) (lf 1466515) (lf 1466515)) (node (lf 53332287348761) (lf 135804584968280) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056439) (lf 792711604306575374) (lf 2056439) (lf 2056439))) (node (node (lf 122606218043535) (lf 878307490923020316) (lf 122606218043535) (lf 122606218043535)) (node (lf 137451504287898) (lf 7822320294045380313118) (lf 137451504287898) (lf 137451504287898)) (node (lf 122610245099679) (lf 792723697592205320) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114816699) (lf 9932668948) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4899151881) (lf 3293443) (lf 8191345248612301635616) (lf 4899151881)) (node (lf 15503532199) (lf 963877534721294388) (lf 15503532199) (lf 15503532199)) (node (lf 57730333810761) (lf 9150611991234194735176) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870067985174806694) (lf 8559955859918876213260) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 83418980732527781374738436) (lf 3506487) (lf 1071953475720052784) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 1135030260728823904) (lf 7449485359) (lf 7449485359)) (node (lf 16040714383) (lf 10737836064) (lf 16040714383) (lf 16040714383)) (node (lf 8523735147) (lf 1044912086343876620) (lf 8523735147) (lf 8523735147))) (node (node (lf 8043618172539877081226) (lf 3375481) (lf 1153043558988234820) (lf 8043618172539877081226)) (node (lf 516135) (lf 9297969746852769595420) (lf 516135) (lf 516135)) (node (lf 6376087579) (lf 76971182751752) (lf 6376087579) (lf 6376087579)) (node (lf 8389566549) (lf 130851414065166) (lf 8389566549) (lf 8389566549))) (node (node (lf 4362346521) (lf 878294296917508126) (lf 4362346521) (lf 4362346521)) (node (lf 17114325179) (lf 9297996775047603634216) (lf 17114325179) (lf 17114325179)) (node (lf 53332689952801) (lf 999895880608120840) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224653533) (lf 990873288056700948) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1597573) (lf 9445881521099734106302) (lf 129752707727386) (lf 1597573)) (node (lf 319523) (lf 878307491728326696) (lf 319523) (lf 319523)) (node (lf 1153027620231119024) (lf 8265042159511796252716) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564941984) (lf 130849266237448) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 43433863536647) (lf 3326229) (lf 11006574628) (lf 43433863536647)) (node (lf 97318121824421) (lf 963877535526600768) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679555) (lf 87968916439048) (lf 1679555) (lf 1679555)) (node (lf 128108608659625) (lf 8707583855704349605900) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 2080579607) (lf 3227975) (lf 13288276038) (lf 2080579607)) (node (lf 3288719401) (lf 9150395792063801491480) (lf 3288719401) (lf 3288719401)) (node (lf 51132995510293) (lf 1112516663121346608) (lf 51132995510293) (lf 51132995510293)) (node (lf 8657952873) (lf 5903624714399380570126) (lf 8657952873) (lf 8657952873))) (node (node (lf 121506572230797) (lf 125353654517827) (lf 1044957166320730192) (lf 121506572230797)) (node (lf 3825639465) (lf 9298113862040845713436) (lf 3825639465) (lf 3825639465)) (node (lf 105181121531399715726917660) (lf 1071934784021839880) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2089207) (lf 1152999578523074574) (lf 2089207) (lf 2089207)))) (node (node (node (lf 4630585349) (lf 70926889590881) (lf 96767761055776) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 810742500255236140) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 8486403096093294919738) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 1071977664975962120) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3288604687) (lf 3490079) (lf 8781650068370359042084) (lf 3288604687)) (node (lf 1342104577880981538) (lf 1117002668079775816) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6241787981) (lf 806225706555179020) (lf 6241787981) (lf 6241787981)) (node (lf 909419) (lf 8560081960708442816524) (lf 909419) (lf 909419))) (node (node (lf 48929945329673) (lf 3244381) (lf 15972810840) (lf 48929945329673)) (node (lf 864788446912544936) (lf 6346436651858344083484) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 122609976533143) (lf 12013142084) (lf 122609976533143) (lf 122609976533143)) (node (lf 13577380159482921549872) (lf 8707583856803861233678) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 86441664369572614550765582) (lf 1135014318682636312) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12416524441) (lf 9371981903129110954012) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701911) (lf 990876586591076360) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121531563521933496) (lf 8560009907512451268628) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2617368583) (lf 141304224555201) (lf 87966299488288) (lf 2617368583)) (node (lf 8412526040113757855906) (lf 963877534318641198) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933703852103) (lf 9150539933640156676168) (lf 48933703852103) (lf 48933703852103)) (node (lf 108203214755541699262988326) (lf 639588118806249484) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10403094675) (lf 3359023) (lf 1071953475719954480) (lf 10403094675)) (node (lf 11068532859376786243596) (lf 1008923977362178134) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465167) (lf 806241099852414990) (lf 5436465167) (lf 5436465167)) (node (lf 139104127590605) (lf 76971720081420) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 50029859676187) (lf 3424615) (lf 108857557303364) (lf 50029859676187)) (node (lf 11363716797751741530132) (lf 9150359765465805717532) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 48933972287513) (lf 1112519964609069148) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056403) (lf 8117360104038119899150) (lf 2056403) (lf 2056403))) (node (node (lf 8191210140627843104918) (lf 954848892238331932) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592287) (lf 9298113863140357341214) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161194654) (lf 90165322481672) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2072701) (lf 122055723565076) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1155211) (lf 3547567) (lf 8781650066171335786528) (lf 1155211)) (node (lf 15503581351) (lf 1035935128759353396) (lf 15503581351) (lf 15503581351)) (node (lf 15570903238) (lf 9371981927318366765128) (lf 15570903238) (lf 15570903238)) (node (lf 57731273498665) (lf 84671790792716) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 99516339626131) (lf 3522875) (lf 8781641067768174051376) (lf 99516339626131)) (node (lf 91277957943850287122137102) (lf 1035953267949748324) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 663625) (lf 98417028759584) (lf 663625) (lf 663625)) (node (lf 69826438291503) (lf 990868890010189836) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 51129505521691) (lf 3473785) (lf 108857557385286) (lf 51129505521691)) (node (lf 1515699) (lf 8412553052910864777244) (lf 1515699) (lf 1515699)) (node (lf 14832853147) (lf 1044912086343319560) (lf 14832853147) (lf 14832853147)) (node (lf 7852433461) (lf 1044913185855406094) (lf 7852433461) (lf 7852433461))) (node (node (lf 106113677910173) (lf 878307491057238046) (lf 106113677910173) (lf 106113677910173)) (node (lf 9371810785588751483038) (lf 8486403086197690269736) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332555800609) (lf 13288128520) (lf 53332555800609) (lf 53332555800609)) (node (lf 1153060609606975708) (lf 6493992588950267789338) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 1597575) (lf 2105473) (lf 1062934181703090202) (lf 1597575)) (node (lf 15235080355) (lf 954870334661230632) (lf 15235080355) (lf 15235080355)) (node (lf 1153027619828400288) (lf 8265096202707324796972) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504023779) (lf 999907975236206600) (lf 15504023779) (lf 15504023779))) (node (node (lf 783713206178758790) (lf 3490073) (lf 130852890460196) (lf 783713206178758790)) (node (lf 128104984289445) (lf 1035935129564659776) (lf 128104984289445) (lf 128104984289445)) (node (lf 1695939) (lf 98418102239240) (lf 1695939) (lf 1695939)) (node (lf 136904835899593) (lf 90169349013516) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10268893331) (lf 3244363) (lf 129755660517446) (lf 10268893331)) (node (lf 401455) (lf 8265096191712208519192) (lf 401455) (lf 401455)) (node (lf 1098999269653364884) (lf 13289021510) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8657952817) (lf 693632413309550606) (lf 8657952817) (lf 8657952817))) (node (node (lf 121506572181645) (lf 878296495538143256) (lf 1153049056546455632) (lf 121506572181645)) (node (lf 4362543129) (lf 9371909845535072895004) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218709) (lf 9932275720) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926621024345) (lf 9445777878926756741134) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 2483200005) (lf 8658034785) (lf 8707655924293503942688) (lf 2483200005)) (node (lf 99517413499043) (lf 954870334929666092) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 9298167921729048674362) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134706081112293) (lf 1071984262045827080) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 3288440841) (lf 3326245) (lf 11811881008) (lf 3288440841)) (node (lf 1342130966965370914) (lf 1144024269602144328) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 5167947789) (lf 12013633548) (lf 5167947789) (lf 5167947789)) (node (lf 16846266603) (lf 9395798028) (lf 16846266603) (lf 16846266603))) (node (node (lf 84628054252196339615170568) (lf 3211615) (lf 129757136912476) (lf 84628054252196339615170568)) (node (lf 105564995961000) (lf 7379454319987958022172) (lf 105564995961000) (lf 105564995961000)) (node (lf 1108007568553853078) (lf 135802974240838) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007733) (lf 90169483231246) (lf 1007733) (lf 1007733))) (node (node (lf 122606352326811) (lf 756690508633669660) (lf 122606352326811) (lf 122606352326811)) (node (lf 1531963) (lf 6420223629252828135454) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664186958) (lf 10737680392) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8389615675) (lf 90169885884436) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208351879) (lf 9482770506747171569856) (lf 87966836457504) (lf 11208351879)) (node (lf 8412526040113757855876) (lf 1035935128356700206) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 48933166964745) (lf 8486466154184659615816) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407277777063) (lf 8707502790911056789516) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7748434236364146507923) (lf 3424565) (lf 8560181059691454447664) (lf 7748434236364146507923)) (node (lf 130303739076749) (lf 1117010368419266646) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 135799216144398) (lf 7449862223) (lf 7449862223)) (node (lf 1135037413930598604) (lf 891789697402585100) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10404369013426501148690) (lf 3309933) (lf 5906235460) (lf 10404369013426501148690)) (node (lf 828761849185206420) (lf 7822203199355556839452) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526963769369) (lf 639588113840177160) (lf 66526963769369) (lf 66526963769369)) (node (lf 1728691) (lf 9530015758) (lf 1728691) (lf 1728691))) (node (node (lf 1318945) (lf 1008913529384468508) (lf 1318945) (lf 1318945)) (node (lf 8523341883) (lf 6862963506918730334248) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 1062939679260966920) (lf 1843297) (lf 1843297)) (node (lf 14020102025499227619420) (lf 140747421515796) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 3020136461) (lf 3227913) (lf 9445795903220870905888) (lf 3020136461)) (node (lf 22542605918217) (lf 878307492936286266) (lf 22542605918217) (lf 22542605918217)) (node (lf 15570903238) (lf 9150593983432754987092) (lf 15570903238) (lf 15570903238)) (node (lf 66527500754985) (lf 8707556834106585333772) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 99516071190661) (lf 3440961) (lf 8781713125362212110384) (lf 99516071190661)) (node (lf 131404458762415) (lf 1135032459752079460) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150867) (lf 98417297096740) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 8191345237617185357836) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888187405) (lf 3219847) (lf 1153030364848652358) (lf 18143888187405)) (node (lf 2023609) (lf 9371783744745506291740) (lf 2023609) (lf 2023609)) (node (lf 14698569883) (lf 693632409685573640) (lf 14698569883) (lf 14698569883)) (node (lf 16712114357) (lf 8117459183229922230286) (lf 16712114357) (lf 16712114357))) (node (node (lf 123708011454623) (lf 1008913529518686238) (lf 123708011454623) (lf 123708011454623)) (node (lf 11806492703664705568800) (lf 8265096200508301541416) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 70925010280529) (lf 14898937864) (lf 70925010280529) (lf 70925010280529)) (node (lf 2089087) (lf 96767358402586) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335443) (lf 70927023841345) (lf 8560280126788628873242) (lf 1335443)) (node (lf 29140078338083) (lf 1026913083346157608) (lf 29140078338083) (lf 29140078338083)) (node (lf 1728707) (lf 8486529189186280128556) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 127550328799240) (lf 1876069) (lf 1876069))) (node (node (lf 7600842271574514024582) (lf 3277083) (lf 90165859713060) (lf 7600842271574514024582)) (node (lf 8560118009301034123428) (lf 954873085252239432) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1794243) (lf 12013142024) (lf 1794243) (lf 1794243)) (node (lf 1117020816129425608) (lf 8707601870102859120652) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14429642899) (lf 3293523) (lf 14898937936) (lf 14429642899)) (node (lf 4362477609) (lf 6862900449926877265948) (lf 4362477609) (lf 4362477609)) (node (lf 1761367) (lf 2023504) (lf 1761367) (lf 1761367)) (node (lf 7315726385) (lf 6493974567954688507918) (lf 7315726385) (lf 7315726385))) (node (node (lf 990878240020267148) (lf 878307490654584856) (lf 1153043558988234840) (lf 990878240020267148)) (node (lf 8120639513) (lf 9298167905236374257692) (lf 8120639513) (lf 8120639513)) (node (lf 139103053652125) (lf 990873288056143880) (lf 139103053652125) (lf 139103053652125)) (node (lf 113643491687329514818043960) (lf 84672327663636) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 11074117765) (lf 141304359002361) (lf 10738073632) (lf 11074117765)) (node (lf 125905692598437) (lf 1035935128222482476) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 8265042170506912530496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229092) (lf 5682236762817187397644) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5436219405) (lf 3457321) (lf 129754184122416) (lf 5436219405)) (node (lf 7315267629) (lf 1026937272601968724) (lf 7315267629) (lf 7315267629)) (node (lf 15906611405) (lf 135799081926668) (lf 15906611405) (lf 15906611405)) (node (lf 1941613) (lf 120955675049996) (lf 1941613) (lf 1941613))) (node (node (lf 101715631349909) (lf 3490145) (lf 129757271130206) (lf 101715631349909)) (node (lf 417811) (lf 8486258964412544385052) (lf 417811) (lf 417811)) (node (lf 66526426882133) (lf 129754385449040) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056437) (lf 8117306060842591354894) (lf 2056437) (lf 2056437))) (node (node (lf 122606352326799) (lf 783712106397941788) (lf 122606352326799) (lf 122606352326799)) (node (lf 138001528610971) (lf 9297915704756752678942) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202833862871) (lf 999887084514967560) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980599003) (lf 792714903646765076) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 891803995751956615) (lf 3162371) (lf 1062937480238071840) (lf 891803995751956615)) (node (lf 6912598055) (lf 878304193998700596) (lf 6912598055) (lf 6912598055)) (node (lf 44535120437257) (lf 9150593976835685220424) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266394310) (lf 81373255860236) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 46731190542357) (lf 3359031) (lf 990888681219424304) (lf 46731190542357)) (node (lf 129753983254668) (lf 1026943873429831776) (lf 129753983254668) (lf 129753983254668)) (node (lf 16040714439) (lf 12013748250) (lf 16040714439) (lf 16040714439)) (node (lf 9298226494919463764140) (lf 9445624755439914237964) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 6862900449933387776138) (lf 3457393) (lf 130849266335812) (lf 6862900449933387776138)) (node (lf 1098977826827436180) (lf 9297942725255005323292) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6376104027) (lf 792710503452475400) (lf 6376104027) (lf 6376104027)) (node (lf 8121131109) (lf 120955809267726) (lf 8121131109) (lf 8121131109))) (node (node (lf 6509830175) (lf 1116999920441557020) (lf 6509830175) (lf 6509830175)) (node (lf 12953575583) (lf 6862972514117985091624) (lf 12953575583) (lf 12953575583)) (node (lf 53332690051105) (lf 891809487940616200) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224768221) (lf 8781541973183208931348) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 918820095354028164) (lf 3293453) (lf 792723699739787300) (lf 918820095354028164)) (node (lf 57727112224777) (lf 1026922978950807610) (lf 57727112224777) (lf 57727112224777)) (node (lf 876621) (lf 9298185957018279116896) (lf 876621) (lf 876621)) (node (lf 66527500738601) (lf 87970325725196) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 6641530511650192507012) (lf 3178821) (lf 720964) (lf 6641530511650192507012)) (node (lf 855780697969049742) (lf 1117019160754192486) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430134419) (lf 98418102403120) (lf 14430134419) (lf 14430134419)) (node (lf 1076488969238724782) (lf 8707863078881247084556) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10477894764999764770828) (lf 3441021) (lf 122052099637328) (lf 10477894764999764770828)) (node (lf 1564839) (lf 8412616103305648078876) (lf 1564839) (lf 1564839)) (node (lf 53332555817045) (lf 9529573384) (lf 53332555817045) (lf 53332555817045)) (node (lf 16443547861) (lf 990869989521752078) (lf 16443547861) (lf 16443547861))) (node (node (lf 123708011454617) (lf 1116999920575774750) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691323553) (lf 9150548923247225389096) (lf 106115691323553) (lf 106115691323553)) (node (lf 106390194929471083827036192) (lf 17180917768) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 115457138711701987074490430) (lf 8781442897289941483546) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))))))
set_option maxRecDepth 524288 in
private def p32056 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x227e4ad889ea597200c2e852c98926123432a86faa58f100c20483888bdb0d1c1a280248bc706fc2e645d98bc617642f085eb234917662f1918d0bb246422f1c5e30bee17b48c452c5837206f41c4495784ba46a249dc93b12ad174e1d781488b9f174c24c85cea587047c29948df8f1e0f9c46f48118f1e2042960c7b50f0e206c37687faa57f0d0407983a506b50f061a183c0a57b18142d3491d923a122a1e0c3e507814aee1f0840e8f5b1e343d649bf80e24a4a28ec78d0a3921de4b28876936726cc04489bea5730bfc13786fa9c8b39140388f1f00de39f40539032a503129424e85d1256a172a4c1d28113052c264148b08a3bf1e348ef4b0990722c2295bc3b323bd4ad6039807107be048c0e54bff803a006c0048011093a04745ff43bd867a05341de52b3867a0ef2501c07300e20dd41b881ca93db0f2c1e889ed11ba280a958c8f3255f26144c14e4580de01c49578e45017a3d2a957c0a301623a9a956c78d07621eaa955c5670356054a954c1fd08254a9e0658152920325dc48052a582a6475443d451d8d3a1472951c123254313dc29a529f910223c44844885921e259444248fb91f623f44c048d792da235a94ec0e1069d23ae4c288eaa5373dbc053915aa533099c331529387ba4a4a1acc77907520d041218358a52f18c43ac5295a4ce0d3a925c78d0762492a949c26306560bfa948c78d0d321eaa947c78d24954a36584882715c549a63c2839324d14a2e1f586fe95d720dc57549238f0a1d848e9879f2502248a8ebc36d23ae22e28e4c0691be123761f391c890df21bc46e434f86760d3a944c78f0f762032490c97d12414a1e0568e50a50b01cc03781fd033149d693a8136a5070d041d0877d06b54a064c28966a4e70e743c29272917f258445f527f80e601c42e181cca39301cc1a191c8a4fb23dc4b5c96d12d549ee3bc87ee95d7208457552798112480a93bc25305bd49d6436897086bf0d041af525b80e60d0c92d527385161e7c938c8bf12c225ba937c0651b2d49b61a083a106b549ae0a68feaa4d31e7c1a6926791aa25a2922c0bd2489074608c83df039507360e6838103a149061f692409f3f3e7c0ba8fcca4cb1df43f752638efa49863dd87eea4bf21bc47d525d8c2e18f244ac96d1129496e1ed83c0a48301cc03881232481496606c8134a4af019409c52558f1a1dcc92883730f55494e3c68777074e1eaa448d2331121224e46a8892a4a3185c33148d592fa235246fc7c7102121c643888df06d9493e47b88bd92da22f24a5c9851295493644a896d11ed492e3b887aa92bf25844af52498ea20e22923c7bb0eb149160538d78a48737846ef84471bb948de038806f241e48da44bc127071121b643688969b97373c2238dcaa48317240ea523f86861e3c3e38758945f28bc111822114d528be51d8225145d48f61a0835886bb0d041ae523980de48e416082c31d6148e60379087058a3a5291bc07100de48dc91e80bf247148f6038806f1afa48ee0538d5ea41f483c05080ad01563a9a91cc0b31aad48de038806f1b0a48d66b380a51bc1190632080a1015a3a6a919c985124548be3dd880e860b0c1491782c31ae148c61628e20a45f0b04182522d9ace358c2238d64860b01bc6ae82c51bad0c0e181837f060948ae1098272a4532414445c95b1115489e27b85188feb15bc0b0435786820d5a3f8c7f50e7e1fc2912c3430f820f1a911c793023a13dc2994c018f1a1dcc6004e4186860f025fcc78d2445286e3bd87f2942b285405a80c31c99285672080b91e49191e50d8a270a962852320ce4301723cf220bc78d17f1052e32087410c8d050e0a583750285104e20b83710825488e1d887750f5d48861b8837f0545487e42483e1102148761d782a4a43705240a392198322485e037803d00fd48561d5921383e60522908c40708020e22907d20f018a02e4722520f9e9602dc726520d80de0b5c261803f0101482e4aa890392ca240a904c3a9054a0dfc2075207898200f40cb807e8f630eb43d85205920225dc494520385de0db4468896d11c510fe20e843ea4031e3428ec3b10f61145628a87430a3947fe39f874f0a250a9e168808085430a841b982a698030ec43d74bff8232045c2e684a500492ff607c851897f30ecc3d74bf597ea2ffc600853b17f12fd65fa8bfd0a7e2fda5fac5450a962fd28fec071013547ee13786170cc147e63b987a8a3ef25d446151f5883212d4311802f085147ce1d08410a3e3256c49851ef883212d4315803b085123263bc875890d321a446451ed8d6612a28f5c03b083210a411791e9920e22d649d88b4a3cf15c43ac51e587d20e228f1c5750951478635782e70561477e3b887aca3bb00ec13d86270455476e1d58414a3b325f44b1490b92ea242a8ebc98511bd47461f687bb23a147564ba889a91672594459493f928224fa8e9c4f30a4d47463c785c3108220428e7c4e30e0547363c882670711472e1f391c98f8e0f128e3c6ed10521ffa8e2c4e7013d470e11a82450049470608e8146a37f0eac0fc8144a37b1e3c37b91bb84de199a8dcc66b0cfa30228dbc2670cc146d633586150c5d46ce1c6833b044e0d3263ec6790ce231f28d8c11d0a6546be14d8293071146b602d8442a3570e341fa51a98c2a1932118c231047a00923ccc7850f312c3e1c68397161d) (ReplayFast.packedGroup 6 0x1c243919125268e42d299fc4df08794c3e987933ea693195c35046338c66194430e533fa54a448c85a933f268f4c247ad934585f24d0e273809ca67f42d48928709224e4c4e2058204a603010c02c910d2666115c21a52f789c2016404f52cb888a4bcc89052a5a24612f40c59005254a120c26392f70e460b2c3869127267e44940d188f1223e13642688f5b2596443297bc18b03263f2485a933d200a12f48d482c523554bce32a843ea5df159c35688e525c3106487e52a582d2448c25e81931f9200c4162807910f6242c440818b200a37c48ec8f5b23561ab4952910d25b71384965c05901314a9620d804b123a15742b3911f0c0a13942e6851f266a10d2934c2970671474e20d88e4a38f4c3c85a51ab834606fc4c28567223d46a6263809d01320be402c912509a644325fec7472625261601892a492fb1d8c93449238a7e248a4bdc3d1238d25de27192ca92eb139c97b496d89c64bca4abc78912ad25963c18bfc854f01bc15349638f1246a2327c7890c9d19363c4864c884f1064213442b883210aa216c4190859109620c84248853106421445258f161492293c78b0a4d25863c591d28f3b1e143ce47a18f0a1e823cdc7850f351e7e3c2879e8a531e2c29447fd8f0e1ff23ffc7870ffd1fee3c387fa8867106c2194437883610da1a6c33b06990d4619d8350886b106c21a4947879646aa4a2c18725b525061a192ee91fb139498048f189c64b82477c8fd11dd234e47e88d2918323f446048a991fa22a244cc8fd113123864b688e090d723c443548cb91e2232a45bc8f1116d228e47888a2911f23c4447491392ee244a430c97710c1229e4a088a6926b25844a348cd92c22332495c97d12c5247e4be897a923725f44a248a592fa2292467c985119d22ae4c288aa90c72594431491992ca24aa487c965121d23964ba88e490bf25d442f491792ea24d227ac91f09e9122e48c848a922b245c2454913922a122a473c91b09152396489848a86db239c1b648e391ca0db2470c8e306d92196470836c800b2194002486190c20012435c86b0009219e433800490c7218c002485f90be00129a0c07300e20732968c18900fe12440b052b78f1a4ada960c3d925814a663c89298a58713fc961522f8f1e48ba948c3b1252149563459254a4a31e44928521f8f1e487a3fac0730fe947e63c691f88f631e343d851fb8f2247ea0b1c07302c5057e039815e82cb01cc0b2416780e6059a8fac46523e9110e20e8442812f01c404b51c580e2471204fc071013d46b620e91ac901b1e3c4064b0f87322c3a1e3c343078d20563c78814901f1e3c407416180e60582281c41f0a05020e0378082810b01bc042407d80de01f23d7c78d0f5d1eae3c687aa8f531e343d448138f1e204a06bc34701ad0d6e1a0835a8cc71e4433151bb8f2246ea333c7910ccd197e3c8865ea3671db48d951b78f2246da330c7910cc119963c8866488831074220443d883a10f230ec4210c3908661a28218813301c404c408180de020203fc06f00fd46c63c991b08a631e4c29845398f2614e2299c7930a6514de3c985368137139c04d474b8e964b424f6c3cf13d9300634c8c0092b7118c88d493992b624e2952c17125494cfe0b481931f9200c4952c0cb254a01e2139c65d04e54cf69848f5aa6770e2409f835301fd4c9e26f84a88adb15b499352db80e24b6a99cc48d0932168a99bc2f107114cd622b911aa667147c291911f0bc713942b486050bc50876036821d01c94cc6302911ea65f010412852d580de130496a532d815a376a986c4471bd921e64788878a613029c8ecc0a11be1445e2639117221a448c26884d30e46447c8929127261a445c984473b86da1cec8ec88e0a22f1324392911684af0a641c4424f84ae0034127409b80e2015c17d809aa6571de43f9532987420eac07f53278ad61d62992c57325e14c8e05b8dba91d30db447e88e8a5e32164978885aa6430ea4206531f8d4e1a9430b8666a63b1e8c42e530180e215d40e29300a6374c6c73f8e6f02de3afa98dd31b02da05ec804531ba08605d47f54d239a4634941c45319847e0a8298bc41f09514b6603992d8a3970d0c8e5531595222a744118a98926324c44ad8904a6034c040b052db83664b6a97cc7c51021230e97c88c2878b0d0c1f283c4a6271d3435d86630e094c461a183c487870d0c1e1530d837e4c32987c0b71be14b7e97092dea61b01c404c80550c0e200c97b85cf0ae214d63c98534929f25b44a7530b85c60ac2984cdf1260f030481f496392c61cea982c11907d2072a981c01504a14c060098098915f2504457520780de481a97fc0b71bdd17be2f7858ca42b046490a52fd84c60c02951c79325454bee3c981230a6922264b28888927b25ac49e489b91364be64ba88fea57b15a495e52a18f264a8297bc1bf25950276038809ca5eb094c1a983889eeb064c2d14ed79dae02947ba52cb8c0e4b2a979c80b0ba14bc63b887f2a5df1f041e152ed88421d62975c3ab08194ba61f58300a5cf47dc4a9488191e22202972c07125ae001c04c52e38ad21742970c5691006180c2e852df8c0a13040ca85690ba2168c2d3880725bb1dec3f652db819e1fd296cc0cf0aea058296bc4c100e24b560ca807ea5a71e4c3c785caa5a30dec3aa8660a59f124c24692cd8caa1bfa3d2c7a50eb1)) (q (ReplayFast.packedGroup 6 0x3aec90c808326ae3f224acc2b905864bbc03e491982d206240c89005254e3f2210fc5650abe40140db911e8423447410882b922461ab48d58ebb1be243f401784b5083201140ca84c100f6481c03f800b007e4234315820d043e247447288b711fe08ac0348428843f3f2435690fd096a10642ae821f200a18a60da8165078625043a782b38e7e14642d4421f8ace032c88f886b257a25643e786ca842346ac75d820f832a1304041407ba3563aec8918d191a3a246437192df097243f420c937f091a01ec7ad934525b6026404e90b5221a004c00380431be20b8c22692d1005e401435682bf0aca244c472821f121a23fc15982b1086a10dc38f8429084e0eec108820f09e619343149370a62700f403e4b1b8efe1912465c89b26c501ee03d8df0843f12e443488e70e464d7203dd1230d5a4dfc87e92df097246ac75d937d015642d49ba821f00f600fc9a78b1b2626423404488cb270708341585375a1fa00bc20c912325be12e448c91ab1d7601f410f82d1211a18ac9c1937508594e0e25c890711fe24ec47286cb0abe4d8488f537fa6fe37c29c0c8ff0aca23929bfd1230d5a43f420c92df097246ac75d802f26fa4dfc005803d007e3f24846862b26c623fc472855d0aca0584802537fa3563aec96f9123097243f4356807f26fb00bc20c8169031206448028fc90aca032c287891d11ca223c47f80e700ce109a9acc6552241478e27191e2a64b25dc205860710064c9296fd11d23563aec6f8891925b23d6c0228929223e06542609123240e01fc7e490fd0016009c01f8419096a1fd484690050ace032c96f530b815642d296fc6ad041a21ac48e52d989ce4b92494c4e325bd246689191250d564c2c7ad92d9223a12e496d910d08361c243869127216a102c48c816911fa081410090fd0bae181c094911f223614242918449122624a42ad4919a24a448c38690b50e12449c205930b1eb64b6c88692d9223a12e49ac88fd040a080487e85d70c0e04a488f911b0a12148c224858d0ab624644975359a24a448c38690b50e12449c205930b1eb646ac75d92db221a106c96c911d09721aac0c48191200a3f242b280cb123a2394447892d21fa4d6401c850f040e04a407348fd8aca157c80288fd223d4b6689191250e1a4b62985d123224a1aac8d58ebb261612e4384870d224e42d4205821f26fa05a49a7820505a243f4303908d0832447c176820d0abe4de69bc82b0a6fb448c38690b50e12449c205930b09721aac9be820521fa175c3038419223e446c2af850911ca24b42c6537da2464c2c25c86ab23563aec0c48191200a3f242b290fd083200e428788e511fe24b49b186c30b214dee85a80ab1be14de6465891ca6af4d8c168862b2119087e6f891ab1d760ae49a790fd008a00bc10f534f82d2020c03e8491001600f40b08fc902e6401210fd1ab1d760ae487e8419224612e4989888f269e020c03e8491001600f401f81611f924234802850f019603ac10f886aa69f106489184b923563aec0c48191200a3f242b2850f11ca23fc49693630d921642989d0fd083224742ae8565200a06240b0800b00f94c2e88e8df101564b62977c03f21194b668d58ebb032a448c85a8709224e182498951aba24612f48d5911d25de120c24284c725b20b14984930b1eb54d3626b84db223e06fc7ad52d9a5de46ac88e9123097a4d3c89282c526f24d3426c935725b2447a9bcd12325de4d3c89284c72356447425e887d12064c247ad9345216a37c438f91170052448402c8655087e43f42229377884e4dd6284911aa6e71c8c38f91272242200c4bb865526ab128c37d534f8e1a136c85a91a91eb54bbe8d5911d224612f49a782c525de47649aa8f5aa5df4bbc9a75355836640140ba9356a69f4d3c9aa4633842a18ca9b8c92b12994dbe0c392caa6ab448c8d5911d058a12f468d8d1f224a1c24355870d224e42d4205933d26de4d9c7e4935500f205a40ba8201200a4b2c24c8099013a015c17a813ca6df21fc43d888110d2474c9b7809905c6004c02c910d0566106c1db88e50aba15940b39004a61706fc0d9911f200a13440ba910d00b24d5c0d99005034621fc43d886923aa054c001930b23f94d769ae9126a3a71394270911f221a157c8e947cb89321f2c04e82f507854dbe04b809d00b21394886911f0836157c48e52d982d24b629b6c509084d4d863e893610c0e449a9b5c21300494da62058336a6cf05f40188078a6cb15d44bb53638a1e10b231fc6170c7d4d863e787d1224e102c9afc80310b14d662eb9358a6bb15742af8977223d4cee020933aa6b7157c47253598b1a142c88d41558aca032c0aa535780f24d5601a90fca6a3192c21b530f9f92061c80252d982ea05f480292d91f914b2e0678160a54b0be48fe51c7a596109a8d5d1231a36347c98791ab0c1207dc893871b0e121c8c8909125216a4c247ad81bd03720be48d78336a357471c98792a5224612f468d8d1f26123d6c0de81b3200a4d4489282c5013646ac9628fc9080a4d4e09e8208a6a306cc80281b9037a12f468d8d1f0e121c1c8939121081646bc1048339066e0ae417891ab027a3f22977d123097a21ec9848f5b037e06cc88f92ef20094c06980911aa69f47649a6cf5b1be24d149a5c0b721694d1e17c809c827b04f409f8388a61f448c9878609224e) (ReplayFast.packedGroup 6 0x42340f781bd03720cdc45b91af224100166f88ebb269605a40458df11d764c247ad910d09a61abc025841b110200a403d82d3211a0834002807910fe21ec8e9886910be239415a82b102a20b8c80281b301390016106808b1be24c247ad910d09a61abc025841b005212ec002911d05c6064c0c582b11f924014980c8c50196218a002cdf1221a012c20d802902d211f425d911d0326062c7e4900501962184002890d113e054c0d19301012d474e045887f10f621a442f82b523a612ec88e819303163f24992c0cb2009474e8e988e5223a05440c59004a61f217442d92978f7620528ecc3e70f8e2052440cdf11d7643f4440934aa38f18dc94b4c2f8c2e1982440c08b02d237c401484b700f2220420c91c7221a47647ad8c2f25b644940df81b3269a1abc88f90050ace2472973c83f0fdd471e04581691be200a425b807910fa240c43d890b00f6346c68f804b089a10a430f93091eb630bc89284d3086e192c89091c725bf123424d86daa38f471c14d829323934b1404c809d00aa0bd41c451c786720ccc1ff81ef080a0bc48d4c09900aa0e22045cdf12352423404581911f9200ac0c490050196065488e856500f6130c15c82bb041a42d404090fd000e1064259850f235644348e38f5b09c24b6c95281a3224a2464357934d113e122a8e3c08b032a44740c88fc9057246a484690fd0a1e12cc20c820d0056062480280cb00f6130c02284db10d6449448486b312ee10b28d5c419009611344358909084d46a6045920d00f52f3e35986da89b7065488e84b309b61abc9be408b979e022c75d4bcf9be23aec9a5847b1eb60ae45e78c2fa68a0be40f78334979f449423d8f5b1be23aec87e84b7006a0ae468d8d1f0d5e2f3c88e8c2f221a016496d84e123fa07bc0de81b905e20e2488bc295067130be03d8d1b1a3e134c025844d185e243421a84370a3e19243259121052e18e435083330672093c3bb82f105ea07bc20281f90712015493680ef024d30be20c89011226109c2b2850f261d2f3e89286af08f63d6c75d90fd096e00d420c82b902d201ec25f819303163f2480280cb222e44845e792db034606fc9a6911f0ace24744518152979f37c487e8465224a1064886804b179e1adc35a83c7185d445e25f82970c721b8419c824f0fd249b2617c4d30cd2192c239865f086e30bc48682ab10c12f3e26982b9090244843258437121a240421489778c3e1b6a4acc55f0b19255629781268aab189c22585549197242c47f48b78c4e119421445558852192c47f890b086d120631c86da88f74c2475d42118b7224e4488408f8ef61fba045c2c1211901ee108911d00f6131c241847b23563aec891855521fa022c7ad88b703464d340df81b3224a447c80284d1221a0164952808f1f92120401e82db00f91206891807b08f6120c2638211223a43f40458f5b116e068c9a69125036640140df911f09a2443402c808f1f924a9485a809b1a36347c391871f224e4d3c890408f8072143c970808f113a188c48191c6811f232c970408ba6f6448c8d58ebb0aaa256403d84d9223e022c0db900509b6449487e8211223a1214240847b26c20234846803b0c5608345e786cb011e254c4aa885f1166240c06480cb045e10b47e483490a0a00f4083408d807e0b4403e408b80f6136488f84db224a46ac75d855521fa084488e848508f6448c4ac808b1f92485c01e849100fa25dc89387d1011a2f3c84682d126f52f3e315820d0d964b9c158408ba24601ec26c911f09aa443426d9125098e022c9b990b48117084488e90fd0a1e036403d84d9223e136c892912326c24c943f8808b0a2a2f3a45bd11700f515568d58ebb031240140c88fc9019605a4108911d00f6120c23d88b70346246444e91d51112240c49690fd0072143c2aa48b780f622dc7ad9117a3524b6c88b90b4916f46ac75d8189200a06447e480cb02d2084488e807b090611ec87e80390a1e22dc48c889d23aa2224481892d0aab039c213858d0aaa446a49dc86b121124a64bb880326a922de045807a843f200c2e54211a1fa448c8d58ebb0982065403f803f211a18ac00380830572481c7e4807b04224d348928df1005e131c242848108f60b6c10692a51eb61364022911f036e4af480287cf01961b2c49d8866842301ec26391ab1d764b947ad84db09b24494494911e80f7448c8d58ebb04223d6c10f90fd096a106403d81bf223e06cc80285670d5a256448e8915116e240c96f908d007618ac1068429239208aa96fc21f23563aec1088f5b00f6068c0d99005037e447c2b392df223a43f420c9123096a1ab4245889f25c23f2401e807d1a36347c16890b50e461c7c8939121269e026c3869124a69f06e40de92c5258e04f41a987a705320ed2970c0cb02e6054a96fd12323563aec1088f5b043e43f403d81bf223e06cc80285670346130496b92070106009c01f8fc905724234441c62b019612d420c86ad041a122c48e8915113e22dc4818153045e038c216421f80f608447ad81bf223e06cc802856723563aec0d19123032a246488e84b9113e1ab4970848a842337c48d58ebb00f6068c108821f224612e435690fd083224744518919122a240c489890d1106011401791f50122448405582e305da42d489292df091a124c96786ff221a1924977c44d086d4b7e89184b92356))) (q (q (ReplayFast.packedGroup 6 0x219e2b3815290c30b8c17c91250d5e0ac239dc4e70131188602a80570711148626993508a2313cc29385111242249227ac16708ff0f9c3e383c28857005412943bb91d2249a1dcc41d266103a628680e8845301741c440e9825a039a024c6b300e6478a023c3a502910016002804722390016002802900f637c49528049088a03a4886930b1eb6138402c92db23fa10fc0de90fd04de11949ac830082af137c97940e9a66a37c2024c005005201ec2618df126660124886930b1eb623f496d9219034606cc7e490fd200a143c25992e11136109a024c005005201ec2618df126664484846841b00964c2c7ad8229243201fc7e4800b000e43f428780990966083424c91ab02c24c92023c07b000a00a4952847f26163d6c96b8007008e012488684e125b647f421f81bd0caa1964180404980f600140149121211a130c041820d21fa106490c8fc905724b5c0058df126664a9485a804b266a08a496c87f5224a401498091e0808f01ec01480050986020c87e841924323f2415c92d7001a001c6f893332242423468c8d1d088a11c427092db23fa068c0df81b30452446c171911f200a000402380490a1a04bc2b38861111a228448380e908560d2c3b6862109ea055c1dc83bb0e7513d629084f490c301ec0028029224242341068df1254a42d413c933300de346c68f88b510d208ac8f082b10c3e4494354934e845301ec0028029224242342618083041a48647e482b9254a42d413c9333034606fc0d9911f200a032c2b3886710c2218c45a8875113a08a403680dd02a5448626182d7007e021223fc0291be24ccc03d8005254a42d426191210106483487e82b9211a08348ee88b1116a47dc4838317056211fc45b530b805237c403d8005254a4c2a999c07b0052130c0028027005a021416b908ca6631acc99352a589860b540414b7f8eee4d824e5c0ff0f0604024dcc6090b4d231e27392a491031b4419c487fa53e10a23fcc6b70aab1ad43ac447b849a094431d835a8213148c21a40299d7637c4084847b0aaa00a49a5464b8ada1d6435b84a88c6701c427386b30c7218ca014c0051a36347c325911d097600a488692db26aa06f40dc81b3235e40140ba89b900d2272a014c64b223a12ec68f8d1b262e4494014841b09a6220447f90fd089a4dda325cd1f1a3601ec98b9125000a192c270805926de4b6c8fe843d211a068c0de81bf037206cc9a682e305e2147c357820d05820e2488f9005056210142b388c7113e24e443f85b91f92175c9a9464b80f612fc68f8d1b262e44940388029000a443420d804b09a64cd487e84b722364ccc21a890d1222243c48089390852109c30f85050a1a3f244a290050c961fe435484a3122a168c2b393308ff312fc68d8d1f23a61084254855d26e5192e03d84bf000a126427285a3223e175c30485670b6e1fe4893455588f604246f88ebb0aaa4d2c9ae911d2242001403d8d1b1a3e443402584590c96449435984e7268a0be404d81b3258a1bfc87e9005080a49440ba833516fe0b4c313908c8c97106c00288fd0976134c3258437121a4dce35789128aab3aec6f8810908f64d2c2aa935d89c2016496d91fd087e10f495281bf03720bc4387c6610ea614ca2aacdf122424d74014807b221a012c87e84b70e1e423445b88ff1216155489286b309ce4d1417c81bf0dfe447c32484d1086d155626985548e1f443403d84bf22421c3c89286b309ce0be404d886526e3494437f470f883601ec25f800509a6192c3578437121a240448984270aba14142d186090e1e449a966c6b309be4b329b7c639097e0b4c14b86e10d4e093c3f487e726c30e9c3d6535d88da446a9abc01f04a14cbe997835a82133aec6f8847108f243f420c84b708f64d549a541038212002c08146338c66474a9aac05909c201ec68d8d1f254a4b6c8fe9125037a06fc0dc81b305c60bc49a686af235e447c80292c50ace1014473833910d20ae416982b1041a42329a7c6550c3a474a99ec5770eb14c5e9a282f9013606f40dc92c5235e101419b52a7929a246c31751d3897e1b5c49dc7e90fc215b498b8758925706cc9b7491987c62502440c00511fa12ec35788e490ff05c495348658d660b4c36d404589660112358c4e123f9141e286842689b71f8c3ac4487897e0abe3f386d68117189c21440458a1e109a002c00500f60114906908d1be206447e4802b032a44740c490050aca032c04581690d7e346c68c8d1d1a3e083426d910d09c2016496d91fd034606fc1718919223e228444e91d5116a21a449682af05620ee41dd847f090e1abc3588863224a011c024809b254a4b1485a838b04f221941158229123e1db449585070b2216342ee87d489b7001403d920d211a08346f881911f9200ac0ca911d0312401406590fd0966143c8d54045800a065488e81911f923d6c87e850f096637c4022802b0312401406584db224a4c2c03d86b30832130c16a920d0db6423430f820d127610b2002c8811be23aec002847b09c2016443f9125254a4d2a43fc0290d5e4d2c270805923fa0b8c045816900f60b4c84692db041a068c0df81b30562447c80288c723ee159c44f887b02a601e406584bb1f92064c88e447ba67a3aea002c8811be23aec014808b02d20014892847b1eb643f425b807910fa240c9a5807b1a36347c169934505f2) (ReplayFast.packedGroup 6 0x23ac4bc53cb8d0a19d46364c098ce61a0c3438c08a793128c24c93c78f221e3c37d53c580b610fa9e1c04101fd11569e093c308aa116470d53c3a78245bc2368e10a783114423584671c254efe34887aea77b1a3492845ef8082040c08083410bdd4eee34186870cf6301a5f6cbed0cfa1a146334bed97e219e45f653b98d56133447246c18d8223929dbc8030e0116ae02884368b4b169424885aa878b1f041e24593a3e2164a88ec1c5223a005c04c533782ca4cdc0b053b5922e23fa9d9c3af05454ec60c587f4a5c31594970459192621642499c8a312654ebe09f840504114eb621389310b194eae1b98146a753130c90b46298c5205829d3c4ad084d4e9635682b4a747012c21a53a1805e118c2835205898648129cfc73f0f591b863af87988db31b6424986e0a73b111c2268e1a8d1309bc330455980d61a242ac9272a7371eec90fc5bf243d4e662ba81628bdb00942f682690711493e92783faa3cb1d443a3826f23c91ef63de87bf09514e5e1ec87fa9b0b19b44b14d7da41e355c6be80bf1b094e56003801504a94e4e17e81bd01394e4626081950b451fae3dd88410fd54e3e3b1879ea71b1ee4959538b83fa1042358c0590d614e263da87faa70f1d9c1cb929ca70b0f3c1fb537f8a7e25829bec06503ce36da9bdc54b0f394dde3be92bea6eb038409a43c582b60f129b9c3cf10620e643ce927d07ed4dbe35986dca6c31eec408535d8ad24d6627184a8a6ab139c37f51cf9006473a9a9c0b91d894d461f68814a69f18ac84c534d8a061fe2153c03f054d4d2e1429331917e2362914d229259518be14293310c5d4cde1f28940a66b128c36d53338ade168a998c91b11754c9625185a2a617015490853078c06087a980c0c3000947de0c692caa3c70654952421f89c6087a8f0c48b23e2162a891c187036e4b2a43ec78d0d41155637086db0f7a1552431c2c1041a01e4431887ca23f13940df8098a23b13948fb511b837e0812889c7e70c12169c25186d6a21b1d4c35e50fd836e081285ac40b067142363f385a09eb7133c7ad503f841a08aa802c6b305f2139c04d93710db53f2605c800492b7231c02b895a9eb7132426584cd207a44648598f59222637c60df934492b74d1417c92c5080a0a5419749218186358210ecec3017237e20b7c0a7025702b46b040059be243f44ad8005207e018c490821d098244740b79005092205a40bc8fc9019e05941db90fd005e130c89184ab0d5a478485a8f5b211a083431582c302553d6e490806302d2023210ec06302d2248490b821c91d31acc380421d9eb60874270841d00c6001481f8fc902f244740b5900502d2248403f856f124201bc254806302d2002c3fa8165038623a210ec005207e018c7e4816b200a05e488e856f21fa00bc0b48921221a113488d800b007e059484683b70182020c10e90b4a237018c0b4807f124121de3c0887680c7018c6f845ef819a0e22031d0fd1242001481f80630982447c2f7911c80c7446c490921700c5447e49084c1223a124488d91e300c615942af9005223e0714965511b9242018c0cb911d031a40142b28005207e37c487e85ef8bde446a8f4d1e9045503be01280ef04a917be01784b30a12118c2f78931084d4b661e99202a24b232c21449279a32071e0e38098921f185c3ac48c389ca0262216c03b0c5610b244ec6ad11c922264878914845f10b4282822e90ef092491e48758d5a244a439c8030df52186260818f00fd11f6259850f008a24c449340e587261e6a031cfc921fa00e44908005207e37c4430911d00c61304005803f211a11f406090b501ca063c2b7816501060edc10ec2b905aa448c25a862b0d5a0834095c2b5118610a2072cdf1000a40fc23e91e31f9243f480280e50096443496d81a3223603a6065803901d103967e480cb1be2001481f847d12422184031803f211a003c003911d0982478c09590fd00721064037821d113a231443a911f09ca15a48fe84a905c61aa410682b110be21cc443806d0442039210ec0cb10ee222410e886288fb37c44ad90fc81d303a468e888708fa47540a948619be243f47e4886112b60112430cdf1000a40fc06090b521fa3f2428784b323c604ac01c8907120a21a444591f101ce249c06480030196447c80284e5038a15d404e934702ce0b8c89283b70d5e0ada031d1e31be23f2487e803908322484002903f223a130496c84e100b2030403f808123fa42d40c782b905aa0b448029123211a032c25a862b041a2184462890310c6018c21452f38b4e168c3bd87bd0eb14b66490911d098237c47e490fd00721064002903f221a012c22680c100fe020485a818f05aa0b448029123211a032c25a820d0c5621ac484842890eb032c43a47c78f8e0f9c407522987ca0592022c0390089481616a8080a3ef07142ba8099013a12a400982f511d2059a8f1cdf11eb7001481f80a91eb5478600293068bdf14242f751dd8a46156e21392050ab53aee2b384d789ae239268cc0991a3247f268fc3a506b5347628680e92452109a43fc87f00f1223e44789329a37284c33f8ab08393071c0e483889a330fa499b44ff89fe14d24acc1a30131249e2ef8958924b033c0b249219d76001481f80b51be123f6254816511d31f241e148a18a56140a117c0c90006041c1a4822e911b08e40124875834e)) (q (ReplayFast.packedGroup 6 0x510c004801b04a248e41828a93065e3b1478b89f903ba0b047a1c06f05863a3a78bc07300e24c12762ca3b0012006c128818380de01c40518e7b1c8602c40c140a380e239cc05182c51e8539ce162902a825704ac7234d918aae35de3b193f6830701bc74d82c31dd1018e0318add00f713c4002406380c601ec0fe81f713b227e491b832914a6496c0c18a7e957f364472c80b91f0d1fae2cd87f086131dc43d4418380e601c4044814d0fd635da03dc06303060c240fa807b13f11fae039806f00e238fc2b1c0b91e2d01ee037807105ba0c9c529808900f6153e72380b91afd0c260c1806300de01c44d48309241e019c55382df052e11e225cc6ed10521ee49cb4183943e48dc19b818313520194184c0710612105e9848d7e861301bc6b0418380e601bc03881f503f627e44ec817f14fe053403d8f15014e39ba0bfc07320c904a603782de80c7006c0048a3b2886018c1288305247207fc19c4063947601bc0388ec513f2018c0fe9293288e2762031d237066a3b1454989ed13f228eca2181d700e2098c0318afb105204a4577817f06121b8c988838d07320e5c5358af313521a4c3bb841682ff510c0eb838107c629fc1fc88f311d64abc9c6901d029a16b42da89d915a207ec29b8533135210e427b8aa7157e153c6c3412995f620a4253849d00e2192437486fb06120f8c53f87b9287e0fe2031ca9300c60e341cc8a6b15e621145bf406394762a4c46e8a7f13da27e4a2185d703ae263c039806f07e623cc47a88eb114a018c4d481fb13b201dc0a68e7302fe060c73b8e712566142c35684b90d8e13ac2b191e080c7075c54989ed28860fcc47b896b0252080403186c715ee166c3f587710ef62bcc55f88391e81018e0b4806f00e24f740314ec59476510c0eb806f00e207dc0fa81f1152626a44ec839700ee48dc19a826307d20c24371931115f6474457b86c71d894c4603983d110520fec47992af0ff61ecc3dc931114fd512e03b8e46a8931ed43fe544794a601dc0448e46860b28ec4d4806f0036002450f825100ca0c124dfc317064a0c8c4df544587c61c02900c01b00122dfc9008252a8870c3418d8319137f294c54989bf143d51060399224a87f23cca1ed2af0ff54a364c6925f07f549369268132a03b1ee43fe41a983524072575caeb251950ee2cd819c86bb0e8c3c0824306b950de3dc85b30ff9013e3bb9436809b013402788e0a49f0e549278284a8730e9c1ad5437874e1ebaa1ac3a70eee48f2a19c4a7092a0b4c36e5431894e125403783a304760b7c91e87810efa1b5a564c78301f649b255dcac915ce162455d542f917a0a12a15d2af117141961f18e409f1701cc037942a834f419479381a71f1541960d581a520c950ae0cc81fb2856067aa16c06f00e23c9c74380a720ad50ae07984a5092a0e941ad93770f061682564d42b0b0a161c564542b939e160c4f04f7d920624526c3c06f00e2361c6b48ee1015a393a6c3cf7d0172029c6c34f7d9efa028470d5429883a107c9e55427875a211c95d52d183660624968807f0026123404c542589c2016496d843d0346147c2dc52e589ca06fc9725423874a0d5aa10c0c720a5454e8a9916d283f0be4358541d81724572a0dc5eb0a1631324e5c9cb0a260402981c0072605506630b865ea82f04a42eb8206a82b034c0d88160a82701640ab54118c7618d43ac533589224cd2a07c39306a1363671080b11b1950361cd80650505193e30a864ea6db118c9b6540b8d6612fc9ae92f9095110d631c84c305ae2f3a108c4570096148c1088434a81300bc22f93a6a80f12dc01a8426a80b012c21b5403884e5006498858aa7ff0f7418053fd8132081c02a8057258d4fee0918532a7f318e436c537583664b6a96cc1bf25b542362b4860321190ad696c82b486cb0e449ba413b822a2582099c13b06ca04ca9fbc3930f3908a602d8228a667063c99953f5803e003408253f3850a4fc6938879ea7df0f849f453ed87be073c1ba8410a30719fc9394e299c524fb4710845b1c1938a68c18e2922c54fb6231846922b94c9e20e9326a7d70164270843c9c53117c22d8e28a7d30eac20853cb823a14d2955c38106e205227cac91b12d110ae003842a9ee305940b083e507853dbe06592aa9e8315443b0879c9e73170c1f688128c4b189479c8f410c463d0a312c6250c4e18ac7ca46259ee218947b74f179e2e02846d64befa7962fc43388beea7cf0b4c9b74f859f0a02e46c653e58caa1bfc17f80590a66110a9f1c4f109de303a98ec7e526393f4e7e9850d225945be234846308ae45328a7d3e322de117c8a753e3889a114c8ab45118b6214429f0c11512454f5607c93d499af003403f411b88c6115c8a841178236045c0124cad99ae32b40598cbe99af029405f8cd6999f03140568ccea7a34f049e88e02a7bf12d4311845d08514f7676280a71ec94f6e74b80a71e6d48ee318856ca46b047c0124d7da41e35f491d9234a7b3196c22153d78f221e3c38253d58f060d727a9cf531d62395c0598ee89ea74f5487280a71ea54f5605f80a51f090b361669078a7a742fc16390949d3b3a743158f028123024477384ad1da5024625b84b122b5014602884d501214f462328459229948ee059923aa77700e49d34beda7762fb2164c2cb05923a5a072c76301c94f3e4b5895ca79b) (q (ReplayFast.packedGroup 6 0x4d920aac17302a9255e33789569af3212c95b4d1f874a4f52647c11d25412ffe3c992c295f71dcc9484af789361b72579d32f049d1486225852095df0f7418349cb823a14b44e54add8f0218f2568d28b0df50cfe19f833b0a1e03aa553c4c908a6501223ec17908f9294e1d987ac93db142c2c644eb888e47ba030cdff14a641345538ec900c2404c0c489ed1ed206cc968800b000e0d260b08499013101868858061095a449a064c8b31189018603090c3018a449a030c4eb15a2241c45a910b005e0d2484c80c92292018431582c300d240fa064caa71d92294c826910b0986478c90c80c886932a9c7648a53209a442c01f808d25aa0644064d13b0a1e3f5a030c4eb15a2241c45a88ff0a0a2a9c7648a53209a442c0178419041a18ac161903f23d601841a4885f0192032c7eb803d0322041a568caa71d92294c826910b005e001422f80c50852430c56e8fd70a1e44ec26091e3054e2b4256ecaa71d92294c826910b03224ea40468ad1a69e4522275d10b005e13ac2138463226113ae5538ec92216106447f8005018a430c568913b0aca2b740b492a522921ab427588e495a303148618ad11ed22a9c7648a53209a442c20c92d725ca478c00391432292231c2b393b922952b765688f69000a0314861890523e223fc529904d221610642b2858d09d2176c47291430d5e13940df934722952b460569126954f02e48934a9381da009253fd1af067129ae20f92ec94a7030c89349598086256251dc00b001e1fd40e188fc945f0b5c36f4a1f8836157c26888e4942b15d48914a0389824cca4fcd1e9085127b600280ad1bfd276609791dc88b3116429049bf83e64fa2381c4dd09c6197a37ec70309361bf24d4c04d24ce0392042c4c30109263e067815e8df3107402e936a8213134408446f38de61be425447d78f6e1f5a3eac7650f6e1b0c3ea497b8eda0d3a4b1c07300de4c6a09dc5b10275237603780711d7e029c7af48af8f0603e468f481f81e63e2a3ffc25f0dd6258a3c3c4a5093a4a040f985d08ba71d7c33f84ed873a1e6a25ec39f1e81105e1ce86850f4104ce032813287cb1b8c3fd436d87ae50da197c4a7093a01c495c830283ab048c0ea4305a5621ffa0edc75d0d0a1e6a094c769069d00a61cc875d0f6e0fdc47d87d4803348dc00c84a7092a00a436d404d8ec60d32014c019094e125436b8029143e0c2ca208a7f009a2a4c1948a53030604a457941d1874206963be923c830721341d691de82530f4c12d833d0f0a0e7400284f115ba213c09488210e2a2bec9cd91d115a227e408a9278809b001400c802907e20cdc171944114fe0f2c50f8395067a0b4c15c830b131e01bc03884eb09da013457d88290f724f6c1fa88f311d64abc9c6901d0ff6159c10686e726f104a6037807100c73da40538ec8809b13c456e839507d647444209361245e27e42d685bf0dee07745688aef0f16045412e867506da238c45788bf035e02b4145402986160064253849500e601bc03880630252013419683271526294c36b9431244a0f345358a7f071a0fcc47992af09722bec01484f109de2b7455388410a3a2bcc0bf88391d9105fe05c84168253006425384950db6018c253849d064e294c0d2808905da27e482581830e01018e00c84a7092a01cc03781d7009a0cb454986d703da078c56e943b13b1013600c84a7092a1b6a00cc063003204a4549804d03ba079c4fc89a90232174a026c1d1061605fc0318019009a29ac0948a93071a076c193830514a627e41e69341030616b457d878710524a344bd41db80de006c004825503b639ea182c071064e294c141c0891e41076e00d80091476095473941d180c626fc722417f843601bc0bf82df1475060e0398071268249041f6927f15a2072c56e8bff285a151c4d4417f80c605fa094c04d003600240948a3b04aa060c0bfc2c1058601bc0388f43026335c40548e5682530cb491b404d80e20134549929324b6294c53f9431055228ea086c0f302890136039806f286228ec02681e703c626a44ec80a381e60662026c06f1cfe0b14824401980c601cc03780a302522a4c00c89f913da0774026810d01b206644ec8e7f02e23faa086c0a302522a4c0868af703ba287c1ca831f00de01c416f821b026229fc46e817f15f6294c40f825b01120fec47b88bd142a0a0a098c1dd00e607447f58fa5029a03cc4ec410d83ba01cca208a7f03a24ddc93589d8809b018c051806f0036002493b401980c6028c0948a9300e601c40ed804d14fe23741f28afb03960f4408c8018809b018c05181291526076c50183cb003204640a4401980de028c00d800904a629ac19d8a1f02522a4c1ca831f131e006403889a903ce01946ad83f31b66323c6e18d79097a00cc47b804d112a0c140988d93021a03fc0b48862860b00cc06e80db10c5076e501806f03a204640a280f313b2078c0d293091cfd074650f937d135104a650f807300de006c00480710252086c129925b05ba29fc1858329067a294c12d83d303a227e495a83df03962b4408581190f1626a41cd91d72819074604481a503b6077c0ec8ec5135106960388f208147287c039801b001201c41288305065e028c0e889f8814728ec039806f00e228bc0518e7b1c8606947354a2f947628bc1608f4303be0764762cadd13b203cc942432f9476) (ReplayFast.packedGroup 6 0x3f020a7c4ad0832053c85d84cb0906178436092d725a2026c72284e7083234347fe8d0b0ace3d0c4ba855b1f86064409e937d034621d42dc455b825e156a4bac4e70a3e148c9b290d489074b5c968809b1c8a139c25690e91a0e34247fd85db1e864e747e08191027a157c2ed84cb095a106435691e108c6141447f810306a64d5a0a7d2d725a212b40df92d908e2434c0a78f870a1217ac48291f10b164864248897509061c84800856523c1162e2568515189a181c3908fc51bd24002241c4830992162c3e890da829f4b5c968809b1c8a139c2568d0d1ffa342c86a8f4309921ab49d8802f083214547e1850d025e4e840658bc711fe2414472888b029e039a869c4e7038e4b640df92d725a2026c72284ad083243a46838d091ff6434c1c4856509921ab448a8903008a3f049d8c191027a4df29c5c0c5217d3ffe20c8fff271642229cec045126237a21a4c007001606cc0c48348a7274a04842538f8ace0b0c441537d8132004c07f83a1040137a62b2850f02e616326f3d3111252379c6f4937d0e1637aa9bec7251bd143c671d90ef0996176c2af870b21d614248f050ef8e1643c271dc70b21dd37a66f38e3b0e3237a26f3c4e726fa37a46f38007007e47f46e382e32501379e6f192d125ae36a46f285650bd614246f380591bbe13248f0c4ad083247826f3c5090bd612b420c911f1bce132c8f0c6ad11ca478447f86c308494df63928dfaa3af1e4c3c785ce9d6b12b4758c6270576475a494c92908be116c6b44929a6224df449484c909963a9496c8eac92534df46af8ea91d6212b4988841912523ab42f08eb51d561b062848f870abe23fc48291f10d82162a75ad37d1d624e4c9be8ea926223ac46af89291d5a17846598cb5095a1064273871d0e423abc75a916f1c8a026c3048e6d1e86159c1ba84090f4e216c3fb938f1d4a01649a0851f10ea16da9c7c42f0a4611c429b8c52925312b40df938f1d563e1c47f890b223e4b640218ea50e421c2c21b8eb512523aca9c7d38f27271c2c759538fa71e1c8475a538f837e23c29c6c6ad2717159c7be91eea6fb03149be47a58712095c3d286a092531924494537d8e4a35c29bdc843245d4dce0d993b0a6db22bc1ad877d0b494dae1ee840ea6234c44002520b896a10a490586caa6cf012c084536580b24d029b1c68d0885244e35584d312254d3e2598f8681834c440605347a69e4d1a9abd1ef28124d56841850921014c469a39311269f030c8175347a622376a958c5232561164e2c989048f931f241e35341887a4cf6221865508f14cce32e8442a623031498850638a1e1434831532f88f210fa988c0c71b6d4c162ed8dbea5db195422152c3803e0952492c18d12494a9e30a92a70c9917062e08610a573107423752b58c921fdc38252b1825a156a0b5c0cb02d634724fcc513020924de31589f890eb21d449b5291a4e21e6a946c341068a094a2adc0390a1a156a045c03b01154a2e171927ea50b04641c45281a3de241c434927f8d5a0b0c9c152778e3a1c2c87a52018e321cac8d343e387c60c028a7c4e12401071627281c5229e059a708cc09059a384212bc29104ad49ae06981668caf195c91544658ade058a060cd671d0a0304753444ba4d649dc22584651c2149de8b8844d1c3d49ae22f845d088e3862933c2f5013a0f7c19a488d8496223292dc00b26ad44c614a8353049d06760d091310339071e02a81c6a4831e3c3c981bf0ba948e624884a30db947268e4838500ae3462907c05925b606e468c52018f221e4c02c844299bb0b4c31c829710fa093c1a08cdca3d7410c0be8fa48feb13dc28942b3836625142b7818b0fea058c00980d523d20f0c4a082b2a3d30bd40de80969b6315942af8db09137011444d92e09a8b102c0304cdda5be337417882f51e86101414d833899bb47f404e833300aa06f48d74cdb99ba143c2848cda99bb33742868d4482430be48a48e450d66139c3808121066a1d442058810a3bb011494f8e42a0e3176c2f89070a3af08344fc51ab8f22110a325c4bf0c952bde2468af6a303134c9d14e1b8996118e2b388e488c3386c23184611c3d386e8c084651c35135e2af86af09ad148602585208bcf179c2fd91a4919f22e446782eea35313940e28098a2df062c0d987f5229f004c04c514b8af24cf28a4c4e5037e02728a1c00f0046093289dc5350ba944c60678166a24f1e0491e51238e7e1d343214f43a58a46a2090c2f909ce1acc7a188c70e020ccc19a809d02420fb41d491cca2271e4c091838890fb1e4443e510b8d360ce2861c7bb10861fba84cc405067141963bc8642a09b14349dd502b823234624e5c11f139527e601d89f890c700cc431501d805e46aa68ec0391a3900a64188028842313441085013897e444a7ebc75d26e524a6271892881d305ac074433f80720cfa4d4c39313512aee0b48aba9f1747e490041db905a076a7c3c02f26d930268b7914e859b11249ce411b88da046a165c2cb05992fbe6048bee9ed30e849c54f4385f24d527a0c76126f522de01688b692ab016c4aa448185a612024dfc03926c525f619d897c8fff0f7c4df413b8a7604ea2d5c66b0ffd01361c9804c89ab13542d54f1787ae4072764c763281d3b1626f93d89ce71dd49df442d896a10b2735c393271d391627393929c8712ec9b34dff836e))))) (q (q (q (ReplayFast.packedGroup 6 0x14847d747518e1641a48298dc3119641ca255c5071f4a04b4168803f052e33ec28382a7098212ac002841b162236f46dc8c91088e011438a88ff1b8a135c3a881c71b7d2c4609682d1007e0a5c67d8507054e1304255808d02d24834002845300564a7c829906d19e61c540e3875120ed141e096920d000a141c061870b1b45141e096920d000a2c44061850696230014061930d025a001490682d1054e130401f829719f6030c94f8e0d1c5a329c38a847d1c7a38cc0e387509197011446584588ea30a5c3a84927874a4db23a8d26906660bc490845f989ca249a283c70b0e2238d2096c0050a0e1d44922842f028611c40618447095a35646b485f9025a4ac438a850d162635b46ba8b110c061452283c751248a111c256842f0dc6356c72d814308e23a1c7498507025e3eb447f8515121613c49b38b130c063a2a3a8c0bd0ea149263f386d888b3012c22c5245a48a492482780b91d01492692280b501863b32922ce031b7202f46b14a3b9d7a4d9c7604521a3ea232c2904861898201c4430856f031e28ea1ddc39d05090d2e1a583ba8dcb1b94219520b9462089451e4537823a14da0e3c4e5038d41b683690690bb6143c2af93ac8e931d2432145079cb6141c7434e939d221c5474946df8e4e3c320b8c171201116562ca86dea0c7102c304820882f705dc0bd8fcc90eb449c0d286d8884f109c8318874a32f143482051898786059a2f3c5f30bcd17d62fa9188a1f31d1c9245095858a42527bac4bf1ee943be6d581711b2d42a68078175226d428e84e925aa12b0b0484a509d852a0a3c1c440e7808a24148f8888b0a1e226c0658de90346505c073502ba28a3fce38a80609f5b04bc2868b109f0b1dc43f74e3b916638ec7c24f9d8582372271dc0a71c753e164598f849c7702847104e2396fe1eb43b982529bc70e2467c83371bb30f843804cf985e633e2683c3471a0d37563c8878d0d4933ee1a08345049933e617b8388978f01541ef8bc6995740ac04c4ca9a35e0cca50fd043207a287c8224bc790fa2f1a651c041251a005402a92f499274a048164bc784a624a61a08928918b08349d248b3800a02f40648751817236da32bc0570cad1af64258b7e8ca702e49224501814e35ea064cfc501921ac416685008193032428084c5a4161182064cfc505ea0be41788501088a1afc03a80c9052e4b442059269098a001422f82cd09c2453c64c920e898b01c41ba83770f4e4c7c27092d925b601640d984c481933f1417185010d7e00d43298275058a1d440648cf90d790326315927f019240fa3a8c2f90d7e117c35e870b19511af6222829b05e243bc96d82cc8ca73f1417a82f10a02111435f82c50ca60b3427092d9229e4b6c71d81b90a661d0c3ab8f9d0f4e3d0a329c2e30a024a2c01a86530c5649fc46288b3207e01a42778e228ca7376422f90a88a03194c7e28501268a06e40d982f922921ac4722809b25a2102c9b482c50d7a0a5400280b90e3a328a35ec035096e10643568fad0d7a2f1c7f9909d2146378c21446bd81721c746ea46539f8a140416282f90d62026c9a286bf006a1af42059369052e0a6c329875101723eb464947519f5a33ea35ecfc50a02139c17c91491c8a4a2c3a886bb10221bf43c88cab262d194e23890ee8a034a7c87c44c5883a1e9c987860903ea13141da8237048e09241a980250d42035c329874f0a021af425450ef837a06e496291cd0e7a1d243c686450d3d38e68cb80b91c71350e38590ee995732ac05c8d42a2df45bc24682b2a5a34a2c030529f8e160012905c45d08b6117c7134e13873a4fca708c62b24150b361668c091c22116c709528b8e4200128f0c0b91bf943e67e48dfc8ea30be48a48e45278e1c0498b8751102133ee67d8cf9262d43c625b8e43253e26fa877c7070e12465a875d3810089328e6528ca30711436e114852f088543562a8879ea1a71e3c37e50a58c56188c849400d803e003408350818abe37da800d3610e013ffe3c6878f10b53eae10481190409055e26f865502ae4f147d591ae9ffb452c0b344d989b24d6a7fdc94108fe21627e2d3091f9235fa7e1cf9d0ef21a9a7d6c62b23de241c45a886925160cdc13a903e82af137c32a81570d4a4f1402e87a707123eae17b88050df93e7635386a50c2e19122f7c13d0bdd3e1e13685ec9c77016421e48759f5614247d6414f800a053c05c8ddb10ea00126f3c0b51bc1378e68888fe88cb062c2324db583261692688c4d108c5343605d93229a171c3438f91949a13108410a80249a0f0d040824bc78c56188c85249758ef219124b6c9830ff524ce05c80bd1b6924a61d0838890eb02fc0a7434986924b420a7c14f0009141e01c85068d8304bc0b980e68b730344289458b8c0a15a44b6455b8dee1a820a7c14f08be116c6f187251c51120e6f4893325c1053e98889291bce4e2c062814f0906001c01f8349223e43bc35684cb095a1c2c7ff4483a71603140a792d721e24b5c968938b018a053c25684e5037e4b6488f81c708e2015c2418e3b1f0e14242f5890523e2162c90c819109224904390870b21f2344430392c70409120e38590ea829f00bc256841909ce053c003803f007a0d2488f809923fa068c17193930996120c2f0855b1f3a4e347da455ba742156c483851f0a4621a49a0927f20f9120e7fd9081271e) (ReplayFast.packedGroup 6 0x1f6439b87da983719e43704c1986820e8c1c44bc587d64a5a1fec68d185d0fe641f928886c30ff41b083f897871d8c94a80e497830fd493e80e48bb316b42ec8d58937326e460c8bc30b6a30724dcc9b9178216bc5e249b98b6216cc60d42cb88c642541618e968593118c16482cb1d4109e613c82812125120e259848288d312fc4dc446788d2119a32bc2910cad344620d8d109bd312cc6f44d0b8e4a342a7e9c4b32739343605f8d0c926702fc4994fc18e4a48027d7c72524ed3e9e2f9907099e7453c6794029879600a27b2c6051f81085631a82149ec3033c9144345a41a0d126d1c76f1b45162e0e0858a9d83116c8264dfb89ca49024dfc2d327f1076e1ce81da89ff12cc4df411f823e13fa677c5df19dd34fe6488d3e9bef137c9f248fd80e623f2441c039110527b6039911c81df0104077488f89464bca22bc45726cd118e0028463220d13a628584e9111e1b02274c4af0bd627b2231cdfb26a637ec6fb80c3015a41247b284631d82451c35784e911fe3d82760cdf1118e349c00385db25ae44da274c46309d237ec0568f6501863eba231cdfb1bee02b47b280c320923b0480784ad08323d8447f8463228e13343578fa688c7245c6f8934505f2139c69381a30996159c23185bb0d521fdc3804fc18ad24e427d7d0491d82403c25684191f4f386c4728d270aca4b9489b4f61a25a37eca04934f1fa6481c89b4ec19bf63b0406190489d8337ec1a480ad1ec922162d88d2689ab221426a4df7a17e00140a780b31ec924c604d8e451e8518c627193b687df202c1ff83ee895718c425546b5885224c42c74215842a196c35a4d279bee00147b08d271f8134a60c8808c9a4f0014760913f1f4e45048818d27029d32a6463805505f2499c6544d27800a34a4693871d227a4c5c7d74fa7800a3e9c385913e9f9f06449894fa7800a3b062618ec09f4b231c02c90049ec337dc0028f611d8302e47604f619f4e3e9485d8df7000a481416a8007007a020c7e79103083212b422f902b228213348368f610d5e030c8228349032a402c8759132a0db37dc829c0ad000940ae00288c71f8302b47b04faf818641127d6c8c701364c2a7d3d13f1f4a42ec6fb80051a52349c05680c31ec2411438e913d262e1c2c8a04fa59bee3ac606280049d3b0b5c36d4e938df62b4497c449b89361b5a72dc7d100c138f601c80e69c670e0417f4e2d86820e8c9624e278fee16da165c2cb27a5375e68b8300991320e46444c47904220a440d8c46991320d46444dd3a19243a42878fc08c473a7431186271d3d1bc6378826f086526e63f389b89ba3236c4074dc58c0e4d7a487c5710ae6128c271880326de1b6c37d87e3121d236e25f908c914f09ac30d866283030d3c0c088a711b536fe34280e49b730eb43b988510f59369e41889a89b470e440708350858f42c4163908a990b05d46704c458c823572621cc451b46310c4148c849b47209c41e8c48988b20e441b88211889364e75f8e5f02e639ba6accd59233a176c8c34d598bba17948be4d2d8bb2467c8bf85f123351ad635a861c9a3b0e149d548f180c21c9c815421f8ad2087c95188f09a2f47f41f4809899fb12fc3f3936e99e713849074ce98eea1eb266fc3e107b61f3266cc49723f9324664880b91931334e02c84e1087d324665b8c91015a3262648c5df192234b46748d13095a326422f8cf319b2334c66f4cf38bbe0d240c492a5199d334e9068cf501960dec1bc836f06fa08346698d230a1e226c80e81a325b6345a674c5df23c633f40628c98992300f490381911921329e65980c5191532463a2875706820d1c2898106962314cc9a04a1f85a60a5c31c824e91971eb4350488b84f63ac23aac4c324311d4635984bf26b9192e15e8cb68ac31b4432243458eaa1d141a2834105a200fc2b0863d04a9177e64c80c319d11586168803f052e33ea089c1132745149e25f83b88a430be427386b30dfd07162ba81c48a0f12fc2aa87e90db112ae31b864a88d3117c23444678956116c2338e0a8957381422e8e2688d311ac234916088fb42046fa44338c32198219fd18d0bbe4642174d3310699000619f8001007a4814174929f20910cfe174833f1b6d0d2e89293a2867f0ba400282eb817239fa174c16b00024c04002803d240a1c2c6fd42b7859a380a0c7c0bd1ac105ae002812d817a4c046b040eb8c6e48ea000c0011b6e00047d28001207605ac0968001253e03ac0c7819b0106130c824418f82d61abc00284ad025a000494f80eb08a610bc82490430986011404088ff000e46a450f416b825a00142558001253e409c10684ad01d61304041818f1fd6032c8cb901c81d70b548244001800a141c9808d972602001422384ad253e05ac255812d007214843a881790be6143c9ce93ad02f20114482888b067e15842ae848911fe242c483886908fa143c1068001056e0edc6d581c51bed000601c84d305d21bac175843708660004029878b1a3a03ac1a585268ea305ac9808df48a4312b46eb8dd109860b542f9847d01024e746e980072352369a0b5c00502d6113c22984471c0905ae002816b095a141e0618dec82d74c046cb93011bda4a7c980812d098205ac04182d51bf505ae0969301031e36ac0b58df289570014096920d054e130428384ab0a421d4422384531b7114867d38fb11b26)) (q (ReplayFast.packedGroup 6 0x11c1ff91cd043219ee335867b0cf231b2562c0f3237d26e62e78b231a4d26ce2e780051a4e05bca2589b890eb0e940a340d786b61d0c06b46818c3e08645f646478cba11ca10cc66908f1072e1d29127286a191c6038647115e074410c8495284603cc25285a9074a449c00c84a7093a01c491e873f286a19a4195832d10ea1bfc3128681039607fc205880f15d601820e5c07300e2258c0e589b28d0319a49104647915e074410c8495284603cc25285a9074a449c00c84a7093a48f43a08743286a19a41a08647065647346ec91b68c8f03cc45789b712c607fc6c386470cfe1a045718ac5155e14ec21c8ad4936f277433f89b6843340bc10c4c6790320182632cc650ce61a0c6434c6598ce19c46324219874a19a41519423074a48f43a09435224e19a46038663083a2fb421d821913d940bea1180f7074a449ca1a80ed068240bc1838f45180d19be5d5866f168141e65b68b7310462dda7a2c26b1e8940be1bf8d1b239a115620e866908ea1154554866b1559346e20e866908e6115468d8aa8980f30148dc8c07190d3fde1d28341083a08a44f64f4584e227b2750ce3b253523f61ed8ea1242a23f2750cea1257d23f67a283db11fa4b2c72048fd8932127c24888fc972f0f6c1e14b2396462e5c5c985b517412e5e2d985b1172d2c8e5928b230b5e2cb27f9c0a11ebd3fb602b82f1012d3ef67ae80ad1be53d161d283db06b63a8639f83c29ca33aac0598e508e4b1c94867870b218d1c96392870d22bd37a602b8096887310e429a4ddb816e37d268ec6eb254d2c46446912695273af487f88b308c528ee1d2834107123474132826113db03dc549430784ca0c1a360c7b9255e0b9c9cb402b8056142c36048e7a162239c85c80051bb6117c51d902f216e3a84588804513da3ef483c81912242053c7f64b119fe6349c47390b9000a176c6ed8a3b205e24148f880ad1e8a0d240a78ff70eaa37a47de49ed9bb6001422f88e7217228ec817804523de40747de48e7800a239c9968f4491cf42dc7508a3b205e4b5401f9079041e0ae4007800711ce42cc0ca84191fe6349c96d86b109c20d240dc82e31fee159c002814f099612b44f6856b041a4de43578b11218142de7e48ddaa03b486426184629fe742c46ed8a3b205e001447380ad21664b647a24fed815a3d12490c55f0bb62482760c45b000928ee9808dda94071aec25449ed897e03a42348ff3218124860be84b10062111c28793ac91cf376c00284ad124202e40568ea11e8a053c1a4920d0eaa3fdc83c8fbd0196239c85c850f041a4072473cddb000a02e44738ea092434d1c00248e7a40e3ef46ed90b7000a030c76080ad205e23fc7a2890b25ca115c693489f95a24d82406c4b708511fe67e28ec28f531ea48fc87710dad1166002845909af3adc245c0b91bd91166002848b2782135c45987f9101a4f7c47f890b02de358472384591d8e37c451d480d916600bc6b047f9800a22cc4908e7e8b8339fc0588e4689af43ec4598eb8891744144598ec2886708ec60e4305860a0fea183c26100490ac63af86790f350a6e3e1880c8417106425984d682b3098c18340e980e2139c8f6400380e2326c64c815908c6130c90282d5000e003c4638ded1bfa10643578005223a12b4001855d01d2082c0008def09c24b6c35893eb19a6345c25482f10246444c219829b067248441d686a70c6e1fe429584f708fa073c2e08a028417001488e815908c648146f68419000e231c6fe86af095a000c8f1911f08f903a6002911d02b2118c9028ded0832001c4638dfd0d5e12b4001847101d2478c96c847c81d3056423184c308e213842228005223a48146f68419000e231c6fe86af095a000c01e8d9705aa020c6db80e908fa27b40cd40e9a5b6068c27088611b5603a46f94159841637bc0ac8dec8417001435882e31bda082c22d8df284174a04245415982b2241c43484b51936326400284470562372410682c3126e49fc385827505c637f439083371f5a01820acc4b50d5a106c002911d088e13ac0018dc9011a0a9c2608df5008a15946cb818d1b55000e47288ff000a000c6f7815908c6082c245cdc905630a9c168848d1fd9082e6f7815908c600142758dec82b300149028007007a231c6cb8ded1bfa111c000804523c637d2001c48b113e239c43488e511fe01c420e805925b61ac41718ded000605646e482c308c6481401e8d971d8237ca0acc059118e37f490681538e16118a001c1a327060ac46e480030416023401f802502d205640a98daaa23b13342648dfd283e37ba7f6cc9b19321c2c38e8dfd195237e271ec1731c793c660598d7e8353124c99241a7834e3fb40d48f18a2071d4c3a6857a9c2300ec70850bf8e7e42fa874c76100ca15449394c078cea301a802d0050f35301634286710cf2301285fc74d0c8942ee3499298a12b1ba44c5508d9316420637191ba8237112c8b0811b1c1541de3768685200a36fa838c6ed13171fec399873992be262a30dc6eb0e6625744a7896b0c9a1ce43cd421984d6186c10c506d8d02089484948fd9c820f0c067857911f941361bf8371053913a60658565005613a2824c567042140ae17e91c49efb1ab47be500f896a24da805c94f12b940169e7873291f720d41fa88fb0fa93a5e9e692b29ab3096c1878069051530761d181a48fb3) (ReplayFast.packedGroup 6 0x1d1c0128aeb029248541ff83331b0e03b407b826d124e072c3c991d71646351a3a3c9bb13a227243b08aff1c2609744ed46599b0e119443a80f7033212040b6805f115e0e941a089250e8e2a8c340865895470a5c11992b913d91d1e981814907fe1d1a492cd870f2a086c18583a5065a0ca449289c9029226cc1ff8928936703b407b86f9136527264e089bb18462742232c87506aa0e9423285a30f5911966c3887501da066424088fd074a277c02381ff07fe07cc2058b9d1652272443b8b11169e2a8c0e589291766475c2d9846495472dcc13682a916b927261a0805f02da12040cc8875008e0ffc3a389df1b0e03dc32c8237124a24a47fb89b39e8a258e3508474924b21f46a44747852e352484e46598cb234844944465904e467a0ccc14103f203cc0cd819928461304153414188ca23f41d28ac5094e1244492816303e60502232c8fd074a11940799213131d11961d28145074a0d6c3c087770e7e1d0c39e9283284612040b6844511fa0d040ff83ff03e607e42058465213a4e64408874723620ae45918b81234a3c047f491dd22cd249e1d2892914763e1c1994481890211e40b648dd82d2249c40f4747931e057c92d94228cb3084c12845639972321469244818cb205a40b688fd074a158c3c091270d2e18e41ad848107061d1c3c7824711ba1fcc42987ff27d2263c0468cb91a2a032485448dd874a19642b191270f02120412387470c7205a445785a50fda168e20581488947123c24f85a289030e9432c85630f020d6c8938239094612040b6833307ba3fdc2384659894605a447e88af074a0d0414b8c1d284648f457580f70e7a169403e8c19235d158e25183a5068221f42b186a10eee50d45798b7f042648422b1cbf5094705a40b688af074a0cb402381ff07fe21dc32c84a30b4a11e40c1887d0ac519661ff816d074a023491e94350e7a158c23c44a3874a21dc02383ff08160cb45bf84a302da017c65c8ec30ac724a4350865908e1128e02388fd06520ffc0f9840b094623740ba8ce11b5624a47f6856291bb011c1ff81f3074a348c6fa8fed1fe5207e6c98f9f02e305f40b844a382d2058c9cc84990922128c97c809d094e1c047e2800500c21c5476344a7811a485ca114481894a1254039806f00e205a445784810b524c6c0ff8abb1f8a3afa240c3a5115e05b425384a5092a01cc03781a515d605a42d1931b08161fc4240847882db26cc40f816d144e27220b6c9b3103e129424a807300de017c45783a502da129424a807300de168c98d840b11ba289c55148dd800a01842f888dc82db07fc4b1816d0b5206946bc8c209853096c7094c2384b60eec1ce876127e1194e74880011d05087610e80048b83001432985c0944f13bc00249b393661e043bb873d00be0d0402383ff03e624a47f68a27235e1a9a513c0051ec602b46fc49cd964e02245ad49b3874a0d0491e835b008e0ffc4d9879328524274494821313da09b419982d3184526ce1d2923d008e0d6c2058b7f18424afc0ff81f307fe03b407b805f11fa22bc1a08c2905a626cc6da8f750fc215ac99a8d2b282126ce91e82d318420d6c4c7808d068230e410986f91fda046c4d9828f04a22c4413683329367123c4e68a27136530e60e5892921f235546a68ce3198a1fbc0ba8b8098530e9491e804706b6102c5bf8c2107fe03b407b805f18460ca41958c29042609b41288d090c79308e023840b074a48f41ad8b7f18424afc0f983ff00be31b461c879112523d14611849709421c02636c08d03963fb47508ec29873308437e8c22985334ac4944c23811a308c61489291fda3a82614cd551aa61c5469e4c239e06350c7824c21852e1a9c352824917e9307e968846297eb2bfc199416d9d8640340b6904697bb1e343c7885297b72ec44108bb497032b8c419881b17412b8e5d88837173d017e334804f00bd19ce3398b37139a19d47a28b808ce71a1c33989bb1e8a2cfa32ec65d0d66137c0e5870095ab2b543428671167d2b565a086751755289e3c790c30dba48e49a64a238816011a38dc9290d030ffc955443b8a061f343ac424783fe011a0e5c78f07c224a202fc68115c61c6c0e58a23066609241d28c07046e091c00c8bed00be09c451389ed08760d6a513c685144110ee0e583a506aa051a02fc791039619a41d2892907be0ffc02f814501da34244f6841d0cc5017e21d805f26861992511c71b15c6072c1d2832907ba2bfc603878106b64afc076808d144609b449486850ce22cfc56a8bda94471a143388a2514462c4238dcae30e362bfc6038781257e289a57fc3dd0f2209bc4944a278396023438d83dd06522b8c33488af074a0d043c0835b01da307c513826d12522bac57f8c230cea2f7257fc79315fe19d456a8baa95ff2d045fa80771d79289e57f8675144e28a44464aff95fe2c044464c1f8f2233e48fd471b95c61c6c1994c1987be0ffc4c7931a95d707fc0a4471b95c61a040e58669074a0d0411b824905a6006457a8bed180e1e4438d8f4513da10ec331866500be1ae42738de28e370e94231871b00c2102c0a24ae38d02072c47e832b065a090c5718c3918520aa4610410d83f20432571c3a50292072c1478243065a1a041d2834103fe0ffc0fc840b239a30640468c7d0ce220dc60f8ba300ee333256ac07719711a061d283410d02))) (q (q (ReplayFast.packedGroup 6 0x249a4eac75f0ed62e324e4c799124e259c5ba92af2891261e5da8b8f13aa2e7c4938bb0829306641d281490806018240ec5ad0a6e2c8a3e9c3a503320e0c1a0877713921eb2186cb57163a2d545b08b5f16b62d643b587b70b6620742c19449130e247c36187d2857f043449480a3046e024c0e5805f11fa0afc18647398d861ce439749278a96208c49342bf8c3e239c55d82bf16a22d4c5a38b45169e206436089790fa90afe36c88e7057e118a55dc8e70c3e2aec15f8abf8db2118a55dd43504360e944578b5116922d4c5a28767061e2cbc1528693169a1ba412f86c3254d0c360868929014608dc04981cb00be23f4473830d286a2aec1218abf168a0c445974abb96de2d6c1548b4a861b239c45783a515762d6c1868b4a9577449c1218abb157f0afc2318639057a3b0a55dcb5116922d4c5a38b45169e2cbc3b388190d82259c27649dd8d2e013a4d9c7610ece2ec2051c1f9014524a656289b30982481c49449cf873a3d024d9c23703320f7c1e48093039623f445783a5139e1df49bb81a5043644843f887f3102e213c42687b315762afc4ee89b316422d5c5c88b8d16720db412d839d06221a14a178988957f2e845ac8b89173a2cec3b086ed12da28ea55dc3a5034a00fc9bb843300f928ee34284ec9367273c9bb83a5034a44843f8884d109e0d040cc8383258e4a0c086823707be0f2404981cb1365277658f8b7713762dcc2d987fd131225ac60d841716de090c59949b3874a06943be937722421fcc3d9874f0fe2205c01f921700fa12342408877086602744ee8a3b034e2c7459689b3164e19e4551c6ed09e2262a51dcb291372077c79049dd8a9614ec8d88b94939f08dc0cc83df0126072c02f88af139e104c0ff81f913ba2dfc51d8aa31762152c5cf4aa396fe2a8c2a5858316522ecc4dc881d0b663e448a491a493bb104c0fc81ff115e277451dcb89171e2e4440e806093bb104c0fc81ff13ba2dfc51d8bb1176a2d7c5cf89d5104602248cf91491f1d28ee5bf8a3b15472e846338b9c9477160c8ce8a23905e20745d949dd965a2cac592881d0b0646724eacb9f165616cc5da49cf874a0d040cc838313934b1c0a449b9965202245ae4929a84600fc03f49259252249405780b320b924967c180c71e5904361d2810d124926ce1918317176d24a681a8f510162438a493c79913063c5a492c8fd03320f7c0af83a5131e03549cc8237039646c40a283df03fe26e23c3cb9d173219fc59d467b8cf631923a3c4c30dad08de1d28aeb046d1c6e38d85850b0e31e238dcc750b1231fa21dc35501da03dc1a089ed1a12127c25094290875196632c8e511dc508de11b88748bb31764002871b0e7702cc473471b9e2205cc78a46599ebe02944734237833205a41ef809300be23f41d2898f046e158c32c86819bea239c05b80c51dc5196690d848d013a17662ec85f78bee36240598e1c8bef02ac0628f7e8bb337947a780ad21bd158e2b1921b091a02742e7c8e7000a031478c456391ce158c0ba80b71b55158e7588d608903123424885d0846f05a44579339013a06a69038d7c83330e9402f840d12521cf41ad88fd03e607e44c781ff039606644738c9b0352481c05b8cb88353326c11b905319a906663c989b88127072c02f88fd115e0e941ee8aff081a24a40ff81f303f21e4c39e835b131e066417f8301012606a44dc82378ac64ea40a78d14835306a437d4199874a017c1ee840d03e605b617f873b06010506221896281af07cc1ef81ce810f0f74136892880bf091c043848f092a066424083a5046e48540a483ff00be09943a38a3a80bf05b40cc8087048e08dc1d2814908162dfc1ff921510ea03dc0a080d70922123c24a848d0902017c2e785d910ee249c3c9878f1371176690a89b3039624a42e88793164619622e7c341224e48f439e8929045209c44b1423790ea05b40a080d7010e123c24a848d074a2c444f685cf247a2a8c11b833315fe273c3c9887d088611d22e7c8750eee1cf40438495091e27b41d2814101ae2c440b6814907fe28ec494826b0d4211e206bc3a501da035a2d1c5d91a59129e4ee89251b0d021e1d285a3010d119602e84df2665021e340848103321194a1a81d10bee05b44ea89c90e36021c3ff83a5247a1d0c39e8875224e03b407b84a727d224a40ff85cf285210e48d8878708f20c1c35045cf9646173c7e28f0093ab0e94232923d0e7e1cf4893943502da0d041f081cb101e11e48d79348939320b45ed471b8bee0e94232923d0e7a0744a1a8199094e120438d87ff06fe3fb49f481ff157e20b457145f78ffe0e94232923d0e7a0744a1a912710ea0664240830b11fa277c4ee8b7316522e945d889cf07aa2d7404485f7139209647a282ef0dd62eaa4e4c48103321194a1a81d11762072c5d988d1903601822fbc9dd13be2344469894f131a16ac9608bab17663d140e54465848e11945118b7f033212044ea89c90bee2e724eac465115e12040cc8a23048e17dc5c449cf81da03dc19483dd124d17de03085f70009272645784810332119412389250a7e152c5c98793074a21d407680f702da05241ff89290df211c24ddcb6b16e6152c5b647478f261d1a492c9cf0a9627523a3c1cb1371196643e8d5088cb119410d887501da03dc0cc848100be0c2c45783a51b0e196411c88770486) (ReplayFast.packedGroup 6 0x123c90b86808157129c183942913a226d44f189d713be274c4d985830a96045428840a3a86a0a440274093808e0064133826104c60e9402f837f081a07e40f981ff081e0e1c47e88af034a4a0c421884d06b209040768093094e3fdc183881d08aa08da049c37f081a07cc0fc898f0146239a00cc3a500be011c47e801901264a0c07b80ed11ce0dfc20681f303f2263c207884306fe0e1c051826d065e17b424b848f0132485c6be40a39bd2158c0d485f6812700641d2805f008e0dfc20681f903e607fc47e88af0b4a024c3bb9435284e0d6c4c780a3015637a42b185f68157084c1bf838704da0cbc21d40a380be239a049c3a500be011c1bf840d03fe0064207881703ae23f404980a3015630dc61d8be70b0a0432055c05f11fa02ac0cc8be481571d9c00c8589074a017c023837f081e205c20681ff03ae23f40558be30a96239c2788317063a18045ef8bd7127e2bfc43b8971180a1e62055c05f0331028e04983a500be011c1bf840d03f207fc45785a50032103c40b81f3014616243b387b70fae239c4bf8979130225ac47588a901560d6c3c0814902c62b145dd85d317a1058e02f88e7074a011c1bf840d03e60c8c5de414987aa0ef2055c1d701b2376c0c240a3867a024c00c83a500be011c1bf840f102e10340f981ff03ae09640518c8318062ba45e98ae70f0a1d841ce83d5029a21d407b80ed1e8a320433b84ed12ce25bc4a588ab10e222fc08a8c7b029248f410d86f905120eec29b80ab0b5a06b20a4c7430f0214d463f842f0c9d028e00c80930b0a0e9402f804706fe103c40b840d03e6075c0518bd5177e04362a58269139d028e00c8093029a23f402f83a5008e0dfc20681f303f207fc45785a50b0a239c051898f1b5e031480d40a391fa017c1d2804706fe10340f981f903fe22bc2d285852846028c46e920d202a053c2ec40a38b0a057c0b1800b00261264248809900fe1962049c05f115e024c0cc8bfa81270e9402f804706fe10340fc81ff115e169400c840f102e07cc47e809317ee31dc5e58c330eba0f540a687b72566239c47688ef063225ac4c08c170ba61f5c43b871a812700641d2805f008e0dfc2078817081a07e40f988fd115e161c0498bcd186a0f540a687b725664024477898f13020d6c3ad87d6812700642c383a500be011c1bf840f102e10340f988fd115e1d7404985870219024e5dc8be107aa05343db8e970fad00661d2805f008e0dfc20681f9115e00640cc8b3880330e9402f804706fe10340fc81ff115e028c3e785a501260064207881703ae26cc10c85830292160c2a5879904d325c449f84f10c01086659d81998646239a0a4cb41021b13c419190de8147024c00c83a500be011c1bf840d03f207cc0ff840f070e23f4457810d033208640d292831086084c07b80ed01461be440e823713da021c5ab8b5516b22d740a48b60846f27144e889e513ae05244ef421984b222bc4f18b5f171e27845d88b43173e09b413489b313da152c19194230436384a0ccc3a500be011c1bf840d03f2103c47e88af15fe06645af410d874a0dfc20681f903e607fc20788af05c637a4086819916562e3c5d88b43173e02242a5830f1e99066613581f903e607fc1bf83872506210c2538f451fee27144e889e513ae277c40e81498ec2249a086c3a506fe10340f982e31bd2103c40b81f903fe096408688430dfa052418b8deb1eaa02b487341498dda1bac5d7410d97622d0c5cf8bad073a0c3c278861a812700641d2805f008e0dfc2078817081a07e40f981ff04b20e1c47e88af0eee50d4a13884d06b6086c10980f7009e024c051843b010e015c08689dd033205245ba8bb516862e7c3dc83d3061e2a8a0a4c6fd062e05245d489cd0dda3d520cccb1d16aa0f5418641498d861d9418b8d1d16e22ebc5cd87b707a62a8a086c6a310ee01f46be40a386fe0044197922a8127084c1c38271246e10ea00cc669009e06641d2805f008e0dfc20681f903e607fc457801901462bfc6f4810d01264a0a086c7870b4a05240868b3116862c6459c85830a9602247c441998cd20e9402f804706fe10340fc81ff115e1e041ad804f094e024e334804f0ce62b5495c8f44808f011c334804f008e017c0cc8092821b19fc5d38b5b164e2e2c2c18089021905265c68bb116ba26e45a08583021b0c3c7a740a3814619bc5d240a381462cf43368b3e814719dc33f8ba28127011c0868929014608dc04983a504321e040a491268433011c5f68219008d00664db8018833319a490e41498cd2090c56a92510c2e198432e925c808f06641c1834102924b1c02342478dda4e5a0e5c1cb1a1a24cc81941cb9cfa356c0628e848293017c0a48247021a24a4051823703320f7c04981cb082635f48a492f7103a349a123c1ff109e104a0a4c10d1252028c11b819907be0f2404981cb00be23f445783a5057e21dc123830d0fa62aec4ea88e702922e345b98bb117662e742c18a230d8225e43eb4149839608dc08689290146091c4178b9f174220640a4482f915e08dc086892901461f4c47e81cb03320f7c1d282bf10ee091c55d89d5079220bc5b58b1f16ee26ec83c85b3139120be45788fd039606641ef8237021a24a405183a5057e21dc12387d3157627544c3882f02912b162a5912895772dbc5938ba917162e945cc85b31366)) (q (ReplayFast.packedGroup 6 0x233436282ce897b1a4c63884f918d61d7c31f8c15137631040eb84fb185a145c3c1877d18a231cc41886c906c223dc47a896b123e12f43ed8b150b12271228bc4fb185a0e8c91e44fb89f231ac620869318e218fc60a89bb03ae46cc46a88f50fa913e6620869318e20e644dd892911ee235c4b589b3185a1d8c1a780d909f207ec58a929d18a21dfc2cc84f710721e7227ccc410d2631c44dd863f182a24a447b896b136630b44db87630732235c1a780d912662e1c03b80e318a21dfc0a588e70d824a94761879700c2182428b8d930b0613ec27c9336936f19a441c80e4822f045c0a349b38d2631c462089bb125223dc46b89330746449a499c21b04860134616492983ae1f5641c83608d2718fc3ea8693182a24a463986c90c3e2afa494c3b11096477a3eac63f182a300463586c518c613c4620883d1376075c1b088f711f2235c4af91b30e6a30b4334804e8d273004635463f988226ec31f8c7112520ec43498817106a477c639469383ae24cc639836111ee235c349804f185a26cc3b4838d270e2722349c69918d61a4c6378669129e16ac6138263064e0d8436188f911ea257c48f872f0dc60f8c3ea8c309267212c030463f9882075c1cc8839136e10cc4998c2d11ee1d8c4b582b10f3631ac3348671047e1de4368863f18dd26de62088390f2a21540304933862626dc49949c991522c544e2c1fb170d26ee1928c40937308ec14e49b787960fda189c313079a0fea4d9cbf918a1261e0fc92ea93030ea4196840c89ef152428b84f718b525fe1e683f492f30e84206497787ba0ca4206493d86c60d9c1fd927d0ba524e60328dba926f0e641fd927d056124ce6188919184d24be37585ab20161cca494c07b18c5249e11484428c43188404f4129872204a248ac5570f3d244637d826f0e0105e60bc8e5e9207229c3318421004923f635986fa81af046406b48ef894a03a21f4c26307d123b606c8fc921dd2376304885c81d711a4075901291b3400c455c0c908c522a6071834e912704641f691cc91231b3436784a8894b15ac2528499095521d61d083a904a520be1c98bc2903b1dec28948198fba1f8c53547d7a09a4c823e9c77d06b51f363de92dc8f6f0dfc1b882a48d6b12cc36e86db0f9e187c35a471b8c4e40fa2e3c5c727f50c4612d831107751b9e3af918281e703cca1141d387be074a04bd3730366004c04b458d8a1e10642c6892d125e239448186a912ee13fa26cc0050d82422c22d84190dce42442f584af06161c6c81387b7254a118c6e4934f11fe1f347db86ad09b23fc42b28e1b11ca349c2678f5b25b23cda26cca150692349c26c8f368f9b116c2f580ad1fa63cdc1a48ff08f6f06440c487b71f6d1c6e38d80048f6f3f4c7f846e7800a1b9c79b80ad1b911b9e00286e7204e4b548f1800708c6231c38590968dcf1b9c00247878aea058238dc6e701623cda373c0c300051b960618f208d830014351cdf302ab43fc36086e1015a3d7406190410692401c0aa912925aa478c00386e508c505560aa80ad1eb90556351805902aa118c0a786e5918e1c2c89746a3805e117c20c84af221e3ef426486a3200e15940aa8463029e2a4c35690eb122a3f2c48191f509d610a4895908f0c3e02343278191000244ba370c0c511cd1a8e7de80b91d7a0d24061904082ab43fc017845f0afa1b0406286a311ce443c23882d50096481401e8fcb0a2a143c0aa8c0c8d8302e475e46a3a1fe117c06288e7240a4b6c01e81a311363f2a2e2c4fd0b8a15ea343c847101d1a061d4867384c60a72155c1cb00ea3a9c0618d5e82ab032c20c804511fe475442f82ab02a919be29584428cdb121ca05427b84f6117475a465d847e1a7a32cc4e71951193e17c865709ce0a5c463809d066e001c00a8bc68c3747f402a833324ce4272300c323064a2cd22fbc83f26c117b6449929c8bb30eb43d545b787c24be21f4c3e9250916963b4834c8b0f1dd45294139822204e22c1c3f110aa322403045638eee50e20adc15b0781049609292348a530cb42094489926a236209bc11109e603842948891026d0a6e14d92890db912162918489090a17842b189390dce16da2b1c44f0a46121448886e48a6f0d1468945118816371226ecc911a5d0ef62cb8512868b0afc00282910bbe032465b8291068a33d414885df068a0ef425a820d1932117c94089370e420b8c13a8d45066d129e3388aaa8523325c6818c910d7e0a42241cc471912312a21dc1f701310f566488d3a877b0b0c67a435980b21384997432f992234d218cc4e50c0a06fc971430f918225cc276430d91ea0d8215fcc9100090a46667814f19fd09b61368cb31a0602e464b426d84da02fc653426d997a02dc64f415182a24e92055c6ff101d024e055809284d309a45a08687170509a63428683166d09963e68a6a84c3123c36e864484830f8440842378f8a479a10cc14f1af902ae0558ce5017e33c20d6c11b08964f420d4c0c71d99058e0b98e6c821b1b8449e860081ef07cc04c407580ea24cc0e58d0d1bcd03b611190928177137423940ab817602f468240a38356120a049ccb1196a031c65f405f9abe3abc13f8e94808f015c04c4019874a23f402f804706fe10340ff81f303f200640498147115e1694131826104ca0e9406c80f701da263c05180ab0ac6043491b8024821b) (q (ReplayFast.packedGroup 6 0x14547ed8fdd082a17ac3428c5e8503023c020803f05020b941a5cd9f01723992172c5091cc602e46ce42818a1a143c047803f04833bbc05c8e24843b145410e8241050245f47f0850f046f08dc5f44281882a08dc284850d1fc5090628a915922ae3f6420a850b046f1a14627421d898a380c2369156811f023c3f380050e4e01820bbd0cf05ca3dca047c08f007e18e43fc408f8fce18e48fc821d0fc202ec0208245007e009c00587790c3e08dc26384e709ca13840d6941905362fbc0488241244e165c0478005069605dc76c8efd0502148c778417786ca23b40bb9373208d0d9605c8da086972dec5c18b7d170e208c2a291a2846f1f9c31c91f9043a091401f800f001218d436686cf0ef212a414d856d0f222fbc11b429b8d7e13e2120c639035a1264263803f004e002c30f8091046e5044281851f0502090471c42819db235bc1a58ed2848306b4120915b0172382a120c80d11fe242c1208e1f22e246048ca424181721c5471b4237994a34f405c8cc4843b18e423c40bb8c721b443bc861f017608dc3f3821d1a2508de35f8c9106f21eec0078009102248bc3a88d2f043b010401f83450502322c6468439194102ee10e87bb0f1e0104122803f001e002400386350c721b3436786d10ef2504405d8237048215dc14d92f90b6e13da14dc7e71086067c40f83390c02239a120d32708e508de3dd878f008200fc00584fb25122f149a8881523b21f9c42183311ffa0d940cf881f15aa3b0c12090bc81771e3c11b80bb0951090605b8df8843b0104122803f0c6a18e4368861f043a0a6c3f38841108620fc120930f178a0d941988bef220a44d47618fd1217a10e615e90f0848300fc35f84f90d9e08743dd878f0496091431a86390d9a1b443bc9411097a090214dc21d0f761e3c12582450c6a18e436686cf0da21de4408837928220a6c120421d8f7600fc31a86cd0d9e1de435f821d1016200c21c84f9992232f46978c9f016e0d1210ec6cd0d9e091431a86390ef213e427d8bef043913ee41f928f06e248ba27cc78f001e00243a58703046e12a210ec03f0c7208721fcc3391af909063dd878f008200fc005821b04820fe49449351102a476440b87e71ffa0d940cf881f17de13ea120c041007e003c004821b0482205c3f38843107e13e437a84a90aee067c40f8b8316c609a44d444f984362fbc27c86f30aee067c40f84fb970626a45b144f986621bfc2738d7c84831eec0038439048213de1f683eb20560cc46be444186fe198c568429b800e1114220829b097b06b4244c009000e137c21e84fd07711106222837f101619840d6852b088110e69b0800f00121e3c407823726b10a06185836f06f648341528cfb008202dc66182810c9632ec65787570e261ca46648ccb19fa146c660850f17b110565f88be90a962faa1a7c829071a0fd447b88f311ae4abc1a787370ff90fde33186650c32202c271870087e70e5c92683fa87d331549288c5686d3190c169863c86cb0dfc4028660823b047421c435d85ee18c21adc3af07d105c63dd8771107e1fb20b1c17102c63aaa1a6c3d9062e41c2047c59d011d0c6e1c982b082530384094430d87320ac493e897e860f1f043f942c5858a417a0bdca5b106229620bcc30702f605e475f4307a3d639fa167d29105190a261cf927503c907ae346941883cb1d8486a41a587361d7c33f8914830b0f74195841482b70cac340414583be02247924135869a12248da411783f6050a086c54102220d9207ec1e306c103e6368932a81e303f460a8145185a03e41d28c7101e225cc92f8969114a25bc45f8c4118c620ec1cc81170efa4ddc2198b8717e622bc43b81a506b607946288c6b043603641fb854b0b0a19fc086818506ce02e4144411798e23104631883b059d03f607c8c71028a30b4078897324be3104631883b059e4ddc5c381e501f903e607c8bf318c6310458a81eb18e2155c0a28c2d01e225cc92f897110da20ec1cc831f07f60da492b40f998c6310458a81eb18e2051461680f112e6497c41d80f90476305407ec31b06c103e60a28c2d0746318c6208b1503d631c4078897324be20ec1cc83f706c20f341858673184d03c66208c6310760e6455b8ab51e82314407c8b150aae1e743d0875f0cd231ac20b8bf306ba0e8c12180f101fa0c1c15140f998820e64631883b1e82314455b8ab5074a347c07c813517e6174c08b8c6a826b31041cc883b1e82314407c835d18d61d7c3ce8545026a316a0a2cc711882318c41d839902b605147a08c50828b31c46318c411076056c6bb854518b60fcc58a8763073226ec25e8bf3026a036407a834f170e23540f2830c826b0ebc08e8135028912f66df8c7082b731c46208c63107625cc92f815b170e07944dd836082b731c41cc897324be20ec0f6938507ee2f241e5815a87e71d8c41d83991b2207ac4b4897311aa497c1a7938507ee03745e483cb170e056e0ad8c308473167450d41178472092c08b42cf90ae018209ac69318e2310409a8c631076216c03041358d2631c431f8c15137631040eb84f918d60b3c0fd81f1162a2f2408783cf07320fcc47b88d7112a46cc61683a3026a12f47eb87d318e512f62a88c510f06166427b413581b203ec09a855118a10b3e25e84f918821a4c638863f182a26ec0eb8b8700ee1f5410d8c6b11f2) (ReplayFast.packedGroup 6 0x18420f841d0a864954419881b152e2a4454e84310e262a3a1dec48b21610b9e22790c88577155c55941778a7e2b3a04fc2e7013e1dc43c684a1091e1084007841f003a125c01091df16fe4adc1b783b1132a24ec5058513142e04140708fc6813f0aec17381770f2e1c0c35f80610942123c210841d077a027c8de86db0d4210cc41c841f15ea2c04538883d0c2a0e343b68ae50c5a2524437897b01b21054563877b0b2e146a20ac0d901c222a44d6811713bd027e030809f0b050ef604f80610b060b9c3cb86bf083e1e3c3dd84dd238d0aee173809f0f2e122c03084a1091e107c50783bd082a28cc2c1878f0f761b6c31c91c719ee0aec67f43bd813e283c1738061077a1e842c143bd813e0b9c507843314c21b4454a876d02ee1c0c35f8061084210748de83eb152e48bc9b086150dc618b44a1894b0c9a0d8c1b583bd0f422a621dec5ad083e20dc54885bf151e248c54683158ef60ef2173c09f0f2e018418a82e70a850c5604f80610de6283a0bbc09f00c205dc50783150de720d4515431580c2122c04f8177141e1d5c3c68a090ee220a418a8a2d19fe1bca3abca0f107228a20bdc78d0942123c210801d092e1f0449d8f8482ef027c3cb848b00c21ea432582e702f61d5c0bb42e78942123c34c86d682ef05dc17682e71e8d1ea604f848b21621ea418b8a488f53018441c831514b21e861d891de8f3b0c94524464b8942123c24b86ff0d1e1b5a04fc64b07521e5c245809f081d1056250848f0d321b6a04fc48b002e125c1ee83df013e1e7420a8d7c8f3b122c1d4837f0539192e3258a2d0f3a018441081831451192e325848b2575192e3ce879700c210741bb836f075a28a44108a2d0c9611c4353479d80c228ac250848f0dae20b44198a291b7228723cbc7030916432c70580c522b51d5e00b8cd88e97108420e8a972532283a395d2b915611c4e2df85308e0b2c0433c8af08e07122c3818060888312842108497083a1102381c7290e4e431a37ac78f0de71eec53545a5871a1692366cea301723772163c2c71d6d05ee0bd8a488d931dcc321469388de284a344cafb04991a065808821160919ce52c882d14b51996250848f0dba0ca42a14555891e108420f91430c861552330c36f0e8a1eaa325c4a1091e108400e849712761eec93d448b8916003c9028eb68917122c002463f8942127c1d68cdf0821186600b8497065247f2300c5bd15ca20b457445bd906620dc58345b9954a20cc55945b7948a208452045838b0620a441c8b0a8b27208452e4585905220d45864583953a208454c455780d626ba2a1c543153620b454c4543907220d4583451790722b920c2c3a90309142e28585530a862b5a285cab10a8a2a8227dc6690842142c512867d0d0a2bc427d8b008a17108433886750cd628a427d8a208a0719c433a8a2889f71dcc1b444f784ce199a263c77d04a513160079205082512f616d80808913166407a851488731e441c183870f1e0bfc38244158942123c31c8e9c871716b429c43658ec21e621a7cabd158e0d2e20f841d0aae15144d193cb15710d1e29f855113490a6e27280710ae6280a134cb65105a2d9a120c1b7273108de0bc8f708207040c2dc80fe836320244744179868e0354a0840bb836249aa01fc63908f200fa05ac0a11e2102467178d89118e3792047c4b3280500fe0478041048a00fc0078009000e18d431c86cd0d9e024405a80bb02f208dc1b7837b251e2fbc3819251095216f421e4237807e0914020808f012202d405d81790c721b3436784bd046d05e6303884b02f102ee12280b5012200fc120884b17de0a6c05d4179834205e413442418122023c30540bb848a00fc00386350c721b4405d83331afa1ac48fe84e70cbd08de3d48bee82fb244492886fa817718d431c868904de090492840b58122175c0478041007e18e436786d10f9e187c0be8237017602d405c8e2a816b02e47058da11c62132c05a423782fa00fc0038639069505f60488041007e18e43e7861f046e3b9c2eb84bb1fca456c0be850f0b2613fa11bc08f0c72462a05dcef91cce3b4c77e855f0966143ca0084fe816b157c25d817d0b1902460478041007e001c31c87cf0c3e02ec04880b51dce462c7f2915b231e05f4287855f046d02d67738e1f014202d47c1911f20b9024605d808f008200fc01380070c721b3c368809106970c146b780bd014e370488f8d8a860b02b405c80c31caa447c74640918f9e02449f183051c5635bc7058da11c6201dc2af85db09961632182c09101723be47338ed31dfa143c22f855f0bb6500a172c5db0d690a0617c833284971e443c68bee8483002436686cf264e4f2400486cd0d9e122499387bf282108de259859109fd087642685d88177001436686390d9e08743d488170ef21ebc1c580bb030601040478515049600fc233823705020d2c36786cd007e010412580bb011e145410e81830ef218e43d7838b0f52205c2338237050209042788c4c8483143412042818502143c6268c51187a1c4439585f30bb60f44182428185ca30ac6268c51187a1cac2ed83d1069d08de8808fc70a2a506c20a421d8082023c28a8245007e18e410e8467046e0a041b284391da202e470344bd8f22003c00486350c721b34367870309521ef4236c571282110e601f850b082b381405c8ece86cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac5158017118e044454d86e30942123c0078497083a04c435f86dd0dae48141948a5b0dfe4954583839d0d0a07ec2778ab3277a1a3432341fb86161cc44ae88bd1ab22acc7e2868d1dcd04c60fd806b082a296c0888a9b06422c3404f833302620ab400b88c71c7639340448a0103ee170c30842ad857201ac515825b0616044454d8321161a0f8404f848f0aae0a9c0fe8f6927d211fc2088a73135e2a141d68065055a2c1c7108dcf0ec61564708413180d6105452d8a2b002e231c0fd811115360c84586809f07c201843908e3b0262155c0fe93e9135e01946c68dc28263395c09880891d1e13760fb8a00882b005c463806b02222a6c04f8061091e003c1948081000a1c8471d8e5705bf02b46b841fb80d6044454d80610942123c0078ae90b7a07ec195832914861b7404084f105be1dcc20a86970bb11056515841d156601a4918922c85bf290c5158023001e2be412886c50446429a0fdc06100d62ba42de84a1092e1bfc165848f083a495436b81fa8597108420e90ba83f701ac278841d24aa2be404f8a2b0cfa07ec34882cd156507ee04f8023001e494c8c98253214901ae15d806a82cf089457e4137802e125c1d58caa80d719cc0358a27156102d60328069134101ae09b858700d60eb43c680b50642027c210841d0c7e10441bc837f07c21e5c5358b7f0cce1d6c3b988f50a3a059a0fac44f1442282c1138a0682cf28b45828afd14ea1b0c1c78225026904de03583ad016a0c8403087030d11037e04084dc80d7044403080df115204440b38a610ed201840358a8b2572147434b86690d22283c54a8a97071e089412e86c30c2a18bc38b92a680d704441908a9d0e262a3c2c38a8d013e108c29e8a9515f61dcc20a8a0f14a60e3c4cf806b026d059e5bf88a881bb107c07d85990f0502d60888061016a037406fc833152103761908111016a2a7406e8713151e037c2c38a8d03f6267c3b381d716fe29841c885ed0219037e05a811101ba161c5468321153a1c4c547849f091e003c00b84970042271c2d4858901be2dfc0fa8a61020e026403f80e31f8a399206fc9c7151a003c010899f0202037c2a08fe6816b037424f848f02ce161c0fe85a903fa008400781ff0202123c03f849f03ee05841de881f0ac6270c4e8899101c2365c05a8e5e82cf0c8424f841f092e10740b3838107c20f7c5768a050ba214e44428ada82cf059c06e83ad081d059e04f8061001e10740b38557032a481416584710b71059e03083210d120ffc06e83ad02ce4e7c343416781ba12842478497083a059c19486ff24aa1b5c06e8167065a1ea416f41678b4e059a344c83315d9169e06e8b7f0d110b2e23180050fa2111c22f8e1482cf128424786dd01ba0eb4190849f004250d4165847f0b4e07e40f7816719d2127c247800f00421dba2d3c3210942123c36e80dd286a0b2c23f849f0b4e1eac3b5476f820a16840cf42cb859629123b5c49f00420594165881f137919ce416806081bb018441680dc8afb35fc9848d6083030ef46be414d8afa146a06ec32102222a6458583e101ba0e842078111153201843b5811115320c84585806113be155c30081f7077a122c4ff91cb1506053478a8e6f01122364332867281bb044454c806114e21da43b5855713be29c41908b0b02222a640eb80610c021eac0fb81ff091627fc4d691cb103e0e4406e8a830afa05340c0476b83fa1802190c06106420fc2132c4a1093e0e0c1ed82648b0b107c4b24543883a112a1f8c82110362c1a190c09f00c2008c007832107e2161c2c28b7f11a229cc3b787b11b722be42118ab30a3a1a4412985428b0b206c56545438fee125c25086fb013e018440d8af914e628ac581838f044a1ba44ab90ab129a143446a835087e3206c4138ae886430444030881b1535044603081110fee161215dc41d08e1044603083f10a86215c58680610842107c20e876b15f61dcc92a8a2b247e2c0c41a83950642097454287890cea1c4c529833d07962b644d7811110e222e414582bb0d2e4ae23b5c857013e018457c88350b0e2b2c3b5842315664ae428e86690d2228ac5bf8b03072a0c8412e8a730c2a0894142862f0fda22e22c3c00f083e00842c3877519d21f6c1d387be91eb2adc57e842315991f6e20f85990fb51e0e3c1851a90df29a40718abc906320f44184835906a21ba0e6c8c7039920ae415931491bf47f46be448b893e00840b2848b02c123363bd841f0a2522be29f899f28522a3a454c54300c122962108adc907b20f44148aec8d13008c007868904a9145e41e8516905720ac576882515c920ae41d882b161521be41e8ae890af20d40304831904e2a72389c41f083a1c4a405c4210442088c5398af910131e0432247ed92961c244ab47db8eea144a3eac4210ee61912141c1dd05051efe07f85188f5f1dec20f85188f570184007802101fe041c0ff85870c011ea6011800f075a388a263c023001e1de426347a1918e17022a4c0650a921b9a04fc0612516027c23147978942125c3abc3dd1bb11c0e1f084108de70ca404085c08c9b1b0c51e462d8c3217022abc48f001e01fa26ed1fd0b81122e2e188de887728ac5598af920da29ca1dec017092e10ea1b1cafd10422bd2146ca71104229d204fc3bd0646027a143c28d06c60a1a227d20b0442088c53644159536) (ReplayFast.packedGroup 6 0xb7a0cbc06b109250a4205849f091e003c00b8497242a050c04c85d50b8218340cb807e86af1bac582433d84361afc32243058f1a2b1a15bc2b701e60374035841d08420cdc42a91bd05761a9216fc28b24e2076a15bc30b0a6e037403580f3066e09bc33488170842107c3c687a30eb21ecc15b884505760cf40348a8b156e0e541e882df060a030c55683fb0dd250fa19ec78d0a6e108420f806b0f461d643d98669102e03b45458ab7072a0f441828aad04ba1ba4145942b0ff50c16334806b102e108420e91bb0d161b8c55487390ff50b7e210841d212a262c8408aac81db107407642b78842037403580f30f46107c42c923f04de0c2c00284ef09e22a945488a7d0d2e0e541e588fb15bd09be20e8471142630240764269883a1f542388a2114261b0c71442518d864662079c0f3044710740d6869281e703740358817061612842478421001e005c20e82230436094435f920501e61b5c3219123035e1d6c0d6847315620e74276896f117e257c39a872f0dc6197c556825d0dd61ba41458a4b156e0c141f5881484a3088c10d80dd01e6086c0a5848f083a06b42398aa90d86089471a919322d2298c06180b5017241cc1d2862324320d5a111c4a1091e008c007822304d2094412686dd114909a611180dd0616108400b8497083a09a48fe82f90c3206b423991bb15162ab427d839504ba0a1445d88d512361694531824915521d9436191b484d30b4c24782a7083a11648838e3b1cae0b7c7744223a12603ce33e84a1091e03cc111814b09f61b72111c67515e106be21086c881e7037403584a10842003c24b841d0cc6197c137809b0e024da419b88471a36052c90285c081bb28ac0798af9035e088c06e867d2125037611180f315f203745838a2b044a013c539422381e62be4515841d04d2290c1118471056d09a60d780f315f203745838a2b04d2089419e4269835e03cc57c80dd160e28ac15b8269067b50d4539426986160e3c0e688b9117622f44a5891b11ee09a215bc1af1456107455980691b963732134c76d0616108420f8691160616ac8da895714b61c24374832900c22c3454d87a3247e251c54241cd8cd20a14143825d00d22c0c3488ab2835f0374583802301e6003c1298777074e28ac10d8251251a06bc3d688170cd21e34210841f0eb21ecc18581cd15360cdc15b8b0d04d213bc15d8ab2856f205c210841d237a11fc4228b03150a2ba412e83cb03da493a134c421083a0f444c590950dc646ec58141cd902e0c2c4288329108e2ba452d8b0d09e20f6483841af81ba2c1c01180f3001e013c1294149802e125c17186eb23fa45ac71d8f0481e7037458384a1091e10843b980f306d204c636e863c81e703745838a2b083a1a5c559806901db13bc15b40dd94560c2c2508017092e0e7407680f3102e03748fe8a5b04b60cdc1998685080e102c43b8a731b7e25bc45f895f0516356455992b90d1a1bfc58186eb0e6602b40618f3081bb03cc0768a2b073a1e541858421083a1a1406e832910aa46f4581825d029225bc45f8131051505265158685102e0e743ca8421083a1e6c3ad836908e21a92098ca2b083a01a42388ab281bb28ac34280f3102e03b41ce830b0942123c2108a430dba04c406e826102961d6c0d740dd81e60ce4515848f09421b745218131216a003c0408685102e03b41ce87950616450c452814910a603745658761035f13b4167896f00d222fc55983bb0d1a097458140dd8b0a03744d789e303c2019403b8d5a8293212403d8ae881e703b4515839d0f2a0c2c210841f002e1074030809f02220c841a28a9b161a1e3c1f080f3065246f4300866514862c0c342825d02620eec45c88c111d625cc0d791430f023da43ac923f13c6122c3d98a85029228040fb85c3039a3ce20d7c4a1084242fc130921f0eb61dfc56c879f0a7e2b2a098c21b101503ce52d8321161a04c43e38a8507a60cf40888a9b07c2203c39f88131456096c03080ed073a1e143ca830b084218041998f390b7e1a141b48a0115b2022408a88e3240622fc3758d5916061a3455940ed94560e743c2879506162be433f80ed14b6096c0798061022204c41908a9b161a0f8440987c70b5a2a1419e83d30c023ce42df8a0115b2022408a854911c2238c49189af115a22fc56581af077612242c281d9044a09a2079ca2b01da296c12d8af90cfe0e7418588170ba625bc45f83bb0516086c112806514e626bc19b8d1f093e123c010840b003203cc08c85a902c2155c98d89e281db28ac57c867f0f2a0c2c210841d01da205c2e9896f12be14f412c825d1606199c8de86e310aa1cbc19486c5148514f657c8a2b0f2a19fc07688170ba625bc45f839d0616108420e83bb0516088c0348a4315660ca442a91bd12c503b657c8a2b0842008c007841d02220c8454d8b0d065246f43508a4304a203b21bec37d0a7909961f082648c8f175c418434b8a960d2a31fc3af11250c4634283108c5f130c517461590523222274c17309d10e7e01a880c83cb0e7c0f24611876647022f6c84f0fd50bee17d8656843b1dc410e45c789fa171a2dec3e126f501ae3e7806a81cf05cc07345b9896643aa09fc13f26f9169e16188828b331244487455989664eb202bc057194514f61ba90da882b124c44742ad9baa4c7a10fc603043d07ee20d89128263)) (q (ReplayFast.packedGroup 6 0xbb452e40af8a8202d424b84a10e0213dc00b91fd0156123c42a885304ca1b5c26e80af160a297457e831705cf1bac2a940af902e125c00b91fd05ce295c52a83a70dd21b0c7cc90f7015e41d2173c7b505ce2bc418b86ed0aa71b0c87b42e785ce26244a786ef062e16ac7aa8af5011219c44fd834d03ee02c481c44dd816a205c24b84a10e02296c5818af9161a0c5c374866b125e3d54058808909ba40e2132c4970942150438084f7002e47f4055885304ca296c5818553160d09962a08853102e125c250870109ee02ac2ab8379079209943c085b50b5116fe0448f548b6b0c5c47345a994ba296452b8a470dd24e24338898301c9155e1d4855714ba10341d3c41f083a181c0fb853113d20e9c5274557892e1284380801723fa0ea427b83170b521bac2a98f550112155c4ff45a9862e2c143768f55011227f42abc1f70819154e18b86eb0ce243d47aa869b0112439c27780b113e207dc81c40f38d3203ca2a0c78f015612842108497083a150403588170aae212442385a90dc61bfc40082670cc619a434a868f0c9616c42da831714a229645258a550aa61b0c60d93cf0e5916d603588170842107c148873321ca1d644ae86c30eb625ac5548adf15ea154c3cc45b189de13c455245a98a8201ac2ab88490b5201ec52845a989ee161624b801723fa02ac247800f062e0bb457086eb21ce3d5405380b101123acc81c89f703de01fa176c31709e2439c1768f4a89ef108420e84f68aaf151429e4449a18e112486e454d84ce152634a86628a8f107442e869d08dd151618b879c8a83296c18b853d8156239a285c375070a0a92141ca9114a20a0c4fb434b869e0d2c2a8854d15c90d2e4d3834b135910c628589a50862268a285c50b0862151c55e450b959e153455c44fb893e107c24b841d0a6214d409185d089db098c9ff4459883e107409185388863150429d89a687b307cc049835a8643123c007898700fd0b9e377939683db07b40f381e9152107b64cf81ed134d0ade6eb8302834f47f468b92fc8263053c5808ab115ae069c21881308527431c31590e483b7107c20e92fa834f10740a790c505ce431a098c41d229a0314700411195f22a5457a8da714d90326088806b153502d60358321161902ae05a8421083a02ac3349299019204c43348543023619c439541318192107421080b5015619a494c80f3089619a408d866b25722aa208dd2b9155903ce250848f084206bc3b9823f0261032620e8421016a02ac33492990942123c95c81ad155a19c43358ab1155203243b983270261032655684970942005c8fe86ff07b2292a055c0b50616005c24b80ab02360a5c14981a7032e0cb419391fd019203cc04f88170942125c3618a9b14b60adc37f8b03125e1bac70780ad1ee503ce04f88170942123c36b849715f22a5452a84590dc61bfc165869501e62bd40ed8aa888b3108420e866715e20f663758e0f1ee602b48af40c98156069c0cb811b016a0a5c24b8017064e47f406483690c5613621e9d25f07e90da620e8368819310742e080c9188a18ac1b4c471059a2aa216fce0d283a3b5215bc111102e108420e82cb0cce1a5458386e315661d7c0edc39903a713bc80241a78942123c05586d708c505260768a628237128424780ab0dae118c24b84a1083a108405a929902360c9c37f80ab091e1b5c0a48af114aa1bac8a24149883a108405a9299091e1b0c5818a5b0dd645ac0a482a72149046e05584a1091e1b5c00780810236065e0cb864d1485065e36386c515f1046e7818e350172464a055c0b50942123c2108497083a046c40b811100d60c8454d8b0d065a0cac1f086dd01564a6431e86ff0e7e203a055c4a1092e0a5c34790bf015504de1cc8bc0823704dc05a8421083a30040d381d306d21d6c237841d08424a6408d8ab1032e2ab20e9cc010942123c20e86dd029622948b4821b08964ae455889a914c5069e05a8c01026e1284247868f0d3603b45598ab1155a1d740cb86dd08c5065e185832d064e2a2c52583990dd61e6c9e7872e826f02d418584210d7e300409b82970d3619143c080ed15662ac453186c70726039451a8973065a0c9c92f8a8b12fe292a076c41d181203b209bc6bf083a052c11f92b902362acc3638a3481e710843ad87650eba191457a40dd8942123c0078017092e231c3798700816b037403582b7081609bc079830b026e051442888490cd201ac40b841d08e202d40768ab1156e076c16f87b512ce09641b392af07ca0ab20a2c41d08e202d40768aa5134207a40cb413781ba01ac15b840b01e619a440b830b093e108420f8497285205143c68851108e1e8c2e58537026e1d643d981d3034e2bb456789f7074f16d469341a7834e0e9a0e9c11903a50e9e247800f13ea281427885af069a27a47e2832901023b920d3c1df09e2416c2d985b115b5065e2788dba828b50a406e806b056e102c137830b093e125c20e819710a614dc3c78137028a01a490a81430b8211c42e691f7154a142c0d389f0828b0adc06e806b032e214c3c7830b0a6e04dc20583d315ca13c41d38a59028a48544ff43d386160374079866900d609bca14819710a60adc3c78537026e102c16f825904b6484408c83a713d2294452781df09e2151482b43a781ba01ac15b840b091e003c3794197856e065c06e42df873a) (ReplayFast.packedGroup 6 0x2bc13080e512d2247c46a80f30156108441789a901b2086c1348323032e06144ca8129142e05342318131163628820a6c06b102e1284247841f0d7e1b5c31b814d0fb109a6132806b102e26a410d831d06460b6450342658646282a130c323145109461b081e313bd076e0ff91da839b00d443f41afa0f63fbc8418fd31f69066603383231455065e1918317141104d603381350a79056e2818a250d0a2c020acc4210c86483431e41358646088a098c0ed044a1b0c53940ed8d8628aa057c067015e450c07640af815e03b2088c4a1001e007400b84970042107448889030df503ce1918325141d03b6250848f01e61b5c0d784a1091e1b5c34b8067015603b40cc8a1281e7019c055841d0faa03cc23981ad0446044421d40f38faa019c055841d01e611c4076826902232aa45318323044a1b0c84340f380ce28ac5398af906460e3c3b6822505d20732057c067015602bc0cc8a2a815f019c011800f04a61dcc0558421015e18f416b80c991ce001405ac0bf018a3582057c06b00ce008c0078253043619a434b868b015e03b45098a8b14c62ab419183950b4a09749a540af90a2056a033c0ab0942125c057826300ce01ac08881350262086c0ac83dd01e608fc06482cb108e02d2064c06b102e108420e86c315ea29b44d4866925320322079c0af0262086c09a811100ce02ac0cb80f303b601ac40b84a1092e107436382510cd21c7c38e870702fa439a0edc21b084210740ed4251946226a452041598262086c09a811100ce01ac0578421083a05640cb80f310aa076e8de86c700d6205c5188a3f148219c44d441598262044403380af04c602ac2508497047e0564165823b0df602bc033811102620564035884507d60ec40ed82930d7e098c055849705fe053c12885b11a5e3b347a1807484a3019c2a3806a83b7019c0358131022202bc13180ab0942123c0078497010208fc0ac82cb04761bec422854703b508ee00b8497056d076e035884502b716c4002415980d6108420e8855237a03240ac413182221afc055848f001e12f420e8421015e019c035815b04c602ac14e83b110aa46f41508669075e04d408886bf102e128400b849705c2065c130869b0efe35f404c814f03b60b1c0988a31132e28dc070882e830b0f741904135822204d40c241f7884220220c2c4a10842065c121878104c104d61d180af04c602ac4dc41118156019c250848f08c61b5c0798111057e02bc035885507d61b74149841f25fa20048e39318822304440ad80ae8223123c2508111047e1b74007808101563d4c0a782de8223019c03581f7052604d4250848f0dae086c05782630156125c13282510476044416583b115a2061417f411180d6108420e8855237a032408842938f1a1e3c42a42658606053c8b6915d0e320b9a128c48f0046003c04082551ea60e8c0c241f78942123c36b80af04c602ac1d481f715de053c698818483ef0ea4250848f0dae02bc13180ab092e4f1c94981859a7e005c24b8099029e4b14866942122b904d6250848f0dae02bc0558017092e04d41ee8321030a02647a9418587ba0c8469f83d8826b0ebc250848f0dae34fc05782630156005c24b81350f1a0d6c04c8f531c66486a09ac4a1091e1b5c69f806700d602bc13180ab002e21543c783eb06b605b2088c1110eca01ac40b8135152e2a6453091b51f2a0c6a09ac765161e0614580813514e106163b2806b102e1e6c6d3896f14de24d48da41598436065c11d86c302210326382866b0ce22bd205ac6fb0601019e15d841d084202bc03391bd016a0c9454d831d148602ac5599427083a06b432e815a80cf02bc24b84a100ce098c37d80c901da2aca05ac067015e098c05584a1092e107405a86fb0192056205ac0ab083a02d40accab309de112486840b5883a108405791bd160602ac14884970942019c9e386e3091e4ae4334869b0d3a1b5c57c8b070ebe02d440b81591536212457484f121ca0a4c802819720fe0e4c128415987320ac44b3894b1b0a0d9c49b81e703ba26bc1ad8a00816b0fac03086010e2602d2064c421083a152205ac263002e00840648185075207fc0fb889680cf02bc05584a1091e108420e91bb160602d43748b0d07d6056403386d704ca0b9e0a787252199099605587190e1a053c8ae4067815e099424b8017015602bc210841d23762c0c05a86e9161a0fac0ac80990f1e0a441ad89af00ce2acc34d846e80cf13bc0338de0816b02bc210841d23762c0c05580b501e62c1c33882e721ea1a6c55984ef21cd0b9e05a80af04cb0c741928a43153608fc0ad40b5815e098c05580b5064a4ffc54d4251847629ca05ac0af084210748dd8b0315f219ac250848f0dae098c05590d9219e43dc87a81970c560f8c8448a85047637ac539844d15661a7458380b525d22c3205ac3f107ae1ee44b680e4815f02ac25084970a821c0427b80b5102e02bc079825114b62c0c57c8b0d062e1bb4335892f21ea13bc34e8ab284a3128424780af01e61b5c24b85410e0213dc05582510a8a09945828a5d05ce2bf2132c0ab092e12842a0870109ee02bc079848f0dae09442a282650dda43dc36190e709de3ebc34e8aa884cb295c52a86e90aa50946250848f0dae02d424b8701002e47f4055885104ca16145288a5714aa1ba4278825084cb125c250870115da))) (q (q (ReplayFast.packedGroup 6 0x4a411289fb27c22b4a094c9eb27c2299a08ec1670519037e10d84210dea190c146822506c50376033809304ea0c8c035884f013e0d1410e811100c2037406f41118842107c0ad8d1b0f2206643bc924681bf019c427809f043a0d14030848f2126131c37a8b0b0222066434086e921ea0a9c78280670dea04446a9884f013e005c24b88b31f8a469c68b83bd0c3247cc2aa40dd864609d434287611042424c26386f503321a0412e90e91c2602a64d8853f28522b6a035c0930646019c29b813101be1a141ce876100d6047451d896f117e02a40cc80dd059e0eec034825d023503760338093064614dc09880df00d602a40cc811d0ec2108410d81d120ca0c8c06e812915e2089453740dd80d24ae4554822514c502a604980df0ec2019c1918537026201ac08e8a3b12de257c342842101ba13c439a86bf028a086c4ba813100ce024c06f8685064614dc035811d0ec228ec4b7895f01ba13c439a86bf04ea051410d8fc3088a07441ce90050d561b8c2a580610f9e108400b8497083a1a8422791bb0cce0ae48fe82591c2249cc3928f6d081602a4827414586461a143b0839d09e240143718a3b12de22fc13a841d0776096423882ac81bb024c06f876100ce0c8c29b813100d6047451d896f12be22fc4b392af073a1a1413a842115da03740a28159034e2b8412e86e9050a0cf439741a78842107c20e879103d646ec3ac85b114a21ecc1a641598942125c37186fb0e661a342d841458842107c20e887d0d421d643d987c1048e29f452883d707ca46ea06ec09301be1d8403383230a6e04c4035811d147625a446a896f117e0e7413a8505084210743bc877d15be1a8453482251b460d4418889a710de29444eb83dd237607e406e8986823b208441b8aec80d71d8434282750a0a107c42185bd0dea018404f87790efa131c41b8adf14d2108c1128aa521261a842ad806b069614fc08e8ace81bf04c404983230a6e09d4033848f001e005c57284f101be210c2de86f50ef21df42638d1b15ea29c4112909320fe156c4638a591e7a3f140448e9b13fe01fc3ff81ef0289037e0988ae509e2024c191853704ea019c210841f1616209c03080df0f2206643348159026a2324353419988421074088865e82b3024c191853702622b94585882700c2019c13a84f101be1e44210841f0cd21a3457a81350eb21f943be84c714e20894850909b0a12427a09ac421083a1ecc3e0834d150629641eb908c81bf2c2c29b80670942123c21084970df6056c58086e921ce35048ca915f10321a848cc8779116619141538eea8127019c250848f0842003c00b8497083a024c40b809f04de037c3cb8135065a0cac46380810e021bfc9b092990d1e1a545e785c10fe20da41668605146a3f142d886c51dd104d63cb83a9081d037e40b80670b7a037c09a84ed0b26141440b80df026a1e5424f848f001e056403f92a9082607e49c8921906960c5c6e94159892e005c17188de826b1e5403385bd065a0cac2db81590b260aa44108a8681bf019c247800f002e125c06f832d065602048fe813482b31f045cb4135865613dc2de815914ba295c374813482b313dc2de8135029b1bb41ab41359ece3b1c0508dfc8263060c03340df89ee019c2de83a9002e125c9b5840f23fa0f7c0c18b01161629644ff86e9062e16fa049c06700c2210c427884d012619a406f8a2d143a28a4278854b06ca25c449f813103ae17fc076c0ed0b66279a098c06700c2213c04980df143a2134514854b0cd213c44218a2d0942125c09886fb144a1ba48c2413180c2213c50e884d1452152c1b2896f12be13c44218a2d08421074098830b0e661b8c37691bb141104c6030884f143a13c44218a2d0842107409891bb1412065c37690e6826301844278a1d109a28a42a5836512de257c27888430a0a1284007849700421b8c3cb87010e660c74503897712f20eac1328995020a07a40708fa881bf019c030884f1086128424b83a901be04c43c8826709ee1a543cb87010b6210341d48505001e005c24b82ff01323d0c0f981ef1a0e34bc2518cda8263018406f83a900ce2134247800f029a04c46be8081026a0a7416d838706f6206209ac41d026904c620180671086125c25086fb002e04c20a6c06700c2210c24b84a10df6037c0ac814c830b206416d4159802e125c0d3414d80ce018406f884d091e003c20e85c101021f5c09ac23f08e21a7a06fc48f001e005c24b840b065a037a049c06700c2213c4268843091e003c00b84970126102c20081351302037e19580de826b107421081110cbe28b450e815b144a1ba427891948127019c0308843012610242018223083a1084088865f00c204d422a814d02b2438c685919282b33f047d790f2829b019c35f814d07aa20620a6c3871a1e34f414f80bf241a331209ac06708421de431e815904da206409a8cad19a232d40538d04826b005c24b8131a5fa47f2049c41d0842019c42181110cbe213420f813102b611541d487790c7a056432187dd012650441bc840c8263005c24b89251a2e10341d4822282530e7412e8677061e0a2a076c5ad0b5e116450c40af883a01a4921406780ce14f2055c24903ed01ae5728c2914a1019e03580670942123c07983a106460c7450388770dae2884076846280d7019c29e8265033201ac40b81350cd2) (ReplayFast.packedGroup 6 0x1ec55e40d780ee019c3bd80d710861bd41b7840e81af005c24b810f01ee125c00b80d7021e47f4033807700d6047420784a1001e008407f8203068206e457f86fb025220641c38300825301dc247800f00d601fc0a7872505bd0406247800f0201047600780212651043e03b85ce820301fc6be40d78f5e019a052c3770706103203bc0a50816123c007806b00fe18b403380a5109e102c421848f001e01ac03f8019093e125c010841d00f6275c55e8a3900ee39fc0f081d9134e27dc64785cb266e035a052c0a500c20404098882702510406052830b013e0d1403381010ef61bd40308aed106e060c5854101814a0c2c04f834500c200640338abd104e20dc5668ac701bf1dc437a40a5891e003c035807f0032019c00b8021014a037456689d107c216f49b0848b023a231c083881f0c0a170206ec0670153107c18a40a580c2208403380a9014a1fc2054c01900ce165c05440a58616027c1a2801900ce12842478421003a125c0528597060a24ea052c30b013e0d14247800f00d601fc00c8067093e00840528ac713a235e40bd810102ca207a052c8cd00cd01ae033800f083e0084052810f0616037c04f834501ba166c2f6806b098a059c7b493e9103a041206ec10f0616037c04f834500c20374052806700322af43bd859d0dea1fc457684c502ce10441d6812990422b9206fc0dd00ce006420f80de821f037405280670032107c20980df909e04a455e40dd814a019c087815901ba037c2098843136229140f4831d09e240ca06fc30b0a6e056c06f80dd02b202940338843103226c40f484f119e1037e03380a501be0c2c29b815b02ce03740ac814d0821059e250849f091e108400e849707060f6c1ef893b0339056e06e80670032059c0ad840107c21fc42ce8acc82cf03740ac814d875205320adc0dd014a019c00c841f0822210c0948acc81bb019c20f812900ce00640ad80dd00c1056e00c8159134607a40878a3701be02940338cef09e233c47428819058905662eb80a500ce00649bb80f514ca059c5668171102e21341a78ac709e235dc0ad8967255e05620b8cacd0bae127c24b87ff0ba227cc0ef85b32089059e42193ee821f037c0528067003205c40b383ab26ee25dc0d088171086213407a84f1032e069c56640f581ea043a0d3ca1714ca293483b8ac68343059c03380a501be006424f87ff27d20f6c1f0819d0b3a2b34278815a82cf029406f81670c5a104a0b3c0a501be18b403380a501be05c4210800f083e00840b3840d12f20ddc1b7881905c2131c3ac87df13f206820b8c529065a26040b3c38306f2206416e414d802e037c0528067029a210c2de87a10825037e033841f02ce481c40e80de829b26c451684f103d224e206fc00f091e02042eb80a500ce006406f814d102e21341a78ac709e2056c1ef81591302262450b896b082d056e3fb85d7093e125c0ad41678bae029400c8067093e125c941810f14ca037c3fb814d102e21341a78ac709e235dc4b392af02b2056e4f985d103be16cc82d4159878a29ec78b85ad0b5e116455c414d904e018206fc0a500ce0064566884300c2131441b8171158d02960338019091e07f40f780a52432043c55e80df13e62af424f84970fee17442d98d26821f1dec04940a580ce07f400c80a5157a16740338019119a2af2052c1fd092e005c0f7809900ce006424f841f01be1fdc2e8812913e613c441385b300c23b947c0840b014a438206fc01900ce037c1a08ac90efa1bd456640df80ce05340f781f903ae00640878817108621344d88a7501be2c2c44c89731b21043e033810f029b07e40fe841f03060d2c094c77b0b3a144a087c06100ce006441b84f1030634e45638b0b0ef61bd206fcacd140a26c43bd8093021e0e4492c40dd904602a60c18ac68127107c2ce851a8033019c0c1801880d7019c42781fd0b3617b426281a08033037433480930646019c035884f013e0d1406f80a9003229c41c78129028a059c4d6414580ca368c99882868253108420e837f07920f743cb83df07c2296433389ff04b6053404488cf0509006605480930646019c035884f013e0d142828421002e125c20e877d0dea04741c0837f07ba345c3cb83df0032296433389ff135a053404480651b1d0476941884f001e00847b491f303fe0402054c067012601ac191884f013e0d1406e866901be0184282839d0ec2208408e81290efa4a0c0e883a10dea02a46118e130b26096412e83dd0d023da48f987910bdd04a64278a7507c24d848e8939b0b5a04a208ec06700d6213c030882101260c8c04f834501ba19a406f82750942123c210841d02b21de426386a1023a0ae436d815b237a05120adc00f091e0ae4040833305910476334884f04ea04741f085bd26c24e6c2ad85ad02b60d1c0b3c3ab03fe10420adc7611cd6308c7098967149e0dac9198960823b01840548a451cd6308c4b4811d0b25056642780611042027c1a280df0dea0516054897c823b23541ee83291b46076c4d840a98aa202a206fc84f00c2108410d81d101be04743bc86450dea1b4414682210b6d037e10d842114e208941108af514821de42b040dd81260c8c033806b109e027c1a2806104ea087408880dd0436074406f8779023a29c41128af4823b086c0e8884f00c20e74410811d07c24d848e8939b0b5a)) (q (ReplayFast.packedGroup 6 0x8946d18ec9133e03640718117138d024e033801d1082006440b8a9d10962a643be8a610ef22a5418d8967255e01dc53b84a1092e13dc48c870080f70d041a18a6114ee0e4c3b18077131225ac51d879b0cd219c43a540778f720f5c210841d048e1fec07b8a4880a7006400e806710822a7425084970f224f1c54b86e91a66014c6a78d4b0032019c284806b919a2a32029c019003a019c4208a9d0f222a5c3748793151e125c25093c710962a642cb8a8d0a7e352a00ec06700a601ac40b809f003a037c69f872306890076029801900ce12842478421003a125c35f87e700c2029415f893a80d7108420f80610fca1f7c03b806b0eb101de029800f0a6e0c2c136800525aa177a035c0191ffe0182029c01900ce123c007813100fe020402983410efa4ddc07d84330dea07b40b8810f00c201ec0b38307025201ac57689b1159a28b41cb831f00ca0fec1f988f701b225ac2b18f41161501ae03d80530682019c3be86f5001e123c098808100fe043c0308167060e04a4055937702e200640f6843300d6269c50e8a7d15be0c7c0328093127a1b9a035c067001e123c098808100fe014c3be810f00c201ec0b387f30f660d0437a8307025202ac9bb8171003207b421980fb01ae0e5c03b806b14f62b0450b81a50125035e4ce8995063e0e541fd88f3255e0db478b89930b5a16bc22c89a480ef019c007848f0262020403f80530efa043c030807b02ce1fcc3d983410dea0c1c094937702e200640f68433072e01ac7a080d7063e019404983f300ee2a0a06bc06700a60d043be86f5091e003c098807f26ee05c400c81ed010210cc5148563243213c482b4093872e107c20e831f00ca0fec1f988f711e6036444a92af0fa6158c09c8f1706ea0e2c56b407b821e019c02983410efa1bd4247800f026201fc9bb8171003207b4040843301f62a440ad899f151a283c54e8a77073603b44c4896b112a3d040998a9900ef03642b1405380ce003c098801900f601dc54e878f012603d40299205023a018440c880306f60a4411d854480a703d42d6801900f6019c007848f0262020403f8077153a024c54c87bb01f22a543c78a6115221fc411c87f3102e200c54680d70e8a35dc4b3896f12e213c44a5923312be24fc2ff85fd03da077c2c0857f13de172454784f326fe14940298101021a2a2c2119156821b2a5454c86790e6a27bc00b8497088a461426981fb121a10dc32485ab14920d6c0a04101803203cc1ad854481eb107c20e8531003201ec007848f02620204033807f00ee2a743dd80f9152a024c54c80f50fe219e454884f10fe61d1411c8a8d102e1e3c5308a8f0306259c4b789712466257c436815902761b8c4f7873301e615141ad81ed021a267a07ac01900f62984033800f091e04c40408077153a024c54c83930f7603e454a8a910d7e13c408e80610cf20ac40a6896f06f2257c40a86e30e59024e3dd877125cd01de00c807b1522019c24f84970fee03d408080610fc613ec2e58077012503d63fb801900f6056c53b8a611522019c007848f026201fc24f84970fe2205c076898912d613ec2e5807703061cfc049c0191522019c007848f026201fc2788181012603d490c81ed20b5060600c8a91030245fa0c1c0670fe2205c00c82390fe606043b88d77153103b63dc83d70fee0db43fe80ed13dd056e00c8a9100ce003c247813100fe005c24b87c1078a246404c89ef1492077c0448f2103120f1a03dc07b14d2065c0308167071a019c192818314fa0f2c23180050e3a2f045728771107e1fcc0ad8aec8307065c030816700ce00643e0818325e1065e033800f0262205c3f880df240a0c94148418380320f9c7fd417189f62334218416b84c608ea0b3c6bf057e05320adc7b302e104c6098830b0032019c29b80df00c205340ad92f10f661f040b3807b15222bb44fb812903ba05aa0c0ca8f0a762a320b3c13102b60c2c29b80df00c200640a6806725e21ecc3e0807b02cd05ee53a81778842107412387fb148e1b8c37491bb14dd059e185853701be018400c885b1ffe05345488aed0252059c0b5c00502d60d820b8c947000a05ae23188f30e1650f20b3c019061614dc00b849703ae07b41d981191a3217020adc131061614dc06f80610032019c00b8497107e1bd43bc877d02b601ec5728a6915be0e6418d896712e6252c92f894714fa24648fe833714a20c4c2d581d703da2b8431f828282b7019c098830b0a6e1bd43be87790eb6037c0308019029a1eec50d883f15222a645468a9514c213c433c83930636152c802896712e21b8c919893f02b216b40b585fe82b3107c20e881526a20e044f7853902762a3a06fc01900ce040406f811c829b00640338fff103104c600c8067021e01847ff800511ce02fc0598cb71d6e391c40c814e82530f441e58a8681f703ec049406b87a2259c4b992af24be1ff41fd831f00d5043e00c810f023b145c54888371531043e40b801900ce1dc493081018c8e20f454840f78dc61ba48dd8a9681db16b422c807681af0d2c1a794290a9605da052c78d0f1e20aa03bca8f0b5e2a72035c0ed1459006600c806b002e125c68b80770201006603b848f001e01ac03f80670032213c0c08412803301dc247800f00d601fc0338019081a104c052836f10320aac03a81cb043206a200cc01901ae) (q (ReplayFast.packedGroup 6 0x27c030801d00ce128424b858315321eec8e88785072601ac4f78a8d08462a2c3898a8f022a248c29f85ad1cd64a24408896707920fac2208ad110e2292434a825b141d003e0108053009a027c030801d00ce20e4192834500ee474437a806b0ee22b1c5388af513fe108c19d838d03ba0f3c558871315ae1e2c08a807b01262c040548a5907d6003c0448227015e2902007c2630046003c12a8327002e05b2044c067009a027c1a286f50ee2125c00b801d23a202640448fc5014902a612f86eb24f1029657a80670f760134247800f07d60c9c407808114822f3c3628e9e8113019c00e91d1009a027c1a286f50ee227fc24b801701323cd4812808914b20fac9b0860526a9024e210841d0a9901ee02680611072019c00e8053004201dc8e8809f064a0d1437a877113fe2bd45388497002e026400c8421083a131c514822521261a848de8a59066e022479a4077864a01340308829013e007400c80670b062bf453a85871af22b3447a89b10a3a01a4516402180a6013404f8061003a006403384a1001e125c010841d0ef201dc1a286f50b06161c6bc925515f6041437d807b105229d456689b1145a0384937407b801e00840828a9d14c22a344cf8a97141e038437480651b4901de0338779003210840798325063a28cc11f856080d7037400e4069844a0512029c0670efa0d0437a804d00c2007400c86bd0b050136033801d109601a4026877d01260294029806b0732205c03b83d100f60fd2049c649084219a428184550486190a03dc8f3255e23dc4b5805307a201ac1cc8069102e1e6c39b86e90ff501de026805300d60e6400e80671082205c192807700f625cc92f83fb03c6079c4f29377136101ee0358069003a019c420867100a60e6440b879b0ec202a4566407780ce014c00e8841079a04a448c8a5c809b01ac0348053003a019c4208817009a29d4338832501ca25cc92f8947150e04dc1e78a05078a03f44f2404d80ce0074026801901e60c2c24b84a1108201a432486fb02d61512026c05307a2013403b806b00a60f441cc8069102e19c45e0407780a601ac1cc8069003a019c420881714be19c403b817b0e6e1e6c4b9925f07f6078c0ee89c3078a27aa03bc399131226344b5925f0f360fec3b081e303ce29944e184891335013602983d100d601a43248067102e1ee4026807702ed01361cc8421128e2f0447b866908aa235c3bc86430436013203bc39907a62632035c06900a6007403388411096205c58583250dd20f440358a7100ee2a0c3dc943f128d01de029801d00ce212c0358a71071a210458583d100d21ba41928649102e108420f83430f82246452c825f00ee1d643bc845515ea24bc2d5895124be234c1fd80b105dd01ae00e80671082212c58580690dd2014c19288170842107c1a0877d00d62a0c3e0875900ef0e0c1e1406b87a21ee43fd898d24be0fd41cb89ad26ee0942034c053003a019c420884b102e108420e806916162c0419283d1033219a403b87b30f8204d454184ef15621a54514839500d60fd203bc01d00ce212c0348b010f22108420f807714e20d043be875880ef0074033884b00d22c043c88053064a210458588170842107c03b8a8306861d6448c8069003a019c425877915ea014c1928b0110822c2c00c84a1092e1c0452c84f70dda131c19b8a29044a422203bc3d1084210744a387b900d723cc95784b90ff6420452c406980a600740338841102e01ac03b807b01260294055806914ea282c1e880d714da174c49b896703c6077495789c313d605ec1e287b914bd035e346814880d31e4405580a500a60e6403388170842107c3b180e512e6497c4a380d70ef21a3429b88190eb219143e0821b14f2283403482ce81af205c055809301ae07d44d440d7814a014c40b80e512e6497c4a387630732007403388410842107406b91bb12321b8c0948a0d150240141fd822501860b3a06bc023001e094c3c8806700320cdc14881848157024c0528053003a019c42088170942125c27b86950d1e1b8c38080af073202ac3b180e5200a25a427788d5155246cc51a40af864e239a055ca6d14c61d7c0e940a5864a014a049c053064a0074033884100a61e443be8421083e0d043ac87c102520e6440b809312ce25cc957925f07f61e443be8421083e0d043ac87c102521ecc20e81e303ce077405293771362091c3fd9081133102963d989e5132226d412383a5023247944e0409380ce1e443be8421083e0d043ac87df1032014c1cc881700320ac43cd876123fe2b04346868f0c8a02ac54f8a1724d202ba03dc06b00a60e6400e80671082205c582832507a204dc537807b07f623dc4b5879b0ec202a4561407780d6014c1cc801d00ce210440b8199160a0c941e8813714de1df403b897324be0fec03dc1e303ce276c9bb89aa80ef205c21082b10f362bc43b0863d15861f9c466406b803a019c42086690d06066408d4053803a019c42580191532014c33486710d0a1d2a029c019102e019c00e8841153a014c4258a9900f6108420f80930eb21f0453b8077131225ac3ef806b06ca07944574093803200740338841153a212c54c88170ef21df454a8a610636259c4a592af00ee29dc0498a970b5624645244093902e006400e806710962a643be8a610ef22a5418d896911aa1dec5468093141e) (ReplayFast.packedGroup 6 0x14429c81d1019638242918e04822302b4723410d800a039e0bf812a81973164338867907d1030639e874880a3138c359840b0c0e18c4401820705c623f40d1864909aa014203bc0cb00ed029631384b7039901de106886a805700ac906863900ee043403a40778056483403b8cdd019101de015920d014a153c0e1402b8056030403b80a5085e001400080c30261030603b842f000a04b4000407780560c2c29b80a50d6600cc03b806f09860b5490292a523c62f3c36e802702d2187c31b87cf0222001408e80b59ebe3d5c2578429120a47c40368d2680ef00ac03b86b3061614dc01980a50a9d01ee7e28d5680ef1acc015830b0a6e00cc0e9402b805610bc00281c9000101d603a80c0805700ac3aa80c8805700ac06483490b9d00de05a88e68057173c015800511ce03146cb8dc9018a139c35993c70136391435f8c911e8601dc01b8dab1bda37d403d80310be21024030402b8b9e1acc27393c7083609b40d4802b016a039c0b181d91abe39b475584e91d51076605c84b11b52371c6f280cb058215940ed886281cf365405c8e5c806312bc22380e680571acc2e784e7278e09b40d4841b005641fc6f08ea71ff23efc86f804b11da032c25d88628057173c27386b3278e09b40d4841b03b200c46b38e711d363b8c025802d0196083442f888700563b82018c0b700620af46e78dad1c3a390c10680cb0976159443d885f03b725644c241d99b3602dc73041d3814a070a0e4c0c711cd029621786b30d7e001464880b1015a000405281c900de130c90c82d5240a4a948f18bcf26de009c09b81690312187c31b87cf022237b40e8c4470852349c48291f111fe47540368daf1ede367a0e4c16f0009029639d800481433b340508e0280d70294035403389ce4f1c98b4031806600c47dc40f580e20be42738521013639144749251022a03d20e1cfc51c9906a631980d680d306cc034410f822e043a0d3c5dd1dd9069689181a1a20615ec3a18642833b21049b041998dfe2b4417f419783024be202bd09d00ad0616273807101e649943f787410ee2061494c84750cf5061612988a7180d057e0248811038640ac009815e80bf09e402f418381d2003c236409f8a1e027a0c0c37f24a22b4204bc2f9012d05ee6d581751be905de4038bfc822b12fc08a41719bfe3962092c6b7024905b625688b682d70ae438d416799fa01820adce4f1be23bd20acc56900e237c427281c70bc60c6407185350f8644320a8c70b0e2a3c2a0a6c30b0a6e3c34666931682930be40a2c0ab262d050628f8e2682774b5400584c10ade18a209cc189011904de25784ad1c0d04d696a8007118e3c52099d1e308c504c60018d7e8253351471e411189c6045c08887ef0ca221ca08bc4e3022d04962b980e2823b111c2298d8082371e3c067847f1ff904661f688e8822f15cc35d80e281af139c35980a5278e035a08ac6b3055d044e260806f0ad21394071411189c603cc08740a989860b540548fa4821f138c9e391e701c5043632785c0801f003c14d4105801e2242080c00f0f9903f6007812481d3003c0744049801e012207dc00f0ea103e600784aa81ef003c44640f5801e502a079c00f0f7903be007935c81db003c07740e5801e470a071c00f09510386007823081bf3e9c83540dba66a4cda06bc00f097e03a425282d92669027e2c8842481270b0c026407b888e3f4a036c55f0bb6163a029c5090bd61562000cdb705d600040568f208003024c036903d00a6000405680c5013e0ae481d820d005a012c2648453083613ac807890711fe33ac673827704fa21a4485885f022601ea04fc093043640f4029806d0002412c35f84530bbe02a4239814b0e3a0b0c828862b1821024e03680012096177c26c8ced012501b602986bf018a053c8184053801e02e481e84530bbe014c03681cb0b823a3c7468cb10ca601c429084e701360be4359864924a202744748aa707da243448080d71cf619b404f808b1d01035e169861a80db014c05680c5207a012c229841b01ae3c7c7978f2d241a481478e8027007a3c8c13f8f0f095a022c313890711fe242445a887900da083442f80db0459035e06280d711ce231c00380dda40a118a06bc0d700a6031481c87112069014e05c8e7f00a603142ef80dd11ce02a416a846280ef003c35984c301d2139c037875100ee12943288747090e227c47e40dd8dc2035e000904a815f40dc906902481571e4486940a9918e001c27386590102124c9e340a58d66139c29093c70ca201da04fc4af09623a2204cc1c90c4101ae03589be81270b4417c84e70c3502262b4930680f7083416186ad056a49fa03bc00f0d66139c03884bf11de474a000c001207901ae27386b3143e0be416982970e020cc43dd884324c901a60c3898e80cf099c347925080a702b4372404d896a1ab410691ef120e23fc43488e502a2217a012c8390619008e007826b04e20092010cbed24a22fba00ec0a71e91006613186fe802f3b04360400f802e003c334804d013e018400c8067084210743948583068a1bd408887792532115200bc00f0cd2013404f80670ee24ae433092ad0dea150c11181990cea2ab2007c053009a027c00e801900ce00840078a61152a005c2c38d79151a267c2118a8b0a3a03cc0348a0e802f0064029800f14c20cec0108a95009a))))) (q (q (q (ReplayFast.packedGroup 6 0x324435980510caa00b49e3805d91fa017416a8bcf26de055c421910a80bb017c040805c80bf01bc26183b900b2017c05f4085818a030c0574051806600ac0288085018a420a042c03300560144042809f818a02b479a4085806600ac028909308d61afc06280c3210a02bc2ed8755069206ba028d09308d601bc26183b90aba1afc64880a905aa4a945e7936f02d2187c0d287cf010a062402880ad1e7d014625780c32052027c7d1402d89be1acc32a8e9280571afc648803300520144052802b017a173a015c4c3005600b470a8d831c2e12bc05980b10abe176c6ef800105aa4a9490c8e0102d216346cc402d89861acc01680c5015a3ddc7a48f79254a0b542af85db1ed605a422f86b4817b130c359806f09c6038c08b82d5278e02f2052c051005237bc35f8c91006602a4370405d80de130c1dc84df0d664b3432a80bf15a2017417f408180de130c1dc85770af2137c3598655278e3a4c8e380810e8d014603680a500a2032a06bc47f288a0f0a040c7e30102452a065c73b1afd01b6019806f09860ee426f805925b6171c99e93ea80bf01bc26183b90aee15e48a784df0d664b3432a91c705fa4cd43a388fd0786017c0af806f09860ee402f86b30da21f8c03640bd819602f205fc4df0caa23f422187c50b8902f636d927b2471021601e818d0109029602886e081230d7c1da408189be196c30e8217033101b626f93c72296196c66b861c80bf057496d4051806601bc26183b909be1afc64886b306160b549e386db24721de407987ef01964a9402f8081000e01442618081004e001c0b486bf192201bc26f86b3278e032c36d83b924721de43e7855d0dc6452c0c4861700da02440588dbc80db137c21f84450d6601b405286b5125a382448b84cb017d0296257858f00db17cc982405f80661afc64892a502d201bc26f86b3278e130c16a83b9247203cc36d87790fde032c054855d005a02b4061805f031242d40d0869b02ad017e7918f291e56117c17240518af6068427e92ec806f12bc0364033800a00a401980371d3202e46e64037806601446ae803700660144a0f8c4480a300cc05c80bd00a100ce02f80291bde017c6b0803300be029c6bf403380661afc648941f229e016403884df02c64b6a02fc0330d7e324401480b900be029406b80ad1c95029602f8029017200cc76c8ecb04fe00b40b68907116a1c9c0b58ede80bf02e401986bf1922017c06b811080bf040c02f80b90149040e09585ad0066137c25f86bf192201c402c914f01d2507c2b580c505564b6c0dc816e80bf02e408880b9005a00cca0f805f020605b448388b50e4e01840b5c16b19f904ae095814181720442095c0b9006601c4a0f80fb018a3ab205bc0b721ad01ee3ac852b08f24cfa019c029006601ec6e68d5d00a2357405ed41f0a0101ee0198641006600a405c8e99283e00de0628e94806704ac01980bd014e01ea019c033283e00da095c0b9017b02f46b59287017a35ac019941f018a3aaa05fc4df11fa050422140bd817a00cc095805909be031406192db118e072c0d181b325b239b475685650996176c0ba81030caa3aa436688fd269e1fdc05f4175818a030c0e592d91d5a176c26592db036639b42b286690d9a05b447f891708f2509205ec0330256016426f92db118e068c03a92d9036635b46d884cb0bb602f46b78655282635a46b188fd088a142401d87f7274e02fe9da85ba817b00cc0958059118e357c13d8d62814b02b472440338052070c01980b91c2900ce0e181a9006602e401480bf1bbd00ce05c86b30d7e324401480a51c3200cc05e8000814b0be42738029058238049e080a5017a05d404e8001036636aa0e1c0291d7106ee0618000835300a40bfc17f014e02e46c1417f9c9602b46b241638a4e171c0b1416f8a66058e25f86b31d8a24ec16c936e826f4f04225915080a7116c029412d8376255208ec5111cb1031e92886fc803b007476b90d0803b007472580b31d49007605f801c8057132c2678f7880531acc014811d09ce00ac906807506160b4c17c853701174f1c30d402b800a00a42178001018e239c014842f0002030c05e86bf1922132408e802b0a42231c0548d5d0c92010c6b78451086e24344808d63095a022a08ec029000a10bc00080b1018635fa050c0a11ed900a6014800481cf0bdc1ff8334805300a4073920d01ea00da081ceaf018a35ba07ac2d30241039e0bf8029241a391c014920d02dd03062ee855f0073143c01c8558805300a4015842f035a001447380c51bda37e46e480b5895a222a028c0bf1b8d00a6028809b1c8a139c0eb802b085e1acc35f830b05f2148409088c71be24d1407a8537278e23a433182d5000e06cc1e08f430e821d348818405102203a419b86d5035a11cc71693b3076221740f88103103e2da45c28b8300522de2028c5cf000a01443aa80e680a300ac2178473035a0c2c29b810d00de130c16a91e3179e4dbc89180c10ef21fbc065800505aa130c9b787cf179e187c9528169240a009c8f18051015a02d2065c6b309c61664071405185aa130c5e7912326de1de48f187ef216a102c19a82f305460ec41ba93b30c861d4c3e7861f254a06240b49205004e04dc6bf80510196074470540cba3c604dc16a840b066a0bcc2618bcf26de1f3c30f92a5031205a49028027085e) (ReplayFast.packedGroup 6 0x282019c015001a00cc02d40158d7e0afc0158015001a1acc05484bf10ca01743f486d680bb00ac04f800c808348dc49d4015801a00ac10a86bf0c7602a400a82d705a613e40424015801a33f4020802b0c76085402e9209002a103c1bc8084802b08541b783a10ada149c004801480bb0104015800d097e137c359830b07fe10149f3853704521f849b084792822244499f852d07110106015863b001a085435986bf00820b5c16984f900ba0212020c02b0c76003410a804107060de42b6852700de12fc07480050102059a020c02b0c76003410a86bf0152010403980a50ad901ce039800c808300ac00680a908f233f48fc84bf042a137c359830b23c603d49f3853712764d840208a8916120182054c4df0d664f1a052d20d09f1028631d809f842a02162b68073a46e149a00fc073057a007a028c051010a027c2fa905a80a3014419f9060813f17a42ee9058810b17ec7d385e520cd01ce2f885e5057a3bda036c06d0bba17c4870406da1da179486f404188ce0102006c02b241a003200cc7b707520062006c00d0191019623f94451c81017e3c991aa80bb137c8a78438809f217440084da8033142c15291cd003101260f7833880831184050400d801a001200fcee3034e3b92006c02b00b60b4c073941f001a027a00ac01b04990036015805b283e137c35993c7061614dc10a840b001a005414a909d0452017200ac2d307f1003602d840b001a00aca0f84df0d664f1c185853705a650cc1fc8295046a091484e822901fa0122006c05b002a137c35993c7061614dc01582d310ca1b6424a9225009e00340cf80412262018c00f86f900be0e22031c2f703820fba02fc13d0259003601582d30db2219424a84df0d664f1c006877d010a017c93691170fa5017e185853709be44c4039400d809e005401582d30db2016c26f86b3278e0c2c29b9395049e119c14a800d103e017c947806307fe4274297804880c7018423c806280bf1acc1ae860708163eac84e400da72a010412a800d08f21dec036404f80560b4c36c941f09be013c032805f05ee23a4402809f80c2020639387f880cb1df493687d3052a0fe2031cb7910722e0a02fc015009e067c01582d30db2016c26f86b3278e0c2c29b8215272a093c84e805d26c21c04195860b1f55017618585370fc61f743ac852d0091013e01582d300b6039c02e802b05a644c402080d910ca125436c805b002a507c26f86b3278e0c2c29b8215003e08a437c80ed071204f4085805f024e14b4233847900c64fd41aa8233009e1d645f687dd0b46182c6268b1317d6317c2a880650511018e3bd87f480bf137c35993c7027a08a416981f103de075402f8339066a110c11986f727ea39cc42d8c4300c5017601582d30db2137c02e8081010b0bdc474880524c5020601584df010101ce00f807280bb0104961805c803f0104009801f019a42741268353071233e413940818d664f1c185853705a62194898849500e60334851407380821be41c482291396012202ec04127864e540839223009311e421e401589be1acc9e3830b0a6e00ac1698215002a012402d8a151bfe017431d86cf00e602140bc856324da201c052806080e706dc2ba807309be4f1c0b08ffd08fe035c24083bf03fa02bc19c405d8d664f1c054805d013d01b63fa933e802b137c18585370056016c00a806d00ba0202052cc47090618544168c4880bb0b4c1b8805d0fa6090c36c408189be1acc9e38081013f0b4c36c93352506027c19c406d80b6137c35993c7061614dc0158215010a02a431d914b014a00ac26f830b0a6e016c054808500e61acc9e3806d015f0a5411480e480db1acc039802b042a0c2c29b84df278e016c054863b22960414042806d05a6349c85a833900c217640fe85e508ce11e4630882d18bd02a604286b3278e0b4c36c9335049e027c052c2f7036a13d4474409fa13a250405d40858d664f1c169800b003e034c06a824d04aa504414a909d19f206c2036c05b0056137c35993c7061614dc169821500da18ec8a58237282a059423f83bf122243e484e9098802b137c35993c7061614dc01582d3042a033c0c3801500da0bdc0da863b023623a2040c2d30c76090c936833880db036c36c405d85ee01b202dd41f0b8100560678041061614dc169805d020e03fc23c9223087a005402d909d049901b647483e10661017e26f86b3278e017c17b811880bf444c114933e80bb033c039835506a6452c7b09337045203dc36c40518bce037a019c30b0a6e0142015c02b000900b68f181ba805700ac01680291bdd00ae0148033005600b437091e30002030c6f7402d806601bc01580fb0d7e324426186b309be0ee42b5805d005a4f1c07c811480bb017c02e8dc880bf0174019802b0d7e32440288df911ce017c22e8dec80bf02d46f6405d80661afc648802b0dc2014603784c30772137c07d86b305aa4dbc9e38cfd1276196c749402b805200ac0288dcd006601740568f3a80bb373435f8c910152031483e40518056372402e80330d7e324402880bd0056027a02ec02b1b92014401992d90d7e324405e802b01090146019806f09860ee426f802b0d7e32440288c9500be195402e802c80bf0144019806f09860ee4015806d1af602c40598db31b8e0b549528bcf03120692028c03300de130c1dc84df0d7e)) (q (ReplayFast.packedGroup 6 0x4834006802900b600ac906802b05a61afc014800d065e010400487e30d66003c421840700224b7c37d88e9114e0cac57940118012003c35f8029001a0cbc0208843043a00ac16987dd0d6600fc0be8051093a139c00e400f80560b4c00a82f906690026015920d001a1afc014832f0082002400c807101f6013a004c6bf005200341978041003212fc007821d0056007c07d800900360044432803280231afc014800d065e0104015846f00e60094008401d8d7e0cbc2398011049600845f7941106e6084c0408022803300ac35f8029001a0cbc020801d00e2017402f801880bb003435f8029065e010400e804f80ce00ac00cc00f00ba139c10e86b308e6013c00c8bec80cf1b3c04f405d89ce1acc16982f901150076014800d00ba007202fc6b30c6a18ec367810e80bb007c27186bf005200341978041001e087401581ad08e600440128bed0cf60cac147929902ee1d043f740258d6618d431d86cf021e2abc34286711422019c555401f8052003400e802b05a6003c35f8029001a0cbc02086b308e6004400f92df004a1d5c1959000803f003c35f8029001a0cbc02080a526c2007c028c06706561bf200fc00d0d7e00a41978041001e00ac008847305a6087405e8020801f00ac906801f00520034015800f01f601c403d8f8b08de01cc5448839155d003e02e8029001a11cc00e804f00561afc014800d065e010402f801f001e01445f6400fa4a6492c3b8824f0fde1b54007405d803e138c35993c700560b4c35f8029001a0cbc02e82f90a420ce413383f7052a026202ec00d0056017c16984730052004401286bf065e010492580518cf64a643a0874d0fdd0096127925317d9007e015920d00be007c014800d005612fc432805a803f1afc014800d065e010402e805f0056009400f86d5047a44540c2801c803f1afc014800d065e0104012806100ba492c3db93610c1611cc0d6806d003e317c61f882501e1009635f8029001a0cbc020805d2496017c015830b05a606b4239807502420be43078051184a317c62e8025187d01d6006805d08e606b402f86bf00520cbc020924b0022182c2d18c5f0cf23172036c1ad08e6303c609883b1815007e00f806c80bb017c01586b300ba130c74e405d80be00a4006807508e62fb402e40758d7e00a4006832f0612010202fc6bf00520034197804100561acc31a863b0d9e01d408780b500e2017c9258067035a11cc55784a70021017e35986bf0052003419780410d9e00ac31a863b00ea043c03880b500bd01d6015800d0d7e00a4197804100ea1b3c053809f8d66139c074819702f901d603a800d00ce1484042c02b241a005203ac00d0d7e00a419788810081005600680290029017e35f832f00821b441fc4041801a00ac01486b30082138c02f880302fa18bc042405f801a00ac01486b300be4f9c03a862f00b501d6015805f27ce010405080ba80bf00ac02f800d08ee027c3d8804109c600a405b8bed2229017e26180bf00ea02bc0158041001a017c3c784e3013e02dc23b87b10052031c1b980212229031e2718930817f02bc015800d0082138c04f80b70da60a02057c02b001a0104271809f016e1b4c2618477005202ec05780bd85e60cca050c00d005600a405040bb8056003402080290c6a18ec05a801c816f1acc00c82d306560a3c9b886d8816b1acc03784c3021d02be8fc80210021027e01586b3013e18bc0068029010b021436c40a9837e44ea050c183193a34040628d36813f027c359802b0c6a01c4020863b021e130c36980a1001a00a402d40a1801a14840338338813f00ac00680290d66027c050802b001a00a411f936f0986005204fc62f013e1b62053d20d00390286015800d005202849b784c307f102961bf83e107ba031a050c2d7013f0b4c00e4041808200a4006802b05ae0216169805a808301049b784c301910206068847a808301043598af7278e1b649b784c30102021419c8fad0b81021600680670a421702040c02b001a4dbc261802901ea005203dd1731dbe029c7bd4073826e112c8a6405f8d6612340be405da2e23b6405c8e1880b73ae497f88e6809f3b6405b8e18808300ac90680c900560b4c57b800d0d661b640be818110221d3c9f384bf005211cc0d6860b23f247fc2d18531189a318462f8c53105a14fc8bb401582fe0012008cfc51db1003601586bf001a10d400884f909be195447e87bb0d662b449e38639042a00541be880304ae1a845bf8771085619bc3ac401589be1acc32a8ad111fa4f1c31c92cd042a4d840ce85f71086156c027829904ae14b44934011801a00ac21a89bf04da0034359802b0c72137c32a88fd137e2b449e38435042a00441be8803100e095c3508b7f0856110c29587a505f635f2008c00d0d6600ac31c86d7092a4fe426f865511fa26fc56893c7086a085400888011afa195426f805905f6110c5ff80e10d421e9c3d183890a5a1d62008c4df0caa2b44408874f0e7e00440cc83850a661192008c4df0caa2b4402c82fb088637dc5ff837501c2232a006c00d002a03ec0089236806721d4209858b081d004626f800d002a03ec008805f097e00ac10a830b10ca4f9c29b863b0fc201ea00ac02b00660054906826c802b00cc00684bf0056085426f86b301520104015800d00660054359805b0c5e01d202dc02b0152) (ReplayFast.packedGroup 6 0x3f3c69482b922721c7446381490086407c02690928063030c012845f283e00c40199043007e41d483784c305aa48142ed855f010600f40b480391f6500fe22f80250066410c01784ad00c6349c10588ff084d00ce35882e3283e0094017845f095a1064821870b20de4a04265855f205a227404688ff125a05a421486c3006d00c606180250062507c679840525b606e427080591a2e453c23182d514fe02c2018d2db03720d2435882e309c2016468b914f283e030c012845f095a00c43858033007e0234168909d009100fe940803f215e3fd40b980c1025100ce6949281212d00c6a0f805a804b0094a0f8df10001009602b8001223e001c902846322920bd41a4803305c606fc272802f00b61c2c03d8065054e12446fd8fd5004a1014018901080cb117c01f901109d2055202dc70b2271015e02c92d925b646a40d1805700b6117c7f5889b00c601ac7d84063807a037202dc05700b246a496c806b20d1015e96c870b2095013e9068462807f4a047dd4033a23e001c8a482f5037e139490c8191092204fc6fd8024803b007c0108537007e0074015c00908c5007605680c31e42007402780ad0012117c019805700ea12b422f802f0012189421488ff0832349c265802a80af00bc22f84ad083234a43128d270852132c2af8f7c8067007402780ad001200cc02d813900ad016e004814b0c4a117c02b8dff1cb61fc423c8c68806702b422f8d290c4a052c019871d1f1900ce2f5847918ba1c7439086071f2d007600e804f015a12b469384cb1eba157c20c8032803b013c05680c308be00740318f0f0002143c32a85151e4e050c2f5812f162e1c84309805b10063c7496482a680c7019406180ad003a02b402bcf5d1e2213a478a401d9e42138c50a92191f9e34a40c88493003a018c0368f590992012c02b864925de243448084eb1e6d015e27193c700ae1bfa03ac08d1a4e05a42ed855f00723c4202dcf3300b64a02036c493091a4f1c32a92cf00af1bec1798329027a08242e18200807f007c010804f015a3d9c05680c308be015c03680751e1e00fc7954075815a015c036807508be1c2c7c98f13007f00fc0224057815a030c03680571e4201d626182d5010602b422f81891e2a1334357807480af030c056806d00ae1c2c797405788be1c2c02b407580223c4202bc4ad1e261c547cd81290816181c02b8f1a80db00f4902815280af062487e404f815a3d7a00fc0b900420214004802f08be12b429b801f05f2139c06188c7283e027400081a3037a06cc0df80bb0292013c6638edb1dfe39dc26485db0abe226c7348057085223fc48589171a222a9c2dd86a92569015e02a861f00ae188a027c71d0292139c17c809d037e06cc0d1941f00e9007e2e08085004202b400f806d009e394c0048e570abe12b420c889d11fe4d3c727406d801202b472b801f0dc601b40ad80091cae00bc22f85eb0a12023c2b28e3f0e4205c2042c021021a02e476380b901863afc04280991d16082c47f934f1d0d02660008059005e117c8d48e871fd617ac284856526361562042c0b9010a026405c845f00d2349c10588ff008a397a042d2d922920bd404280999cde133425684190aca1abc47288ff269e3af2044d3750131019e260806f01de1ae426f81951eca181495e8415020214ac044402191ce00846f6405f85861362010c05f016e019c0109101018602b400092d5000e231c7ab40bd8e3a45e2010c067283e0082033c0b700be440405e813300cd02f638591088177002477d81490e3a3be205bc0b91d6d02c623c80b0816b138402c807101f214ac9b193ea816333cc66993eb06ea0dcc38740af8c12102c02c92d919e647a43d3930e81531824075840b1ffd029e77880a7209239d2014c5670051029e77885e11df902960a88f088143028438886de81430054783409f9de6178477f405f80be239a034c1b312561f2c0344099a2920bd4042408b816236da042c1bf1186004c0e384e50aea07148c4847f0e9e02a2040c485005101fe38e91a080f740647ef84e922e901d676c8e751dfa15942ed82111de101ce00a806080db1f3c3e8811c80bf37b402f84d700ce0084385807308c61d5403640738692400a036cfc709d243fa035c2d509864814041803d0335019e061903a80bf017c6f640658312138c0db85750f0e4e64005847f00fe175424986fb0caa047a02fc53709ae00846f6805f00ca37c4884406586920194033806b221200249a2901722ca068c2b285db0422458a035d1550012454a033d10905f2051438e910480cb507c884405f81864154a0f800080bb256c17c93d680b70b8c8e74051807608ba027c4cf0996394a023cd27221244e488c8fd50083176c2af8447007100fe10588fe80673df49a7402b8abe2272014c4d11112115a012c0471e85008e0d18210802b001400a87150012412c38a80c31bf9005669380050e2a001400a8009018a37f200ac005002a239c00491e31d8e00248f040158012442447384cb0bca47840118d731c5e130c3aa92a505aa157c6d281690029008e8f085e508be3b1c3aa92a502d244e42af80391fa900860568f56803f4a1c6b5400d891a126a004c02b0012021400686bf00520cbc0358435019100763e480648037062409d40198ae2228200ac4b30b19004620c85b8801f102c46e40098056))) (q (q (ReplayFast.packedGroup 5 0x4c740484001804a007429b8013018602e401180290002003c015402f83264ebc99c91c88057002476387111d85003e004800d802a018425f87e70c12102c054800f17ba4c7442c81930f4e472424c800d0b421a6428c83370e9e0bd440a40298172008c0148009014212fc00487e70d620bc41ac8c2f0de21b5a014c023001201cc0578e7e8047030c2b484bf0012008c00085e3063218148a481c72542168417a88db245d008e96c82ea8027009400e80210a6e00ac0618033002600a405c8edb1cd23bfc017845f095a3bcc04f8022805300cc0008029006222cc01f8097268a068c020871d014d00c645980388053349c0a488b3095a10648b78028804714344ec4013806600042568419002602e44a28eff1db639dc0188ef3013e159c01193448063251477f8edb1cee3c242b380811de5004e0198001032622cc01b8031007e0be4463809b1c8a004c02a80ab267500fe385871d1e0900c6459802f08be12b4311842911fe242c01c870b007e231c02180310212010638e8ed8807f3b7422b807e80731c7477e40379166251425684190292349c014c70b1dba1ab473c80291de900ce01c8033006e02e47474039806602e4747941f015e0292019c8b3006600dc38e8e8c806f507c0584033a83e22cc3858e91015e1c840a6402b818600aa018c71d1de100ae012801d0a6e02e473f81c709ca15a46f885e3037e4b6418c86051bf6452401585351fda056417a874f1e86203c20293fd223618442cf800e805715a42f181bf25b218146fd81932292071c88f811f040a4a840038087020d009605680250282007401080c300560b447908d2709b2106426092190036117c09984cb095a47bc38588ff1ece04d42b3889c8057083c79040258a6e00740a080ad0dca478c056801f1ece1c2c099401f8982065495e8f650c0a15a403784e325a60404033821e803b008429b801f003a030c012803100020d240198037007e4074693802b0bb60104811901900723e82020c45f1fa63f5201fcd27041623fc9a7815480734a940b48040806f030c000802f08be12b420c870b0072349c265855f0e3a227447f892d085201148f786c3006e05a4046909302923eea01cc45f095a10646948d270996157c44e88ff23de1362019c0c3006200040128033007200ac89c403981860094018800100660d2401784ad0832013c80e90090d5e349c2668567123a44447e69091009601da019c70b1a4e132c0198039054e0234168848d092605a402e804680731ab42658349005e117c2568039029202f4852842911fe1c74688901e807300bc20c917b204242b4025809280670d24017845f0832) (ReplayFast.packedGroup 4 0x118c4738015004200446d58139031228540db8dc90482365c3c3862b076e002c27f807d120e0ae443488c48023239c00080150262133c6fa801308c60084356801d1b2e005c008401d91ce000400a8131099e37d42b28021095a10640098463113a23fc6948dc9002e47ba00cc8ab1ac1004e4738015240a009c01092a5031205a400080131be90056000802111ce15f400c80151ac237d403493751a4e365c4908dee80330054044810c802b35840bd8df5006a004e3518dab0aca014a007c0151ae9001e0d585a68003239c0108537003a0094000800f005a008c29b8021003a0094000800f037614dc010801d004a0004009920725aa0654304840b000e418c7d58205118e006404a8147075e0cda00cd1e908163ffc98783b32391004e00792e50375003e2608071283e016427086b125b6345c43082f1001e0b548f180830026073c09191ad27d60ff492493ed00321bc42ca80e280331a5419c4013a40a002c26082d501061ac40898013229e02d428386d90b3a0062007c0c3001e008e030872108c5003e270886100b2345c96d941f09820a9c0078023016211e40e7812327d5008e35882e308be02bc231870b1925003e35882f109c2016468b914f240e130415392e50226071c2fc86032422050c00780138de20d62007d1af0f4e)) (q (ReplayFast.packedGroup 3 0x4340048013001a119a009c0091bfa349c6d58419095a1abc75d88ff10f600d464d9407073e141430f801300f243bc017860900e5004e00482b91f3a492466e88f08023002c47380010a6e00448f18133003e1c2c6fe40118016239c00080210032002408684bf00e24b642f18319229213940e383eb024a4a846e8400b91ce000401084ad0832004c00a813108c637d4267800b08fa349c2ed80111b5604e46e4803b0c561ab444e805f041a22c49bc822b05c609d49b48c1e802304c420c81ab0146365c01e8fcf1a52064415c8dc90c561ab444e891d12a622c447f88a30d9610b4028858910cd002e0008df50026) (q (ReplayFast.packedGroup 2 0xa000c0c50001000e0058001000e239c001808b1afd002e0008007031e36da003c8e7000200840058011000e0034903801a801b006425f82b30ade062c2348fc5001d001e008800b11ce0004010800d032a02349038dab1a4e04cc0988dc91b2e159c2658006801b004400588e70002008429b80191ac2) (ReplayFast.packedGroup 1 0x5000237b400180b3000e000c185814f000235fa003c007000200246fe40078e32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32056 : (runProg 6 (evenMask 217) (s32056,get4 s32056 0) p32056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h30 h56 h68 h85 h94 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s32056 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3239,Z7342,(R u1 Z9 1)⟩,⟨(R Z824 u72 72),Z4248,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1641,Z5400,Z1641,Z1641⟩,⟨Z2461,(R (R Z6839 u68 68) u98 98),Z2461,Z2461⟩⟩,⟨⟨(R Z296 u72 72),Z3380,(R Z7505 u108 108),(R Z296 u72 72)⟩,⟨Z1008,Z4492,Z1008,Z1008⟩,⟨(R u37 Z1878 37),Z5845,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2663,(R Z6936 u98 98),Z2663,Z2663⟩⟩,⟨⟨Z507,Z3633,(R (R (R Z7691 u30 30) u94 94) u98 98),Z507⟩,⟨(R Z1196 u85 85),Z4700,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2109 121),Z6460,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2856 u120 120),Z7030,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z694 u30 30),Z3879,(R (R Z7799 u104 104) u108 108),(R Z694 u30 30)⟩,⟨(R u91 Z1388 91),Z5152,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2340,(R (R Z6738 u68 68) u98 98),Z2340,Z2340⟩,⟨(R u121 Z2981 121),(R Z7147 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u56 Z3269 56),Z7386,(R u65 Z32 65)⟩,⟨Z894,Z4292,Z894,Z894⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5496,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2551,(R (R Z6860 u68 68) u104 104),Z2551,Z2551⟩⟩,⟨⟨(R u8 Z354 8),Z3447,(R Z7540 u104 104),(R u8 Z354 8)⟩,⟨(R Z1038 u68 68),Z4560,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u101 Z1899 101),(R Z6006 u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2695 u120 120),(R (R Z6971 u30 30) u94 94),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u91 Z555 91),Z3708,(R (R (R Z7708 u30 30) u94 94) u104 104),(R u91 Z555 91)⟩,⟨(R u56 Z1219 56),Z5064,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2171,(R (R (R Z6508 u30 30) u94 94) u108 108),Z2171,Z2171⟩,⟨(R u56 Z2873 56),(R (R Z7071 u30 30) u94 94),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R Z723 u94 94),Z4084,(R Z7828 u108 108),(R Z723 u94 94)⟩,⟨(R u91 Z1421 91),Z5177,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2376,(R Z6760 u68 68),Z2376,Z2376⟩,⟨Z3077,Z7186,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3293,(R (R (R Z7437 u30 30) u94 94) u108 108),(R u65 Z69 65)⟩,⟨Z923,Z4360,Z923,Z923⟩,⟨Z1815,Z5716,Z1815,Z1815⟩,⟨(R Z2590 u98 98),Z6886,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u8 Z370 8),Z3515,(R (R Z7641 u30 30) u94 94),(R u8 Z370 8)⟩,⟨(R u21 Z1101 21),Z4600,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1940 101),Z6078,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2755 56),(R (R Z6987 u30 30) u94 94),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R Z612 u68 68),Z3763,(R (R Z7725 u30 30) u94 94),(R Z612 u68 68)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5085,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2227,(R Z6624 u104 104),Z2227,Z2227⟩,⟨(R u121 Z2932 121),Z7091,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z760,Z4136,Z760,Z760⟩,⟨(R (R Z1494 u85 85) u94 94),Z5214,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2415,(R Z6789 u68 68),Z2415,Z2415⟩,⟨(R u121 Z3138 121),(R Z7231 u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3319,(R Z7467 u104 104),(R u8 Z147 8)⟩,⟨(R u91 Z964 91),Z4428,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1832,Z5772,Z1832,Z1832⟩,⟨Z2642,(R Z6909 u104 104),Z2642,Z2642⟩⟩,⟨⟨Z475,Z3574,(R Z7662 u104 104),Z475⟩,⟨(R Z1147 u94 94),Z4656,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u101 Z1997 101),(R (R Z6252 u30 30) u94 94),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2805 u120 120),(R (R Z7009 u104 104) u108 108),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z666,Z3830,(R (R Z7750 u98 98) u108 108),Z666⟩,⟨(R u27 Z1363 27),Z5114,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2281 37),(R (R (R Z6720 u30 30) u68 68) u94 94),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2949 57),(R (R Z7123 u30 30) u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u8 Z788 8),Z4182,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u91 Z1586 91),Z5354,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2440,(R (R Z6821 u68 68) u104 104),Z2440,Z2440⟩,⟨Z3192,(R (R Z7265 u104 104) u108 108),Z3192,Z3192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3252,(R (R Z7347 u30 30) u94 94),(R u65 Z20 65)⟩,⟨(R Z829 u72 72),Z4260,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1651,Z5409,Z1651,Z1651⟩,⟨Z2477,(R (R Z6843 u68 68) u98 98),Z2477,Z2477⟩⟩,⟨⟨(R u8 Z308 8),Z3415,Z7510,(R u8 Z308 8)⟩,⟨Z1013,Z4514,Z1013,Z1013⟩,⟨(R u37 Z1885 37),Z5872,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2667,Z6940,Z2667,Z2667⟩⟩,⟨⟨Z511,Z3641,(R (R (R Z7695 u30 30) u94 94) u98 98),Z511⟩,⟨(R Z1200 u85 85),Z4726,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2128,(R Z6468 u108 108),Z2128,Z2128⟩,⟨(R u56 Z2861 56),Z7034,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z699,Z3883,(R Z7803 u104 104),Z699⟩,⟨(R u91 Z1393 91),Z5158,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2348,(R Z6742 u68 68),Z2348,Z2348⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7152 u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u56 Z3273 56),(R Z7401 u98 98),(R u1 Z36 1)⟩,⟨Z904,Z4304,Z904,Z904⟩,⟨Z1735,Z5574,Z1735,Z1735⟩,⟨Z2558,(R (R Z6866 u68 68) u108 108),Z2558,Z2558⟩⟩,⟨⟨(R u8 Z358 8),Z3458,(R Z7545 u104 104),(R u8 Z358 8)⟩,⟨(R u21 Z1044 21),Z4568,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1904 101),(R Z6022 u68 68),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2700,(R Z6975 u108 108),Z2700,Z2700⟩⟩,⟨⟨Z565,Z3726,(R (R (R Z7712 u30 30) u94 94) u108 108),Z565⟩,⟨Z1229,Z5070,Z1229,Z1229⟩,⟨Z2194,(R (R Z6516 u30 30) u94 94),Z2194,Z2194⟩,⟨(R u56 Z2877 56),Z7076,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z733,Z4098,Z733,Z733⟩,⟨(R u91 Z1425 91),Z5182,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2380,(R Z6767 u68 68),Z2380,Z2380⟩,⟨(R Z3099 u108 108),(R Z7194 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3300,(R (R Z7441 u30 30) u94 94),(R u1 Z91 1)⟩,⟨Z927,Z4380,Z927,Z927⟩,⟨Z1820,Z5751,Z1820,Z1820⟩,⟨Z2594,(R Z6891 u98 98),Z2594,Z2594⟩⟩,⟨⟨Z406,Z3524,(R (R Z7645 u98 98) u108 108),Z406⟩,⟨Z1108,Z4614,Z1108,Z1108⟩,⟨(R u37 Z1959 37),Z6094,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2771,(R (R Z6991 u30 30) u94 94),Z2771,Z2771⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3783,(R (R Z7731 u30 30) u94 94),(R (R Z616 u68 68) u108 108)⟩,⟨Z1307,Z5093,Z1307,Z1307⟩,⟨Z2233,(R Z6640 u108 108),Z2233,Z2233⟩,⟨(R u121 Z2936 121),Z7109,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z770,Z4150,Z770,Z770⟩,⟨Z1553,Z5276,Z1553,Z1553⟩,⟨Z2427,(R (R (R Z6795 u30 30) u68 68) u94 94),Z2427,Z2427⟩,⟨(R u121 Z3149 121),(R (R (R Z7240 u30 30) u94 94) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3326,Z7476,(R u8 Z160 8)⟩,⟨(R u91 Z973 91),Z4444,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1836,Z5777,Z1836,Z1836⟩,⟨Z2647,Z6914,Z2647,Z2647⟩⟩,⟨⟨Z483,Z3579,(R Z7667 u108 108),Z483⟩,⟨(R u21 Z1161 21),Z4668,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u8 Z2020 8),(R (R Z6306 u30 30) u94 94),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R u56 Z2811 56),(R Z7013 u104 104),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z671,Z3859,(R Z7763 u98 98),Z671⟩,⟨(R u27 Z1372 27),Z5128,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2304 101),(R (R Z6724 u68 68) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2953 57),(R (R Z7127 u30 30) u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u8 Z795 8),Z4200,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1596 91),Z5373,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2445,(R Z6826 u68 68),Z2445,Z2445⟩,⟨Z3201,Z7286,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3260,(R (R Z7351 u30 30) u94 94),(R u65 Z24 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4274,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1655 u94 94),Z5467,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6848 u68 68) u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R Z326 u5 5),Z3432,(R (R Z7516 u30 30) u94 94),(R Z326 u5 5)⟩,⟨Z1019,Z4528,Z1019,Z1019⟩,⟨(R u101 Z1891 101),(R Z5972 u68 68),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2681,Z6944,Z2681,Z2681⟩⟩,⟨⟨(R u27 Z522 27),Z3647,(R (R Z7699 u30 30) u94 94),(R u27 Z522 27)⟩,⟨(R u56 Z1208 56),Z5012,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2140,Z6486,Z2140,Z2140⟩,⟨(R u56 Z2865 56),(R (R Z7042 u30 30) u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z708,Z4052,(R Z7811 u104 104),Z708⟩,⟨(R u27 Z1397 27),Z5164,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2354,(R Z6747 u68 68),Z2354,Z2354⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7162,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3277,(R Z7424 u98 98),(R u1 Z40 1)⟩,⟨Z910,Z4320,Z910,Z910⟩,⟨Z1773,Z5671,Z1773,Z1773⟩,⟨Z2568,(R Z6874 u68 68),Z2568,Z2568⟩⟩,⟨⟨(R u8 Z362 8),Z3488,(R (R (R Z7633 u30 30) u94 94) u98 98),(R u8 Z362 8)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4580,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1909 37),Z6044,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6979,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z586,Z3746,(R (R (R Z7717 u30 30) u94 94) u108 108),Z586⟩,⟨(R Z1249 u120 120),Z5074,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2217 u108 108),(R Z6560 u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u56 Z2882 56),Z7080,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z751,Z4120,Z751,Z751⟩,⟨(R u91 Z1429 91),Z5190,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2389,(R Z6774 u68 68),Z2389,Z2389⟩,⟨(R Z3103 u108 108),Z7199,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3309,(R Z7449 u98 98),(R u1 Z101 1)⟩,⟨Z932,Z4396,Z932,Z932⟩,⟨Z1824,Z5760,Z1824,Z1824⟩,⟨Z2621,Z6895,Z2621,Z2621⟩⟩,⟨⟨(R u65 Z441 65),Z3539,(R Z7652 u104 104),(R u65 Z441 65)⟩,⟨Z1133,Z4626,Z1133,Z1133⟩,⟨(R u37 Z1969 37),Z6124,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2797,(R Z6995 u98 98),Z2797,Z2797⟩⟩,⟨⟨Z637,Z3792,(R Z7737 u98 98),Z637⟩,⟨Z1331,Z5100,Z1331,Z1331⟩,⟨Z2239,Z6676,Z2239,Z2239⟩,⟨(R u121 Z2941 121),Z7114,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z774,Z4156,Z774,Z774⟩,⟨(R u27 Z1560 27),Z5292,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2432,(R Z6800 u68 68),Z2432,Z2432⟩,⟨Z3172,(R (R Z7244 u30 30) u94 94),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3341,Z7482,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z982 91),Z4460,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z5787,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨(R u56 Z2652 56),(R Z6924 u104 104),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z495,Z3613,Z7680,Z495⟩,⟨Z1180,Z4676,Z1180,Z1180⟩,⟨(R u56 (R u8 Z2031 8) 56),(R Z6320 u104 104),(R u56 (R u8 Z2031 8) 56),(R u56 (R u8 Z2031 8) 56)⟩,⟨Z2845,(R Z7018 u108 108),Z2845,Z2845⟩⟩,⟨⟨Z676,Z3863,(R Z7772 u104 104),Z676⟩,⟨(R u91 Z1379 91),Z5133,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2313 101),(R Z6728 u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2973 121),(R Z7134 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z807,Z4216,Z807,Z807⟩,⟨Z1606,Z5379,Z1606,Z1606⟩,⟨Z2449,(R (R (R (R Z6831 u30 30) u68 68) u94 94) u104 104),Z2449,Z2449⟩,⟨(R Z3208 u94 94),(R (R Z7309 u30 30) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3265,Z7368,(R u65 Z28 65)⟩,⟨(R Z878 u85 85),Z4284,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5481,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2525 121),(R Z6852 u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z348 u72 72),Z3439,(R (R Z7521 u30 30) u94 94),(R Z348 u72 72)⟩,⟨Z1030,Z4544,Z1030,Z1030⟩,⟨(R u101 Z1895 101),(R (R (R Z5986 u30 30) u68 68) u94 94),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2688,Z6950,Z2688,Z2688⟩⟩,⟨⟨(R u91 Z544 91),Z3666,(R (R Z7703 u30 30) u94 94),(R u91 Z544 91)⟩,⟨(R u8 Z1213 8),Z5057,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R (R Z6501 u30 30) u94 94) u104 104),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u56 Z2869 56),(R Z7061 u108 108),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R Z718 u94 94),Z4068,(R Z7815 u104 104),(R Z718 u94 94)⟩,⟨(R u27 Z1401 27),Z5172,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2368,(R Z6755 u68 68),Z2368,Z2368⟩,⟨Z3073,Z7170,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 Z3282 56),Z7432,(R u1 Z44 1)⟩,⟨Z918,Z4344,Z918,Z918⟩,⟨Z1799,Z5695,Z1799,Z1799⟩,⟨Z2580,(R Z6880 u68 68),Z2580,Z2580⟩⟩,⟨⟨(R u8 Z366 8),Z3508,(R (R Z7637 u30 30) u94 94),(R u8 Z366 8)⟩,⟨Z1095,Z4592,Z1095,Z1095⟩,⟨(R u37 Z1913 37),(R (R Z6060 u30 30) u94 94),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u101 Z2738 101),(R (R Z6983 u30 30) u94 94),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z590,Z3754,(R (R Z7721 u30 30) u94 94),Z590⟩,⟨(R (R Z1253 u72 72) u120 120),Z5079,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2222,(R (R Z6602 u104 104) u108 108),Z2222,Z2222⟩,⟨(R u57 Z2916 57),(R Z7085 u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z755,Z4127,Z755,Z755⟩,⟨(R u21 Z1461 21),Z5199,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2404,(R (R Z6783 u68 68) u98 98),Z2404,Z2404⟩,⟨(R u57 Z3118 57),(R Z7207 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3314 u120 120),(R Z7462 u104 104),(R u65 Z127 65)⟩,⟨Z936,Z4412,Z936,Z936⟩,⟨Z1828,Z5765,Z1828,Z1828⟩,⟨Z2630,Z6900,Z2630,Z2630⟩⟩,⟨⟨Z459,Z3568,Z7658,Z459⟩,⟨(R (R Z1142 u85 85) u94 94),Z4644,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u37 Z1973 37),(R (R Z6190 u30 30) u94 94),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2801 u120 120),Z7005,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z645,Z3817,(R (R Z7742 u98 98) u104 104),Z645⟩,⟨(R Z1355 u94 94),Z5108,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2243,(R Z6714 u68 68),Z2243,Z2243⟩,⟨(R u121 Z2945 121),(R (R Z7119 u30 30) u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4166,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u27 Z1571 27),Z5318,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2436,(R Z6805 u68 68),Z2436,Z2436⟩,⟨(R Z3182 u30 30),(R (R Z7249 u98 98) u104 104),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3359,(R (R Z7501 u30 30) u94 94),(R Z272 u5 5)⟩,⟨Z1001,Z4476,Z1001,Z1001⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z5805,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨(R u56 Z2658 56),Z6930,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z501,Z3617,Z7687,Z501⟩,⟨Z1184,Z4688,Z1184,Z1184⟩,⟨(R u121 Z2096 121),(R Z6370 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2852,Z7023,Z2852,Z2852⟩⟩,⟨⟨Z684,Z3873,Z7783,Z684⟩,⟨(R u91 Z1383 91),Z5138,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2322 101),(R Z6733 u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2977 121),Z7140,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z815,Z4230,Z815,Z815⟩,⟨(R Z1630 u30 30),Z5387,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2453,(R (R (R Z6835 u30 30) u68 68) u94 94),Z2453,Z2453⟩,⟨Z3219,(R Z7335 u104 104),Z3219,Z3219⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3245,(R (R (R Z7343 u30 30) u94 94) u98 98),(R u1 Z15 1)⟩,⟨(R Z825 u72 72),Z4250,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1642,Z5401,Z1642,Z1642⟩,⟨Z2464,(R (R (R Z6840 u68 68) u98 98) u104 104),Z2464,Z2464⟩⟩,⟨⟨(R Z297 u72 72),Z3384,Z7506,(R Z297 u72 72)⟩,⟨Z1010,Z4504,Z1010,Z1010⟩,⟨(R u37 Z1879 37),Z5850,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2664 56),Z6937,(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨Z508,Z3635,(R (R (R Z7692 u30 30) u94 94) u98 98),Z508⟩,⟨(R Z1197 u85 85),Z4704,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2112,(R Z6462 u104 104),Z2112,Z2112⟩,⟨(R Z2857 u120 120),Z7031,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z695 u30 30),Z3880,(R (R Z7800 u104 104) u108 108),(R Z695 u30 30)⟩,⟨(R u91 Z1389 91),Z5154,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2341,(R Z6739 u68 68),Z2341,Z2341⟩,⟨(R u121 Z2982 121),(R Z7148 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3270,Z7395,(R u65 Z33 65)⟩,⟨Z896,Z4294,Z896,Z896⟩,⟨Z1726,Z5500,Z1726,Z1726⟩,⟨Z2553,(R (R Z6862 u68 68) u104 104),Z2553,Z2553⟩⟩,⟨⟨(R u8 Z355 8),Z3449,(R Z7541 u104 104),(R u8 Z355 8)⟩,⟨(R Z1039 u68 68),Z4562,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u101 Z1901 101),(R Z6014 u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2696 u120 120),(R Z6972 u98 98),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u91 Z557 91),Z3716,(R (R (R Z7709 u30 30) u94 94) u104 104),(R u91 Z557 91)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5065,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2175,(R (R Z6510 u30 30) u94 94),Z2175,Z2175⟩,⟨(R u56 Z2874 56),(R Z7072 u98 98),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z724,Z4088,(R Z7829 u108 108),Z724⟩,⟨(R u91 Z1422 91),Z5178,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2377,(R Z6761 u68 68),Z2377,Z2377⟩,⟨Z3089,Z7188,Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z88,Z3294,(R (R Z7438 u30 30) u94 94),Z88⟩,⟨Z924,Z4364,Z924,Z924⟩,⟨Z1817,Z5735,Z1817,Z1817⟩,⟨(R Z2591 u98 98),Z6887,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u8 Z371 8),Z3517,(R (R Z7642 u30 30) u94 94),(R u8 Z371 8)⟩,⟨(R u21 Z1102 21),Z4604,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1941 101),Z6086,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2764 56),(R (R Z6988 u30 30) u94 94),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3775,(R (R Z7726 u30 30) u94 94),(R (R Z613 u68 68) u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5086,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2228,(R Z6626 u104 104),Z2228,Z2228⟩,⟨(R u121 Z2933 121),Z7092,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z764,Z4140,Z764,Z764⟩,⟨(R (R Z1495 u85 85) u94 94),Z5215,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2418,(R Z6790 u68 68),Z2418,Z2418⟩,⟨(R u121 Z3142 121),Z7232,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3321,(R Z7468 u108 108),(R u8 Z148 8)⟩,⟨(R u91 Z967 91),Z4432,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1833,Z5773,Z1833,Z1833⟩,⟨Z2644,(R Z6910 u108 108),Z2644,Z2644⟩⟩,⟨⟨Z478,Z3575,(R Z7663 u104 104),Z478⟩,⟨Z1148,Z4662,Z1148,Z1148⟩,⟨(R u101 Z1998 101),Z6280,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2806,(R Z7010 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z668,Z3835,(R (R Z7751 u98 98) u108 108),Z668⟩,⟨(R u27 Z1364 27),Z5117,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2284 37),(R (R Z6721 u68 68) u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2950 57),(R (R Z7124 u30 30) u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u8 Z791 8),Z4184,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1590 91),Z5356,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2441,(R (R Z6822 u68 68) u108 108),Z2441,Z2441⟩,⟨Z3195,(R Z7266 u104 104),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3257,(R (R Z7348 u30 30) u94 94),(R u65 Z21 65)⟩,⟨Z830,Z4264,Z830,Z830⟩,⟨Z1652,Z5454,Z1652,Z1652⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6844 u68 68) u98 98),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨(R u8 Z309 8),Z3417,(R (R (R Z7512 u30 30) u94 94) u98 98),(R u8 Z309 8)⟩,⟨Z1014,Z4516,Z1014,Z1014⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z5954 u68 68),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2675,Z6941,Z2675,Z2675⟩⟩,⟨⟨Z512,Z3642,(R (R (R Z7696 u30 30) u94 94) u98 98),Z512⟩,⟨Z1201,Z4728,Z1201,Z1201⟩,⟨Z2130,Z6470,Z2130,Z2130⟩,⟨(R u56 Z2862 56),Z7035,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z701,Z3884,(R Z7804 u104 104),Z701⟩,⟨Z1394,Z5159,Z1394,Z1394⟩,⟨Z2350,(R Z6744 u68 68),Z2350,Z2350⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7153 u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3274,Z7408,(R u1 Z37 1)⟩,⟨Z906,Z4308,Z906,Z906⟩,⟨Z1736,Z5608,Z1736,Z1736⟩,⟨Z2560,(R Z6870 u68 68),Z2560,Z2560⟩⟩,⟨⟨(R u8 Z359 8),Z3460,(R Z7550 u108 108),(R u8 Z359 8)⟩,⟨(R u21 Z1047 21),Z4570,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1905,(R Z6026 u68 68),Z1905,Z1905⟩,⟨(R u37 Z2703 37),Z6976,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z576,Z3727,(R (R (R Z7714 u30 30) u94 94) u108 108),Z576⟩,⟨Z1232,Z5071,Z1232,Z1232⟩,⟨Z2207,(R (R Z6520 u30 30) u94 94),Z2207,Z2207⟩,⟨(R u56 Z2878 56),Z7077,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z739,Z4104,Z739,Z739⟩,⟨(R u91 Z1426 91),Z5184,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2381,(R (R (R Z6768 u30 30) u68 68) u94 94),Z2381,Z2381⟩,⟨Z3100,(R Z7195 u108 108),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3302,(R (R Z7442 u30 30) u94 94),(R u1 Z92 1)⟩,⟨Z929,Z4384,Z929,Z929⟩,⟨Z1821,Z5752,Z1821,Z1821⟩,⟨Z2600,Z6892,Z2600,Z2600⟩⟩,⟨⟨(R u1 Z411 1),Z3525,(R Z7648 u98 98),(R u1 Z411 1)⟩,⟨Z1111,Z4616,Z1111,Z1111⟩,⟨(R u37 Z1960 37),Z6098,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2778,(R Z6992 u98 98),Z2778,Z2778⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3784,(R (R Z7732 u30 30) u94 94),(R (R Z617 u68 68) u108 108)⟩,⟨Z1321,Z5096,Z1321,Z1321⟩,⟨Z2235,(R Z6648 u108 108),Z2235,Z2235⟩,⟨(R u121 Z2938 121),(R Z7110 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z771,Z4151,Z771,Z771⟩,⟨(R u27 Z1554 27),Z5278,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2429,(R (R Z6796 u68 68) u98 98),Z2429,Z2429⟩,⟨(R u121 Z3150 121),(R (R (R Z7241 u30 30) u94 94) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨Z161,Z3327,Z7478,Z161⟩,⟨(R u91 Z977 91),Z4446,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1837,Z5778,Z1837,Z1837⟩,⟨(R u56 Z2648 56),Z6918,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨Z484,Z3589,(R Z7671 u108 108),Z484⟩,⟨(R u21 Z1163 21),Z4670,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u56 (R u8 Z2021 8) 56),(R (R Z6307 u30 30) u94 94),(R u56 (R u8 Z2021 8) 56),(R u56 (R u8 Z2021 8) 56)⟩,⟨(R u56 Z2813 56),(R Z7014 u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z672,Z3860,(R Z7764 u98 98),Z672⟩,⟨(R u27 Z1374 27),Z5129,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2307 101),(R Z6725 u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2954 57),(R Z7128 u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z796,Z4204,Z796,Z796⟩,⟨(R u91 Z1597 91),Z5375,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2446,(R Z6827 u68 68),Z2446,Z2446⟩,⟨Z3205,(R (R Z7296 u30 30) u94 94),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3262,(R (R Z7352 u30 30) u94 94),(R u65 Z25 65)⟩,⟨(R u65 Z859 65),Z4276,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1656 u94 94),Z5470,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6849 u68 68) u108 108),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨Z345,Z3433,(R (R Z7518 u30 30) u94 94),Z345⟩,⟨Z1022,Z4530,Z1022,Z1022⟩,⟨(R u101 Z1892 101),(R Z5974 u68 68),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2682,Z6945,Z2682,Z2682⟩⟩,⟨⟨(R u27 Z528 27),Z3661,(R (R Z7700 u30 30) u94 94),(R u27 Z528 27)⟩,⟨(R u8 Z1209 8),Z5014,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R (R Z6494 u30 30) u94 94) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u56 Z2866 56),Z7050,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z710,Z4056,(R Z7812 u104 104),Z710⟩,⟨(R u27 Z1398 27),Z5165,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2355,(R Z6749 u68 68),Z2355,Z2355⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7164,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u56 Z3278 56),(R Z7426 u104 104),(R u1 Z41 1)⟩,⟨Z911,Z4328,Z911,Z911⟩,⟨Z1786,Z5673,Z1786,Z1786⟩,⟨Z2571,(R Z6875 u68 68),Z2571,Z2571⟩⟩,⟨⟨(R u8 Z363 8),Z3491,(R (R Z7634 u30 30) u94 94),(R u8 Z363 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4584,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1910 37),Z6054,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u101 Z2729 101),Z6980,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z587,Z3749,(R (R Z7718 u30 30) u94 94),Z587⟩,⟨(R (R Z1250 u72 72) u120 120),Z5076,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2219 u108 108),(R Z6564 u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u56 Z2884 56),Z7081,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z752,Z4122,Z752,Z752⟩,⟨(R u91 Z1430 91),Z5191,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2392,(R Z6779 u68 68),Z2392,Z2392⟩,⟨Z3105,Z7200,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3311 u120 120),(R Z7450 u98 98),(R u1 Z103 1)⟩,⟨Z933,Z4398,Z933,Z933⟩,⟨Z1825,Z5761,Z1825,Z1825⟩,⟨Z2623,Z6896,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z443 65),Z3543,(R Z7653 u108 108),(R u65 Z443 65)⟩,⟨Z1134,Z4628,Z1134,Z1134⟩,⟨(R u37 Z1970 37),(R (R Z6126 u30 30) u94 94),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2798,(R Z6997 u98 98),Z2798,Z2798⟩⟩,⟨⟨(R Z640 u5 5),Z3810,(R Z7738 u98 98),(R Z640 u5 5)⟩,⟨Z1347,Z5101,Z1347,Z1347⟩,⟨Z2240,Z6696,Z2240,Z2240⟩,⟨(R u121 Z2942 121),Z7115,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z775,Z4160,Z775,Z775⟩,⟨(R u27 Z1564 27),Z5296,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2433,(R Z6801 u68 68),Z2433,Z2433⟩,⟨Z3179,(R (R Z7245 u30 30) u94 94),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3351,Z7483,(R u101 (R u65 Z238 65) 101)⟩,⟨Z985,Z4464,Z985,Z985⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z5788,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨(R u56 Z2653 56),(R Z6925 u108 108),(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨Z497,Z3614,Z7682,Z497⟩,⟨Z1181,Z4682,Z1181,Z1181⟩,⟨(R u57 Z2067 57),Z6340,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2847,(R Z7019 u108 108),Z2847,Z2847⟩⟩,⟨⟨Z678,Z3864,(R Z7775 u104 104),Z678⟩,⟨(R u91 Z1380 91),Z5135,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2316 101),(R Z6729 u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2974 121),(R Z7135 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z809,Z4220,Z809,Z809⟩,⟨(R Z1627 u30 30),Z5381,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2450,(R (R (R (R Z6832 u30 30) u68 68) u94 94) u108 108),Z2450,Z2450⟩,⟨(R Z3209 u94 94),(R Z7312 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u56 Z3266 56),(R Z7371 u104 104),(R u65 Z29 65)⟩,⟨Z883,Z4286,Z883,Z883⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5487,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2529 121),(R (R (R Z6856 u68 68) u104 104) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z349 u72 72),Z3441,(R (R Z7523 u98 98) u104 104),(R Z349 u72 72)⟩,⟨Z1033,Z4548,Z1033,Z1033⟩,⟨(R u101 Z1896 101),(R (R (R Z5988 u30 30) u68 68) u94 94),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2689,(R Z6951 u104 104),Z2689,Z2689⟩⟩,⟨⟨(R u91 Z546 91),Z3668,(R (R (R (R Z7705 u30 30) u94 94) u104 104) u108 108),(R u91 Z546 91)⟩,⟨(R u8 Z1215 8),Z5058,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2168 u98 98),(R (R (R Z6502 u30 30) u94 94) u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u56 Z2870 56),Z7065,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R Z720 u94 94),Z4072,(R Z7818 u108 108),(R Z720 u94 94)⟩,⟨(R u27 Z1402 27),Z5173,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2371,(R (R Z6756 u68 68) u104 104),Z2371,Z2371⟩,⟨Z3074,Z7171,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3283,(R (R (R Z7434 u30 30) u94 94) u98 98),(R u1 Z45 1)⟩,⟨Z920,Z4346,Z920,Z920⟩,⟨Z1801,Z5705,Z1801,Z1801⟩,⟨Z2585,(R Z6881 u68 68),Z2585,Z2585⟩⟩,⟨⟨(R u8 Z367 8),Z3509,(R (R Z7638 u30 30) u94 94),(R u8 Z367 8)⟩,⟨(R u21 Z1096 21),Z4594,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1914 37),(R Z6062 u98 98),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u101 Z2740 101),(R (R (R Z6984 u30 30) u94 94) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z591,Z3756,(R (R Z7722 u30 30) u94 94),Z591⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5081,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2224,(R Z6614 u104 104),Z2224,Z2224⟩,⟨(R u57 Z2929 57),Z7086,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z757,Z4128,Z757,Z757⟩,⟨(R u21 Z1467 21),Z5201,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2406,(R (R Z6785 u68 68) u104 104),Z2406,Z2406⟩,⟨(R u121 Z3132 121),Z7213,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3315 u120 120),(R Z7463 u104 104),(R u65 Z129 65)⟩,⟨(R u27 Z941 27),Z4416,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1829,Z5767,Z1829,Z1829⟩,⟨Z2632,Z6902,Z2632,Z2632⟩⟩,⟨⟨Z462,Z3569,Z7659,Z462⟩,⟨(R (R Z1143 u85 85) u94 94),Z4648,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u37 Z1974 37),(R Z6206 u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2802 u120 120),Z7006,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z647,Z3823,(R (R Z7744 u98 98) u104 104),Z647⟩,⟨(R Z1356 u94 94),Z5109,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2245,(R Z6716 u68 68),Z2245,Z2245⟩,⟨Z2946,(R (R (R Z7120 u30 30) u94 94) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z782 8),Z4172,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u91 Z1580 91),Z5322,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2437,(R (R (R Z6818 u30 30) u68 68) u94 94),Z2437,Z2437⟩,⟨(R Z3184 u30 30),(R (R Z7250 u98 98) u108 108),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩,⟨⟨⟨Z292,Z3372,(R Z7502 u98 98),Z292⟩,⟨Z1002,Z4480,Z1002,Z1002⟩,⟨(R u37 Z1873 37),Z5821,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u56 Z2659 56),Z6932,(R u56 Z2659 56),(R u56 Z2659 56)⟩⟩,⟨⟨Z504,Z3619,(R (R (R Z7688 u30 30) u94 94) u98 98),Z504⟩,⟨Z1193,Z4690,Z1193,Z1193⟩,⟨(R u121 Z2100 121),(R Z6372 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2853 u120 120),Z7024,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z686,Z3874,Z7785,Z686⟩,⟨(R u91 Z1384 91),Z5149,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2325,(R Z6734 u68 68),Z2325,Z2325⟩,⟨(R u121 Z2978 121),Z7144,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z816,Z4232,Z816,Z816⟩,⟨Z1631,Z5388,Z1631,Z1631⟩,⟨Z2455,(R (R (R Z6836 u30 30) u68 68) u94 94),Z2455,Z2455⟩,⟨Z3233,(R Z7336 u108 108),Z3233,Z3233⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3246,(R (R (R Z7345 u30 30) u94 94) u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z827 u72 72),Z4252,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1649,Z5403,Z1649,Z1649⟩,⟨Z2465,(R (R (R Z6841 u68 68) u98 98) u108 108),Z2465,Z2465⟩⟩,⟨⟨Z298,Z3385,Z7507,Z298⟩,⟨Z1011,Z4508,Z1011,Z1011⟩,⟨(R u37 Z1880 37),Z5851,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2665 56),(R Z6938 u104 104),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z509,Z3637,(R (R (R Z7693 u30 30) u94 94) u98 98),Z509⟩,⟨(R Z1198 u85 85),Z4708,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2117,(R Z6464 u104 104),Z2117,Z2117⟩,⟨Z2858,Z7032,Z2858,Z2858⟩⟩,⟨⟨(R Z697 u30 30),Z3881,(R (R Z7801 u104 104) u108 108),(R Z697 u30 30)⟩,⟨(R u91 Z1390 91),Z5155,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2342,(R (R Z6740 u68 68) u104 104),Z2342,Z2342⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7149 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3271,Z7399,(R u65 Z34 65)⟩,⟨Z898,Z4296,Z898,Z898⟩,⟨Z1733,Z5544,Z1733,Z1733⟩,⟨Z2554,(R (R Z6863 u68 68) u108 108),Z2554,Z2554⟩⟩,⟨⟨(R u8 Z356 8),Z3452,(R Z7542 u104 104),(R u8 Z356 8)⟩,⟨(R Z1040 u68 68),Z4564,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u101 Z1902 101),(R Z6016 u68 68),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2698 u120 120),Z6973,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u91 Z558 91),Z3718,(R (R (R Z7710 u30 30) u94 94) u104 104),(R u91 Z558 91)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5066,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2191,(R (R Z6512 u30 30) u94 94),Z2191,Z2191⟩,⟨(R u56 Z2875 56),(R Z7074 u104 104),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z726,Z4092,Z7836,Z726⟩,⟨(R u91 Z1423 91),Z5180,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2378,(R Z6762 u68 68),Z2378,Z2378⟩,⟨Z3093,(R (R Z7191 u30 30) u94 94),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3296,(R (R Z7439 u30 30) u94 94),(R u1 Z89 1)⟩,⟨Z925,Z4368,Z925,Z925⟩,⟨Z1818,Z5737,Z1818,Z1818⟩,⟨(R Z2592 u98 98),Z6889,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u8 Z372 8),Z3521,(R Z7643 u98 98),(R u8 Z372 8)⟩,⟨(R u21 Z1105 21),Z4610,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z1957 u98 98) u104 104),Z6088,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u56 Z2766 56),(R (R Z6989 u30 30) u94 94),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R Z614 u108 108),Z3776,(R (R Z7728 u30 30) u94 94),(R Z614 u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5088,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2229,(R Z6630 u108 108),Z2229,Z2229⟩,⟨(R u121 Z2934 121),(R (R Z7107 u30 30) u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z765,Z4144,Z765,Z765⟩,⟨(R Z1496 u94 94),Z5221,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2420,(R Z6792 u68 68),Z2420,Z2420⟩,⟨(R u121 Z3143 121),Z7237,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3323,(R Z7469 u108 108),(R u8 Z158 8)⟩,⟨(R u91 Z970 91),Z4436,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1834,Z5774,Z1834,Z1834⟩,⟨Z2645,Z6911,Z2645,Z2645⟩⟩,⟨⟨Z480,Z3577,(R Z7664 u104 104),Z480⟩,⟨(R u21 Z1151 21),Z4664,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1999 101),Z6304,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 Z2807 56),(R Z7011 u104 104),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z669,Z3854,(R Z7760 u98 98),Z669⟩,⟨(R u27 Z1365 27),Z5124,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2285 37),(R Z6722 u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2951 57),(R (R Z7125 u30 30) u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z793,Z4188,Z793,Z793⟩,⟨(R u91 Z1591 91),Z5360,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2443,(R Z6823 u68 68),Z2443,Z2443⟩,⟨Z3196,(R Z7268 u104 104),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3258,(R (R Z7349 u30 30) u94 94),(R u65 Z22 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4268,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1653 u94 94),Z5464,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6845 u68 68) u98 98),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨(R u8 Z310 8),Z3418,(R (R (R Z7514 u30 30) u94 94) u104 104),(R u8 Z310 8)⟩,⟨Z1015,Z4520,Z1015,Z1015⟩,⟨(R u101 Z1889 101),(R Z5962 u68 68),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2676,Z6942,Z2676,Z2676⟩⟩,⟨⟨(R u27 Z515 27),Z3644,(R (R (R Z7697 u30 30) u94 94) u104 104),(R u27 Z515 27)⟩,⟨(R u8 Z1204 8),Z4732,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2132,Z6472,Z2132,Z2132⟩,⟨(R u56 Z2863 56),Z7036,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z702,Z3886,(R Z7807 u104 104),Z702⟩,⟨(R u27 Z1395 27),Z5162,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2351,(R Z6745 u68 68),Z2351,Z2351⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7154 u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u56 Z3275 56),Z7409,(R u1 Z38 1)⟩,⟨Z907,Z4312,Z907,Z907⟩,⟨Z1737,Z5616,Z1737,Z1737⟩,⟨Z2562,(R Z6871 u68 68),Z2562,Z2562⟩⟩,⟨⟨(R u8 Z360 8),Z3463,Z7555,(R u8 Z360 8)⟩,⟨(R u21 Z1057 21),Z4572,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1906 37),Z6032,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6977,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z578,Z3742,(R (R (R Z7715 u30 30) u94 94) u108 108),Z578⟩,⟨Z1238,Z5072,Z1238,Z1238⟩,⟨Z2211,(R (R Z6522 u30 30) u94 94),Z2211,Z2211⟩,⟨(R u56 Z2880 56),Z7078,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨Z748,Z4112,Z748,Z748⟩,⟨(R u91 Z1427 91),Z5185,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2382,(R (R Z6771 u68 68) u104 104),Z2382,Z2382⟩,⟨(R Z3101 u108 108),Z7196,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3303,(R (R Z7443 u30 30) u94 94),(R u1 Z99 1)⟩,⟨Z930,Z4388,Z930,Z930⟩,⟨Z1822,Z5754,Z1822,Z1822⟩,⟨Z2616,(R Z6893 u104 104),Z2616,Z2616⟩⟩,⟨⟨(R u65 Z434 65),Z3531,(R Z7649 u98 98),(R u65 Z434 65)⟩,⟨Z1114,Z4620,Z1114,Z1114⟩,⟨(R u37 Z1961 37),Z6100,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2784,(R (R Z6993 u98 98) u104 104),Z2784,Z2784⟩⟩,⟨⟨Z621,Z3786,(R (R Z7733 u98 98) u104 104),Z621⟩,⟨(R Z1329 u30 30),Z5097,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2236,Z6660,Z2236,Z2236⟩,⟨(R u121 Z2939 121),(R Z7111 u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z772,Z4152,Z772,Z772⟩,⟨(R u27 Z1558 27),Z5282,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2430,(R Z6797 u68 68),Z2430,Z2430⟩,⟨Z3155,(R (R Z7242 u30 30) u94 94),Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z165,Z3337,Z7480,Z165⟩,⟨(R u91 Z979 91),Z4448,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1838,Z5780,Z1838,Z1838⟩,⟨Z2649,Z6920,Z2649,Z2649⟩⟩,⟨⟨Z488,Z3593,Z7673,Z488⟩,⟨(R u21 Z1164 21),Z4672,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u56 (R u8 Z2027 8) 56),(R (R Z6308 u30 30) u94 94),(R u56 (R u8 Z2027 8) 56),(R u56 (R u8 Z2027 8) 56)⟩,⟨(R u56 Z2815 56),(R Z7015 u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z673,Z3861,(R Z7766 u98 98),Z673⟩,⟨(R u27 Z1377 27),Z5131,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2310 101),(R Z6726 u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2955 57),(R (R Z7129 u98 98) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u8 Z797 8),Z4206,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1598 91),Z5376,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2447,(R (R (R (R Z6829 u30 30) u68 68) u94 94) u98 98),Z2447,Z2447⟩,⟨(R Z3206 u94 94),(R Z7300 u108 108),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3263,(R Z7356 u98 98),(R u65 Z26 65)⟩,⟨(R u65 Z866 65),Z4278,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1657,Z5472,Z1657,Z1657⟩,⟨(R u57 Z2490 57),(R Z6850 u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z346,Z3434,(R (R Z7519 u30 30) u94 94),Z346⟩,⟨Z1026,Z4532,Z1026,Z1026⟩,⟨(R u101 Z1893 101),(R Z5976 u68 68),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2683,Z6947,Z2683,Z2683⟩⟩,⟨⟨(R u27 Z531 27),Z3663,(R (R Z7701 u30 30) u94 94),(R u27 Z531 27)⟩,⟨(R u56 Z1210 56),Z5020,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R (R Z6496 u30 30) u94 94) u98 98),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u56 Z2867 56),(R (R Z7057 u30 30) u94 94),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z712,Z4060,(R Z7813 u104 104),Z712⟩,⟨(R u27 Z1399 27),Z5169,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2365,(R Z6752 u68 68),Z2365,Z2365⟩,⟨Z3052,Z7167,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u56 Z3279 56),Z7430,(R u1 Z42 1)⟩,⟨Z913,Z4332,Z913,Z913⟩,⟨Z1787,Z5677,Z1787,Z1787⟩,⟨Z2574,(R Z6878 u68 68),Z2574,Z2574⟩⟩,⟨⟨(R u8 Z364 8),Z3495,(R (R (R Z7635 u30 30) u94 94) u104 104),(R u8 Z364 8)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4586,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1911 37),Z6056,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u101 Z2732 101),Z6981,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z588,Z3750,(R (R Z7719 u30 30) u94 94),Z588⟩,⟨(R (R Z1251 u72 72) u120 120),Z5077,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2220 u108 108),(R Z6570 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u56 Z2885 56),Z7083,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z753,Z4124,Z753,Z753⟩,⟨Z1446,Z5192,Z1446,Z1446⟩,⟨Z2401,(R Z6781 u68 68),Z2401,Z2401⟩,⟨(R u57 Z3106 57),Z7203,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3312 u120 120),(R Z7451 u98 98),(R u65 Z125 65)⟩,⟨Z934,Z4400,Z934,Z934⟩,⟨Z1826,Z5762,Z1826,Z1826⟩,⟨Z2626,Z6897,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z450 65),Z3564,Z7654,(R u65 Z450 65)⟩,⟨Z1137,Z4638,Z1137,Z1137⟩,⟨(R u37 Z1971 37),(R (R Z6128 u30 30) u94 94),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2799,(R Z6998 u98 98),Z2799,Z2799⟩⟩,⟨⟨(R Z643 u5 5),Z3813,(R Z7739 u98 98),(R Z643 u5 5)⟩,⟨Z1353,Z5103,Z1353,Z1353⟩,⟨Z2241,Z6700,Z2241,Z2241⟩,⟨(R u121 Z2943 121),Z7116,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z776,Z4162,Z776,Z776⟩,⟨(R u27 Z1565 27),Z5310,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2434,(R Z6802 u68 68),Z2434,Z2434⟩,⟨(R Z3180 u30 30),(R (R Z7246 u30 30) u94 94),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨Z247,Z3352,Z7486,Z247⟩,⟨Z989,Z4468,Z989,Z989⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),Z5796,(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨(R u56 Z2654 56),Z6928,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨Z498,Z3615,Z7683,Z498⟩,⟨Z1182,Z4684,Z1182,Z1182⟩,⟨Z2086,(R (R Z6358 u30 30) u94 94),Z2086,Z2086⟩,⟨Z2849,(R Z7020 u108 108),Z2849,Z2849⟩⟩,⟨⟨Z680,Z3866,(R Z7780 u108 108),Z680⟩,⟨(R u91 Z1381 91),Z5136,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2317 101),(R Z6730 u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2975 121),(R Z7137 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z810,Z4224,Z810,Z810⟩,⟨(R Z1628 u30 30),Z5382,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2451,(R (R (R Z6833 u30 30) u68 68) u94 94),Z2451,Z2451⟩,⟨(R Z3210 u94 94),Z7318,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3267,(R Z7378 u108 108),(R u65 Z30 65)⟩,⟨Z885,Z4288,Z885,Z885⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5493,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2537,(R (R Z6857 u68 68) u104 104),Z2537,Z2537⟩⟩,⟨⟨(R Z350 u72 72),Z3445,(R Z7531 u104 104),(R Z350 u72 72)⟩,⟨(R Z1036 u68 68),Z4552,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1897 101),(R Z5996 u68 68),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2693,Z6955,Z2693,Z2693⟩⟩,⟨⟨(R u91 Z548 91),Z3670,(R (R (R Z7706 u30 30) u94 94) u104 104),(R u91 Z548 91)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5059,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R (R Z6503 u30 30) u94 94) u104 104),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u56 Z2871 56),Z7068,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R Z721 u94 94),Z4076,(R Z7822 u108 108),(R Z721 u94 94)⟩,⟨(R u27 Z1403 27),Z5175,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2374,(R (R Z6757 u68 68) u108 108),Z2374,Z2374⟩,⟨Z3075,Z7176,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u56 Z3284 56),(R (R Z7435 u30 30) u94 94),(R u65 Z66 65)⟩,⟨Z921,Z4348,Z921,Z921⟩,⟨Z1813,Z5708,Z1813,Z1813⟩,⟨(R Z2588 u98 98),(R Z6882 u68 68),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u8 Z368 8),Z3510,(R (R Z7639 u30 30) u94 94),(R u8 Z368 8)⟩,⟨(R u21 Z1098 21),Z4596,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1915 37),(R Z6070 u104 104),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2748 u85 85),(R (R (R Z6985 u30 30) u94 94) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z592,Z3760,(R (R Z7723 u30 30) u94 94),Z592⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5082,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2225,(R Z6616 u104 104),Z2225,Z2225⟩,⟨(R u121 Z2930 121),(R Z7087 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z758,Z4132,Z758,Z758⟩,⟨(R Z1470 u30 30),Z5205,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2409,(R Z6787 u68 68),Z2409,Z2409⟩,⟨(R u121 Z3136 121),(R (R Z7227 u30 30) u94 94),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3316 u120 120),(R Z7464 u104 104),(R u65 Z130 65)⟩,⟨(R u27 Z945 27),Z4420,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1830,Z5768,Z1830,Z1830⟩,⟨Z2639,Z6905,Z2639,Z2639⟩⟩,⟨⟨Z471,Z3570,(R (R Z7660 u104 104) u108 108),Z471⟩,⟨(R (R Z1145 u85 85) u94 94),Z4650,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u101 Z1995 101),Z6210,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2803 u120 120),Z7007,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z648,Z3828,(R (R Z7745 u98 98) u104 104),Z648⟩,⟨Z1357,Z5112,Z1357,Z1357⟩,⟨Z2276,(R Z6717 u68 68),Z2276,Z2276⟩,⟨(R u57 Z2947 57),(R (R (R Z7121 u30 30) u94 94) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u8 Z785 8),Z4178,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1584 91),Z5324,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2438,(R (R Z6819 u68 68) u98 98),Z2438,Z2438⟩,⟨Z3186,(R Z7251 u98 98),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3375,Z7503,(R Z294 u72 72)⟩,⟨Z1003,Z4488,Z1003,Z1003⟩,⟨(R u37 Z1875 37),Z5838,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u56 Z2660 56),Z6934,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z505,Z3620,(R (R (R (R Z7689 u30 30) u94 94) u98 98) u104 104),Z505⟩,⟨Z1194,Z4692,Z1194,Z1194⟩,⟨(R u121 Z2102 121),(R (R Z6450 u30 30) u94 94),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2854 u120 120),Z7027,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z689,Z3875,(R (R Z7797 u104 104) u108 108),Z689⟩,⟨(R u91 Z1385 91),Z5150,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2329,(R Z6736 u68 68),Z2329,Z2329⟩,⟨(R u121 Z2979 121),(R (R Z7145 u104 104) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z819,Z4236,Z819,Z819⟩,⟨(R Z1632 u30 30),Z5390,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2456,(R (R (R Z6837 u30 30) u68 68) u94 94),Z2456,Z2456⟩,⟨Z3234,Z7337,Z3234,Z3234⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3251,(R (R (R Z7346 u30 30) u94 94) u108 108),(R u65 Z19 65)⟩,⟨(R Z828 u72 72),Z4256,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1650,Z5405,Z1650,Z1650⟩,⟨Z2471,(R (R Z6842 u68 68) u98 98),Z2471,Z2471⟩⟩,⟨⟨Z300,Z3412,Z7509,Z300⟩,⟨Z1012,Z4512,Z1012,Z1012⟩,⟨(R u37 Z1883 37),Z5854,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u56 Z2666 56),(R Z6939 u108 108),(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨Z510,Z3639,(R (R (R Z7694 u30 30) u94 94) u98 98),Z510⟩,⟨Z1199,Z4724,Z1199,Z1199⟩,⟨Z2124,(R Z6466 u108 108),Z2124,Z2124⟩,⟨(R u56 Z2860 56),Z7033,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z698,Z3882,(R (R Z7802 u104 104) u108 108),Z698⟩,⟨(R u91 Z1391 91),Z5156,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2345,(R (R Z6741 u68 68) u108 108),Z2345,Z2345⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7151 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z3272 56),(R (R Z7400 u30 30) u94 94),Z35⟩,⟨Z901,Z4302,Z901,Z901⟩,⟨Z1734,Z5550,Z1734,Z1734⟩,⟨Z2557,(R (R Z6865 u68 68) u108 108),Z2557,Z2557⟩⟩,⟨⟨(R u8 Z357 8),Z3456,(R Z7543 u104 104),(R u8 Z357 8)⟩,⟨(R Z1041 u68 68),Z4566,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u101 Z1903 101),(R Z6020 u68 68),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2699 u120 120),(R Z6974 u104 104),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z560,Z3724,(R (R (R Z7711 u30 30) u94 94) u104 104),Z560⟩,⟨Z1228,Z5067,Z1228,Z1228⟩,⟨Z2193,(R (R Z6514 u30 30) u94 94),Z2193,Z2193⟩,⟨(R u56 Z2876 56),(R Z7075 u108 108),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z728,Z4096,Z7849,Z728⟩,⟨(R u91 Z1424 91),Z5181,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2379,(R Z6765 u68 68),Z2379,Z2379⟩,⟨Z3096,(R Z7192 u98 98),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3297,(R (R Z7440 u30 30) u94 94),(R u1 Z90 1)⟩,⟨Z926,Z4372,Z926,Z926⟩,⟨Z1819,Z5750,Z1819,Z1819⟩,⟨(R Z2593 u98 98),(R (R Z6890 u30 30) u94 94),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u8 Z373 8),Z3522,(R (R Z7644 u98 98) u104 104),(R u8 Z373 8)⟩,⟨Z1107,Z4612,Z1107,Z1107⟩,⟨Z1958,Z6092,Z1958,Z1958⟩,⟨(R u56 Z2768 56),(R (R Z6990 u30 30) u94 94),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3780,(R (R Z7730 u30 30) u94 94),(R (R Z615 u68 68) u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5090,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2230,(R Z6636 u108 108),Z2230,Z2230⟩,⟨(R u121 Z2935 121),(R Z7108 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z768,Z4148,Z768,Z768⟩,⟨(R (R Z1498 u85 85) u94 94),Z5268,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2421,(R Z6794 u68 68),Z2421,Z2421⟩,⟨(R u121 Z3144 121),(R (R (R Z7238 u30 30) u94 94) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3325,Z7474,(R u8 Z159 8)⟩,⟨(R u91 Z971 91),Z4440,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1835,Z5776,Z1835,Z1835⟩,⟨Z2646,Z6913,Z2646,Z2646⟩⟩,⟨⟨Z481,Z3578,(R Z7665 u104 104),Z481⟩,⟨(R u21 Z1152 21),Z4666,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z2000 101),(R (R Z6305 u30 30) u94 94),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 Z2808 56),(R Z7012 u104 104),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z670,Z3858,(R Z7762 u98 98),Z670⟩,⟨(R u27 Z1371 27),Z5125,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2291 37),(R (R Z6723 u68 68) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2952 57),(R (R Z7126 u30 30) u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u8 Z794 8),Z4192,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1592 91),Z5361,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2444,(R Z6824 u68 68),Z2444,Z2444⟩,⟨Z3198,(R Z7272 u108 108),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3259,(R (R Z7350 u30 30) u94 94),(R u65 Z23 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4272,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1654 u94 94),Z5466,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2485 u104 104),(R (R Z6846 u68 68) u98 98),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z319,Z3420,(R (R (R Z7515 u30 30) u94 94) u108 108),Z319⟩,⟨Z1016,Z4524,Z1016,Z1016⟩,⟨(R u101 Z1890 101),(R Z5971 u68 68),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2677,Z6943,Z2677,Z2677⟩⟩,⟨⟨(R u27 Z518 27),Z3645,(R (R (R Z7698 u30 30) u94 94) u108 108),(R u27 Z518 27)⟩,⟨(R u8 Z1207 8),Z4988,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2135,Z6480,Z2135,Z2135⟩,⟨(R u56 Z2864 56),Z7038,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z706,Z3951,(R Z7808 u104 104),Z706⟩,⟨(R u27 Z1396 27),Z5163,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2353,(R Z6746 u68 68),Z2353,Z2353⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7157 u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3276,(R (R Z7423 u30 30) u94 94),(R u1 Z39 1)⟩,⟨Z908,Z4318,Z908,Z908⟩,⟨Z1765,Z5667,Z1765,Z1765⟩,⟨Z2563,(R Z6872 u68 68),Z2563,Z2563⟩⟩,⟨⟨(R u8 Z361 8),Z3465,Z7559,(R u8 Z361 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4578,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1907 37),Z6034,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6978,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z580,Z3745,(R (R (R Z7716 u30 30) u94 94) u108 108),Z580⟩,⟨(R Z1248 u72 72),Z5073,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2214,(R (R Z6538 u98 98) u104 104),Z2214,Z2214⟩,⟨(R u56 Z2881 56),Z7079,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z749,Z4116,Z749,Z749⟩,⟨(R u91 Z1428 91),Z5186,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2388,(R Z6773 u68 68),Z2388,Z2388⟩,⟨(R Z3102 u108 108),Z7198,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3306,(R (R Z7445 u98 98) u104 104),(R u1 Z100 1)⟩,⟨Z931,Z4392,Z931,Z931⟩,⟨Z1823,Z5758,Z1823,Z1823⟩,⟨Z2618,(R Z6894 u108 108),Z2618,Z2618⟩⟩,⟨⟨(R u65 Z437 65),Z3536,(R Z7650 u98 98),(R u65 Z437 65)⟩,⟨(R Z1121 u30 30),Z4624,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u37 Z1962 37),Z6122,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2796,(R (R Z6994 u98 98) u108 108),Z2796,Z2796⟩⟩,⟨⟨Z622,Z3787,(R (R Z7734 u98 98) u108 108),Z622⟩,⟨(R Z1330 u30 30),Z5099,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2238,Z6668,Z2238,Z2238⟩,⟨(R u121 Z2940 121),Z7112,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z773,Z4154,Z773,Z773⟩,⟨(R u27 Z1559 27),Z5283,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2431,(R (R Z6798 u68 68) u104 104),Z2431,Z2431⟩,⟨Z3158,(R (R Z7243 u30 30) u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3339,Z7481,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z980 91),Z4452,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5782,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2651,(R (R Z6921 u30 30) u94 94),Z2651,Z2651⟩⟩,⟨⟨Z491,Z3596,Z7676,Z491⟩,⟨Z1173,Z4674,Z1173,Z1173⟩,⟨(R u56 (R u8 Z2030 8) 56),(R Z6318 u104 104),(R u56 (R u8 Z2030 8) 56),(R u56 (R u8 Z2030 8) 56)⟩,⟨Z2824,(R Z7016 u108 108),Z2824,Z2824⟩⟩,⟨⟨Z675,Z3862,(R (R Z7769 u104 104) u108 108),Z675⟩,⟨(R u91 Z1378 91),Z5132,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2311 101),(R Z6727 u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2956 57),(R Z7133 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z806,Z4212,Z806,Z806⟩,⟨Z1603,Z5377,Z1603,Z1603⟩,⟨Z2448,(R (R (R Z6830 u30 30) u68 68) u94 94),Z2448,Z2448⟩,⟨(R Z3207 u94 94),Z7308,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3264,(R Z7359 u98 98),(R u65 Z27 65)⟩,⟨(R u65 Z872 65),Z4280,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1658 u94 94),Z5474,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2516 121),(R Z6851 u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z347 u72 72),Z3437,(R (R Z7520 u30 30) u94 94),(R Z347 u72 72)⟩,⟨Z1028,Z4536,Z1028,Z1028⟩,⟨(R u101 Z1894 101),(R Z5982 u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2687,(R (R Z6948 u30 30) u94 94),Z2687,Z2687⟩⟩,⟨⟨(R u91 Z541 91),Z3665,(R (R Z7702 u30 30) u94 94),(R u91 Z541 91)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5022,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R Z2166 u108 108),(R (R Z6498 u30 30) u94 94),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u56 Z2868 56),(R Z7060 u104 104),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z715,Z4064,(R Z7814 u104 104),Z715⟩,⟨(R u27 Z1400 27),Z5171,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2367,(R (R (R Z6753 u30 30) u68 68) u94 94),Z2367,Z2367⟩,⟨Z3069,Z7169,Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u56 Z3281 56),Z7431,(R u1 Z43 1)⟩,⟨Z914,Z4336,Z914,Z914⟩,⟨Z1788,Z5691,Z1788,Z1788⟩,⟨Z2578,(R Z6879 u68 68),Z2578,Z2578⟩⟩,⟨⟨(R u8 Z365 8),Z3496,(R (R (R Z7636 u30 30) u94 94) u108 108),(R u8 Z365 8)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4588,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1912 37),(R (R Z6058 u30 30) u94 94),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u101 Z2734 101),(R (R (R Z6982 u30 30) u94 94) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z589,Z3752,(R (R Z7720 u30 30) u94 94),Z589⟩,⟨(R (R Z1252 u72 72) u120 120),Z5078,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2221 u108 108),(R Z6572 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2915 57),(R (R Z7084 u30 30) u94 94),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z754,Z4126,Z754,Z754⟩,⟨Z1447,Z5194,Z1447,Z1447⟩,⟨Z2403,(R (R (R Z6782 u30 30) u68 68) u94 94),Z2403,Z2403⟩,⟨(R u57 Z3112 57),(R (R Z7204 u30 30) u94 94),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3313,(R (R Z7461 u104 104) u108 108),(R u65 Z126 65)⟩,⟨Z935,Z4404,Z935,Z935⟩,⟨Z1827,Z5763,Z1827,Z1827⟩,⟨Z2627,Z6898,Z2627,Z2627⟩⟩,⟨⟨Z455,Z3566,Z7656,Z455⟩,⟨Z1140,Z4640,Z1140,Z1140⟩,⟨(R u37 Z1972 37),(R Z6140 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2800 u120 120),(R Z7001 u104 104),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R Z644 u5 5),Z3816,(R (R (R Z7741 u98 98) u104 104) u108 108),(R Z644 u5 5)⟩,⟨(R Z1354 u94 94),Z5106,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2242,(R Z6713 u68 68),Z2242,Z2242⟩,⟨(R u121 Z2944 121),(R (R (R Z7118 u30 30) u94 94) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z777,Z4164,Z777,Z777⟩,⟨(R u27 Z1566 27),Z5315,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2435,(R Z6803 u68 68),Z2435,Z2435⟩,⟨(R Z3181 u30 30),(R (R Z7247 u30 30) u94 94),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3353,Z7487,(R u8 Z261 8)⟩,⟨Z992,Z4472,Z992,Z992⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5799,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2656,Z6929,Z2656,Z2656⟩⟩,⟨⟨Z499,Z3616,Z7685,Z499⟩,⟨Z1183,Z4686,Z1183,Z1183⟩,⟨(R u121 Z2093 121),(R Z6362 u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2850,Z7022,Z2850,Z2850⟩⟩,⟨⟨Z682,Z3868,(R Z7781 u108 108),Z682⟩,⟨(R u91 Z1382 91),Z5137,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2320 101),(R Z6732 u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2976 121),Z7139,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z813,Z4228,Z813,Z813⟩,⟨(R Z1629 u30 30),Z5383,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2452,(R (R (R Z6834 u30 30) u68 68) u94 94),Z2452,Z2452⟩,⟨Z3211,(R (R Z7332 u30 30) u94 94),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3268,Z7384,(R u65 Z31 65)⟩,⟨Z888,Z4290,Z888,Z888⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5494,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2541,(R (R Z6859 u68 68) u104 104),Z2541,Z2541⟩⟩,⟨⟨Z352,Z3446,(R (R Z7539 u104 104) u108 108),Z352⟩,⟨Z1037,Z4556,Z1037,Z1037⟩,⟨(R u101 Z1898 101),(R (R Z5998 u68 68) u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2694 u120 120),Z6956,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3704,(R (R (R Z7707 u30 30) u94 94) u104 104),(R u91 Z554 91)⟩,⟨(R u8 Z1218 8),Z5061,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2170,(R (R (R Z6504 u30 30) u94 94) u104 104),Z2170,Z2170⟩,⟨(R u56 Z2872 56),Z7070,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R Z722 u94 94),Z4080,(R Z7826 u108 108),(R Z722 u94 94)⟩,⟨(R u27 Z1404 27),Z5176,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2375,(R Z6758 u68 68),Z2375,Z2375⟩,⟨Z3076,(R (R Z7177 u30 30) u94 94),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3291,(R (R (R Z7436 u30 30) u94 94) u104 104),(R u65 Z67 65)⟩,⟨Z922,Z4352,Z922,Z922⟩,⟨Z1814,Z5710,Z1814,Z1814⟩,⟨Z2589,Z6885,Z2589,Z2589⟩⟩,⟨⟨(R u8 Z369 8),Z3512,(R (R Z7640 u30 30) u94 94),(R u8 Z369 8)⟩,⟨(R u21 Z1099 21),Z4598,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1939 101),(R Z6072 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2753,(R (R Z6986 u30 30) u94 94),Z2753,Z2753⟩⟩,⟨⟨Z603,Z3762,(R (R Z7724 u30 30) u94 94),Z603⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5083,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2226,(R Z6618 u104 104),Z2226,Z2226⟩,⟨(R u121 Z2931 121),Z7089,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z759,Z4134,Z759,Z759⟩,⟨Z1489,Z5206,Z1489,Z1489⟩,⟨Z2414,(R Z6788 u68 68),Z2414,Z2414⟩,⟨(R u121 Z3137 121),(R Z7230 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3317,(R Z7465 u104 104),(R Z139 u68 68)⟩,⟨(R u27 Z954 27),Z4424,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1831,Z5771,Z1831,Z1831⟩,⟨Z2641,(R (R Z6906 u30 30) u94 94),Z2641,Z2641⟩⟩,⟨⟨Z472,Z3572,(R Z7661 u104 104),Z472⟩,⟨(R (R Z1146 u85 85) u94 94),Z4652,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u101 Z1996 101),(R (R Z6250 u30 30) u94 94),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2804,Z7008,Z2804,Z2804⟩⟩,⟨⟨Z665,Z3829,(R (R Z7746 u98 98) u104 104),Z665⟩,⟨(R Z1358 u94 94),Z5113,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u37 Z2278 37),(R Z6719 u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2948 57),(R (R Z7122 u30 30) u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u8 Z786 8),Z4180,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u91 Z1585 91),Z5328,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2439,(R Z6820 u68 68),Z2439,Z2439⟩,⟨Z3187,Z7263,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),Z3378,(R Z7504 u104 104),(R Z295 u72 72)⟩,⟨Z1005,Z4490,Z1005,Z1005⟩,⟨(R u37 Z1876 37),Z5841,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2662,(R (R Z6935 u30 30) u94 94),Z2662,Z2662⟩⟩,⟨⟨Z506,Z3632,(R (R (R (R Z7690 u30 30) u94 94) u98 98) u108 108),Z506⟩,⟨(R Z1195 u85 85),Z4698,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2106 121),(R Z6454 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2855 u120 120),Z7028,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z692 u30 30),Z3876,(R (R Z7798 u104 104) u108 108),(R Z692 u30 30)⟩,⟨(R u91 Z1387 91),Z5151,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2330,(R (R (R Z6737 u30 30) u68 68) u94 94),Z2330,Z2330⟩,⟨(R u121 Z2980 121),(R Z7146 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z822,Z4244,Z822,Z822⟩,⟨Z1640,Z5394,Z1640,Z1640⟩,⟨Z2460,(R (R (R Z6838 u30 30) u68 68) u94 94),Z2460,Z2460⟩,⟨Z3236,Z7341,Z3236,Z3236⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32056 ok32056)
