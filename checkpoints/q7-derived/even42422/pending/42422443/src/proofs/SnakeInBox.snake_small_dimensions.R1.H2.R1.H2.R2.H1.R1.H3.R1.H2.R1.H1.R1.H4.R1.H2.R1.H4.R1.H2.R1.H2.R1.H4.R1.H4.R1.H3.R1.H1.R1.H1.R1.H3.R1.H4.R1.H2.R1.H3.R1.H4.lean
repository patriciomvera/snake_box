import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s29003 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 57349) (lf 57349)) (node (lf 11745419427) (lf 1144052858045317244) (lf 11745419427) (lf 11745419427)) (node (lf 17114325179) (lf 1062971566977810526) (lf 17114325179) (lf 17114325179)) (node (lf 62129856946225) (lf 1062977068025610300) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10604372102) (lf 139648580960286) (lf 10604372102) (lf 10604372102)) (node (lf 97318390243469) (lf 1112511163147206668) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 8781650055176219508748) (lf 14295916691) (lf 14295916691)) (lf 2039929)) (node (node (lf 102815008792731) (lf 9297870667660967264284) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466515) (lf 1153019921635999776) (lf 1466515) (lf 1466515)) (node (lf 794719) (lf 9445426601454356086804) (lf 794719) (lf 794719)) (lf 70927023841377)) (node (node (lf 122606218076303) (lf 963886880033259564) (lf 122606218076303) (lf 122606218076303)) (node (lf 16845889723) (lf 792710509358350348) (lf 16845889723) (lf 16845889723)) (node (lf 1117024664621449384) (lf 6493992592248802672672) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3309861))) (node (node (node (lf 172037) (lf 3252619) (lf 172037) (lf 172037)) (node (lf 128104447402121) (lf 98416626565146) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197744829) (lf 8707502790911056789516) (lf 141300197744829) (lf 141300197744829)) (lf 141303419347121)) (node (node (lf 10182836931263069331474) (lf 105565599039546) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11879702671) (lf 1152999578522771470) (lf 11879702671) (lf 11879702671)) (node (lf 991319) (lf 8781316789903305113614) (lf 991319) (lf 991319)) (lf 16980599003)) (node (node (lf 1946378261) (lf 9298023790048298139676) (lf 1946378261) (lf 1946378261)) (node (lf 9002857885867424759956) (lf 1071955128611618852) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7181475939) (lf 8191147083631627206676) (lf 7181475939) (lf 7181475939)) (lf 141304359002361)) (node (node (lf 87046201075363972919820312) (lf 1080980470479323182) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 68723839311925) (lf 1071934785767456782) (lf 68723839311925) (lf 68723839311925)) (node (lf 68727060930661) (lf 8781496943784004911136) (lf 68727060930661) (lf 68727060930661)) (lf 3522871))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 15772016813) (lf 135802303610940) (lf 15772016813) (lf 15772016813)) (node (lf 9445602264933327044768) (lf 1044919785340747788) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 2023603)) (node (node (lf 7822230220957885309060) (lf 15436775526) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62125695688749) (lf 1112485875318915098) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569883) (lf 9445453619753585475598) (lf 14698569883) (lf 14698569883)) (lf 139105067180221)) (node (node (lf 103914654638235) (lf 9298275991627431346204) (lf 103914654638235) (lf 103914654638235)) (node (lf 2023575) (lf 135805256826940) (lf 2023575) (lf 2023575)) (node (lf 130307497681061) (lf 9445804903823055896596) (lf 130307497681061) (lf 130307497681061)) (lf 9482770504547611443392)) (node (node (lf 1008911880453062808) (lf 963886881375436864) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139100906021037) (lf 999883788799164442) (lf 139100906021037) (lf 139100906021037)) (node (lf 9298240007368016167116) (lf 8191201135623248773156) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3260741))) (node (node (node (lf 1206980094170578948) (lf 123155772080156) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 59926672416781) (lf 140746616209459) (lf 59926672416781) (lf 59926672416781)) (node (lf 15705260236) (lf 8707601870102859120652) (lf 15705260236) (lf 15705260236)) (lf 16712114405)) (node (node (lf 88520954912905) (lf 139654620758136) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751766697) (lf 1112479278651703328) (lf 106114751766697) (lf 106114751766697)) (node (lf 105785658228184424664186958) (lf 8781496933888400261134) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 115457101795695841518534718)) (node (node (lf 52229017165851) (lf 7084333445201925619756) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526425) (lf 129757942308972) (lf 12953526425) (lf 12953526425)) (node (lf 15638257831) (lf 8707655920994969059354) (lf 15638257831) (lf 15638257831)) (lf 3195157)) (node (node (lf 125906229469349) (lf 1080981572541087830) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808193998979228) (lf 127554355789860) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 110621361574202983892762670) (lf 8781496952580097933360) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3277149)))) (node (node (node (node (lf 1106053) (lf 3260783) (lf 1106053) (lf 1106053)) (node (lf 15503515783) (lf 9372081019704308629600) (lf 15503515783) (lf 15503515783)) (node (lf 1581121) (lf 130857454076014) (lf 1581121) (lf 1581121)) (node (lf 132507192107241) (lf 9445795918614033694780) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 105564659515436) (lf 1204243) (lf 1204243)) (node (lf 130304007577741) (lf 1112518859728715788) (lf 130304007577741) (lf 130304007577741)) (node (lf 981902380739747986) (lf 1153049057351958540) (lf 981902380739747986) (lf 981902380739747986)) (lf 141303956185273)) (node (node (lf 120409073901723) (lf 6641602571436743295004) (lf 120409073901723) (lf 120409073901723)) (node (lf 93091568025198314593337364) (lf 846775147242684452) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510338081) (lf 8191075026037589147668) (lf 6510338081) (lf 6510338081)) (lf 70927023808577)) (node (node (lf 7010483411371519295630) (lf 1135023665873649708) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738222026805) (lf 1062926487001071628) (lf 35738222026805) (lf 35738222026805)) (node (lf 8255299691) (lf 8707601881097975398432) (lf 8255299691) (lf 8255299691)) (lf 3178801))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 98417029218336) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115557171377) (lf 6051198665889813790732) (lf 106115557171377) (lf 106115557171377)) (lf 16175145137)) (node (node (lf 99516071190675) (lf 136351925076026) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015240155279) (lf 738671710735466516) (lf 105015240155279) (lf 105015240155279)) (node (lf 794649) (lf 6936669404126758780942) (lf 794649) (lf 794649)) (lf 17114816699)) (node (node (lf 18143888187405) (lf 1026937273742819356) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564857) (lf 127555362750512) (lf 1564857) (lf 1564857)) (node (lf 15772475619) (lf 9445525680646158417940) (lf 15772475619) (lf 15772475619)) (lf 141304358904033)) (node (node (lf 123705863954589) (lf 8412553066105004310580) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570810925) (lf 738671711876317204) (lf 68723570810925) (lf 68723570810925)) (node (lf 13429734148749317144620) (lf 1062977066146562080) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522875))) (node (node (node (lf 92919001325703) (lf 123159530176523) (lf 92919001325703) (lf 92919001325703)) (node (lf 15772115119) (lf 15570370611) (lf 15772115119) (lf 15772115119)) (node (lf 1884374) (lf 6051252709085342334988) (lf 1884374) (lf 1884374)) (lf 1859795)) (node (node (lf 14429659287) (lf 17047388286) (lf 14429659287) (lf 14429659287)) (node (lf 62126769446957) (lf 1112511164086730778) (lf 62126769446957) (lf 62126769446957)) (node (lf 8389353501) (lf 1044925283033186318) (lf 8389353501) (lf 8389353501)) (lf 139104664527037)) (node (node (lf 88521223348365) (lf 1080980469405581342) (lf 88521223348365) (lf 88521223348365)) (node (lf 3825639465) (lf 1071960077420576828) (lf 3825639465) (lf 3825639465)) (node (lf 134706081079461) (lf 1044923084815204378) (lf 134706081079461) (lf 134706081079461)) (lf 3383707)) (node (node (lf 1368227) (lf 1135023667215827008) (lf 1368227) (lf 1368227)) (node (lf 139101174472885) (lf 1153006176130039834) (lf 139101174472885) (lf 139101174472885)) (node (lf 9298226494919463764140) (lf 9445579732637779984420) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3195211))) (node (node (node (lf 95118293049477) (lf 139648446742556) (lf 95118293049477) (lf 95118293049477)) (node (lf 59927477723149) (lf 806222408020246540) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449862223) (lf 8191147079233580695564) (lf 7449862223) (lf 7449862223)) (lf 16980549845)) (node (node (lf 6789122479188201341064) (lf 8264843990133075312664) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1080961229026328744) (lf 846764698862321696) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 140202833862875) (lf 8781650056275731136526) (lf 140202833862875) (lf 140202833862875)) (lf 141304358887615)) (node (node (lf 52228882915343) (lf 9150368781461153497132) (lf 52228882915343) (lf 52228882915343)) (node (lf 16711622809) (lf 135805659840622) (lf 16711622809) (lf 16711622809)) (node (lf 128108608659625) (lf 1044938477978222618) (lf 128108608659625) (lf 128108608659625)) (lf 3162395)) (node (node (lf 6641602578041397330052) (lf 1135030265627770976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523358271) (lf 846773496096194608) (lf 8523358271) (lf 8523358271)) (node (lf 132507192058031) (lf 8781650074967428808752) (lf 132507192058031) (lf 132507192058031)) (lf 3211615)))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (node (lf 1333091880732508196) (lf 9372081032898448162936) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 35738221944865) (lf 1153052355618406510) (lf 35738221944865) (lf 35738221944865)) (node (lf 132507192074417) (lf 1153049062854885470) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403094675) (lf 136350985551916) (lf 10403094675) (lf 10403094675)) (node (lf 130304812884109) (lf 1153057303689166860) (lf 130304812884109) (lf 130304812884109)) (node (lf 134154714497172) (lf 5682263785514463297550) (lf 134154714497172) (lf 134154714497172)) (lf 1121531563521933496)) (node (node (lf 981886983818403986) (lf 9297933718055750565916) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101716973625493) (lf 999889285216452644) (lf 101716973625493) (lf 101716973625493)) (node (lf 8657838113) (lf 6493992585651732906004) (lf 8657838113) (lf 8657838113)) (lf 70926889590881)) (node (node (lf 8191210140627843072142) (lf 9298167914032467279916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 33539064504365) (lf 693632417067646990) (lf 33539064504365) (lf 33539064504365)) (node (lf 1941739) (lf 8191147090228696973344) (lf 1941739) (lf 1941739)) (lf 3326257))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 128105521225897) (lf 98417297653796) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197728417) (lf 8707529812508821061644) (lf 141300197728417) (lf 141300197728417)) (lf 2023669)) (node (node (lf 117108525703317) (lf 125357211287616) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226767) (lf 1062947928283119636) (lf 12819226767) (lf 12819226767)) (node (lf 778331) (lf 9445426598155821203470) (lf 778331) (lf 778331)) (lf 8658067565)) (node (node (lf 2214830093) (lf 1144030864054665244) (lf 2214830093) (lf 2214830093)) (node (lf 1564851) (lf 1071955129416925232) (lf 1564851) (lf 1564851)) (node (lf 7315693667) (lf 1044957169273520148) (lf 7315693667) (lf 7315693667)) (lf 141304224686305)) (node (node (lf 106113677893785) (lf 9298185932829023305780) (lf 106113677893785) (lf 106113677893785)) (node (lf 95509714830349899516968988) (lf 127553282048020) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 132507057873125) (lf 9445795903220870905888) (lf 132507057873125) (lf 132507057873125)) (lf 3326269))) (node (node (node (lf 92368171745412) (lf 14228324376) (lf 92368171745412) (lf 92368171745412)) (node (lf 128655344107682) (lf 129751499767859) (lf 128655344107682) (lf 128655344107682)) (node (lf 15436791942) (lf 1044923083875680268) (lf 15436791942) (lf 15436791942)) (lf 2007157)) (node (node (lf 14429708439) (lf 138553498501216) (lf 14429708439) (lf 14429708439)) (node (lf 11216124835161333678124) (lf 1062934182441615386) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1567320846489042972) (lf 8191147080333092323342) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 1153060609606910140)) (node (node (lf 6936696433977169445004) (lf 954858789788827688) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4362543129) (lf 1062971569863491678) (lf 4362543129) (lf 4362543129)) (node (lf 1099005867797004452) (lf 6936714446720102334490) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3260685)) (node (node (lf 55528894308389) (lf 9371954901322555981888) (lf 55528894308389) (lf 55528894308389)) (node (lf 103915996946589) (lf 999887087334047776) (lf 103915996946589) (lf 103915996946589)) (node (lf 69826572574823) (lf 9445732855025110859812) (lf 69826572574823) (lf 69826572574823)) (lf 3342667))) (node (node (node (lf 112161730035853) (lf 102265185058846) (lf 112161730035853) (lf 112161730035853)) (node (lf 15906250925) (lf 806232303625043980) (lf 15906250925) (lf 15906250925)) (node (lf 16107962572) (lf 9445525676248111906828) (lf 16107962572) (lf 16107962572)) (lf 16443416757)) (node (node (lf 828750302635278472) (lf 9371783742546483036184) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466419) (lf 127555362619424) (lf 1466419) (lf 1466419)) (node (lf 122610245099679) (lf 1153049057486176270) (lf 122610245099679) (lf 122610245099679)) (lf 9445881521099734106334)) (node (node (lf 105014166282395) (lf 8412526040109193527340) (lf 105014166282395) (lf 105014166282395)) (node (lf 94905178124558541550665754) (lf 1112519965682810988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 132506789388457) (lf 1044957169676173338) (lf 132506789388457) (lf 132506789388457)) (lf 3326235)) (node (node (lf 8412526040113556504708) (lf 1080990368634110054) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341871) (lf 1071953477465129008) (lf 8523341871) (lf 8523341871)) (node (lf 140203773452463) (lf 1153049059767877680) (lf 140203773452463) (lf 140203773452463)) (lf 3514795)))) (node (node (node (node (lf 1409392645) (lf 3424627) (lf 1409392645) (lf 1409392645)) (node (lf 92919941079177) (lf 98415821258766) (lf 92919941079177) (lf 92919941079177)) (node (lf 96718788228421268288241712) (lf 6493893502061884063756) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 141303419347177) (lf 1153051262549229676) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7748434236364146507923) (lf 123156980039726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61027123601455) (lf 1112492471583473678) (lf 61027123601455) (lf 61027123601455)) (node (lf 14967038163) (lf 6936642382528994508814) (lf 14967038163) (lf 14967038163)) (lf 8389615675)) (node (node (lf 18143888236557) (lf 954862087518453788) (lf 18143888236557) (lf 18143888236557)) (node (lf 134702859460757) (lf 127554355650596) (lf 134702859460757) (lf 134702859460757)) (node (lf 141302345490593) (lf 8707601874500905631764) (lf 141302345490593) (lf 141302345490593)) (lf 70926621089857)) (node (node (lf 53328528793625) (lf 9298239971626505338924) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860077) (lf 846754804398522382) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056427) (lf 9445525687243228184608) (lf 2056427) (lf 2056427)) (lf 3522869))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 8560118009301034123428) (lf 135801498304560) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7121298999747529801888) (lf 6051225687487578062860) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2007219)) (node (node (lf 7822122132367603810436) (lf 139650862661696) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 131404458745999) (lf 1071955127537877012) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376087579) (lf 8191075022739054264334) (lf 6376087579) (lf 6376087579)) (lf 8389500989)) (node (node (lf 4093878293) (lf 9371954881531346681884) (lf 4093878293) (lf 4093878293)) (node (lf 1564823) (lf 1153057306105086000) (lf 1564823) (lf 1564823)) (node (lf 7852564517) (lf 1062977065341255700) (lf 7852564517) (lf 7852564517)) (lf 141303419248833)) (node (node (lf 864779649745649816) (lf 1080980471284629562) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139101174472891) (lf 720660611901685786) (lf 139101174472891) (lf 139101174472891)) (node (lf 139104127639725) (lf 1044931881579446308) (lf 139104127639725) (lf 139104127639725)) (lf 3440961))) (node (node (node (lf 106507) (lf 98966515908636) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 130851011412019) (lf 26941055082509) (lf 26941055082509)) (node (lf 1486246157188972554) (lf 6493992581253686394892) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 8389566565)) (node (node (lf 2214797333) (lf 136355548954736) (lf 2214797333) (lf 2214797333)) (node (lf 132503030849709) (lf 1112519960179884058) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825498701911) (lf 9445525677347623534606) (lf 69825498701911) (lf 69825498701911)) (lf 70927023726687)) (node (node (lf 846763051944411276) (lf 1035944473802883112) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12416622761) (lf 1153043562411065438) (lf 12416622761) (lf 12416622761)) (node (lf 1612353544697692198) (lf 8781388854094412939290) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3211535)) (node (node (lf 99517145063587) (lf 9372026958916594040896) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298023808194401697964) (lf 1153009474664923168) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 110621361578709332567834702) (lf 8781713118765142343716) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3227993))) (node (node (node (lf 9961593097067773902854) (lf 123155906297886) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12684992653) (lf 806241099718197260) (lf 12684992653) (lf 12684992653)) (node (lf 1966304) (lf 8781496932788888633356) (lf 1966304) (lf 1966304)) (lf 2040055)) (node (node (lf 85232590831888008332066826) (lf 1080980469002928152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 417811) (lf 1112518861070893088) (lf 417811) (lf 417811)) (node (lf 1144037465621479582) (lf 6493947549655459119124) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 9408965512754617893054)) (node (node (lf 122606352326799) (lf 8412580083304722071596) (lf 122606352326799) (lf 122606352326799)) (node (lf 12685107355) (lf 666609719791747084) (lf 12685107355) (lf 12685107355)) (node (lf 9150666052579048063144) (lf 1071984264998666266) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3211553)) (node (node (lf 11342766243) (lf 1135039061720793200) (lf 11342766243) (lf 11342766243)) (node (lf 12953575583) (lf 1062952875280138300) (lf 12953575583) (lf 12953575583)) (node (lf 1144046262788341934) (lf 1044957171957874748) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3195245))))) (node (node (node (node (node (lf 155653) (lf 3162479) (lf 155653) (lf 155653)) (node (lf 15503515811) (lf 9372026976508780085344) (lf 15503515811) (lf 15503515811)) (node (lf 12819226783) (lf 1071978766232567902) (lf 12819226783) (lf 12819226783)) (node (lf 70926084202545) (lf 1071984267280367676) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 11678113926) (lf 94569274638376) (lf 11678113926) (lf 11678113926)) (node (lf 130304007577765) (lf 127555362455564) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698602707) (lf 9445732841830971326476) (lf 14698602707) (lf 14698602707)) (lf 13872528070710259515448)) (node (node (lf 120407194837147) (lf 9371657643955939688476) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 1153057305031344160) (lf 1482805) (lf 1482805)) (node (lf 8657838175) (lf 6051252713483388846100) (lf 8657838175) (lf 8657838175)) (lf 70927023841345)) (node (node (lf 122608365592731) (lf 1008922876307046444) (lf 122608365592731) (lf 122608365592731)) (node (lf 16845856923) (lf 846753704886894604) (lf 16845856923) (lf 16845856923)) (node (lf 1925227) (lf 6936714450018637217824) (lf 1925227) (lf 1925227)) (lf 3375401))) (node (node (node (lf 303109) (lf 3375481) (lf 303109) (lf 303109)) (node (lf 101716705222821) (lf 84671523119130) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691323553) (lf 8781289767206029213708) (lf 106115691323553) (lf 106115691323553)) (lf 16175177905)) (node (node (lf 10182836931262867980292) (lf 14228602938) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16040468655) (lf 1153019920428040206) (lf 16040468655) (lf 16040468655)) (node (lf 712729) (lf 9445399576558056931342) (lf 712729) (lf 712729)) (lf 16980598971)) (node (node (lf 33537051025421) (lf 9371810766343270563868) (lf 33537051025421) (lf 33537051025421)) (node (lf 9002839869819446395028) (lf 1153019921904435236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15504023779) (lf 1044931880505704468) (lf 15504023779) (lf 15504023779)) (lf 141304359002353)) (node (node (lf 10625756967207516225564) (lf 1117009267498352686) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738221912093) (lf 1152999579060273166) (lf 35738221912093) (lf 35738221912093)) (node (lf 68727060930605) (lf 9445579730438756728864) (lf 68727060930605) (lf 68727060930605)) (lf 3359035))) (node (node (node (lf 1171591) (lf 3211649) (lf 1171591) (lf 1171591)) (node (lf 12550774947) (lf 122054918258739) (lf 12550774947) (lf 12550774947)) (node (lf 9445602263833815416992) (lf 8707556834106585333772) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2056419)) (node (node (lf 10268893331) (lf 16107864176) (lf 10268893331) (lf 10268893331)) (node (lf 35737416622121) (lf 846761396367941658) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846119067) (lf 6493992582353198022670) (lf 16846119067) (lf 16846119067)) (lf 141304224719085)) (node (node (lf 86322065875085) (lf 9372062967922403770396) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076653869361316282518) (lf 1062952878165819452) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 134706081112293) (lf 6051252716781923729434) (lf 134706081112293) (lf 134706081112293)) (lf 9482761497348356702400)) (node (node (lf 11208532131) (lf 1008922877649223744) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021021) (lf 127553684701210) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298240007368016167084) (lf 1044938478649311268) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3293509))) (node (node (node (lf 1206988890263601156) (lf 125354795368476) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 33538124849165) (lf 140749501956224) (lf 33538124849165) (lf 33538124849165)) (node (lf 1941709) (lf 8781388846397831544844) (lf 1941709) (lf 1941709)) (lf 16712114389)) (node (node (lf 101715631349909) (lf 139654889193596) (lf 101715631349909) (lf 101715631349909)) (node (lf 132504104607917) (lf 1112485875721568288) (lf 132504104607917) (lf 132504104607917)) (node (lf 105784551419033653416149022) (lf 9445579720543152078862) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304358985967)) (node (node (lf 34636831121423) (lf 954858790057263148) (lf 34636831121423) (lf 34636831121423)) (node (lf 16711688377) (lf 135805525622892) (lf 16711688377) (lf 16711688377)) (node (lf 16040911015) (lf 8781442897289941483546) (lf 16040911015) (lf 16040911015)) (lf 3227925)) (node (node (lf 99517413499013) (lf 1026943874570682464) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 1062939681140604964) (lf 1564735) (lf 1564735)) (node (lf 132507192090855) (lf 9445579739234849751088) (lf 132507192090855) (lf 132507192090855)) (lf 3293533)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 9298276037806919712880) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738356260913) (lf 140753058726016) (lf 35738356260913) (lf 35738356260913)) (node (lf 16175194349) (lf 9445804925813288452156) (lf 16175194349) (lf 16175194349))) (node (node (lf 1543675923) (lf 14228488236) (lf 1543675923) (lf 1543675923)) (node (lf 103915460010125) (lf 1071933684510515212) (lf 103915460010125) (lf 103915460010125)) (node (lf 16376307922) (lf 8781713105571002810380) (lf 16376307922) (lf 16376307922)) (lf 1153058410315284712)) (node (node (lf 837756402579759250) (lf 6862963500321660567580) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 93091568007182266614972436) (lf 846766897885577252) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 70925010329633) (lf 1044923084412551188) (lf 70925010329633) (lf 70925010329633)) (lf 70927023743041)) (node (node (lf 8191075032088930599054) (lf 1144030865128407084) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738222026797) (lf 1071933686255829004) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040960235) (lf 8781388857392947822624) (lf 16040960235) (lf 16040960235)) (lf 3211569))) (node (node (node (lf 10000375941) (lf 3473785) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160357) (lf 87970058002464) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115557171361) (lf 6493920523659648335884) (lf 106115557171361) (lf 106115557171361)) (lf 17248952497)) (node (node (lf 117108257235091) (lf 138550948364346) (lf 117108257235091) (lf 117108257235091)) (node (lf 131404458762415) (lf 806241100255068180) (lf 131404458762415) (lf 131404458762415)) (node (lf 991257) (lf 1044919785474965518) (lf 991257) (lf 991257)) (lf 16846119099)) (node (node (lf 33537319477269) (lf 1080980469271363612) (lf 33537319477269) (lf 33537319477269)) (node (lf 1515687) (lf 1062947930162167856) (lf 1515687) (lf 1515687)) (node (lf 15504007331) (lf 8707709960891962720276) (lf 15504007331) (lf 15504007331)) (lf 141304358772929)) (node (node (lf 106113677910169) (lf 8265006135112823734324) (lf 106113677910169) (lf 106113677910169)) (node (lf 95507501207548606221221916) (lf 792714907404861460) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13429788193594314407980) (lf 1071984265401319456) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3195197))) (node (node (node (lf 92919001325701) (lf 131955623329803) (lf 92919001325701) (lf 92919001325701)) (node (lf 102266259734690) (lf 15570722952) (lf 102266259734690) (lf 102266259734690)) (node (lf 1753222) (lf 6493974566855176880140) (lf 1753222) (lf 1753222)) (lf 1859763)) (node (node (lf 10671546515) (lf 123159664394326) (lf 10671546515) (lf 10671546515)) (node (lf 62126769446953) (lf 135805256548378) (lf 62126769446953) (lf 62126769446953)) (node (lf 8389402653) (lf 8707601871202370748430) (lf 8389402653) (lf 8389402653)) (lf 1153060609606975724)) (node (node (lf 103914654638229) (lf 1135023664934125598) (lf 103914654638229) (lf 103914654638229)) (node (lf 3825639449) (lf 1153024870713393212) (lf 3825639449) (lf 3825639449)) (node (lf 1099008067021611234) (lf 8707583863400931000346) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3178765)) (node (node (lf 1859747) (lf 1144030866470584384) (lf 1859747) (lf 1859747)) (node (lf 106115557073053) (lf 738678308946083872) (lf 106115557073053) (lf 106115557073053)) (node (lf 9298240007367613317292) (lf 1044957170347261988) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3244363))) (node (node (node (lf 94568470126724) (lf 94568603549726) (lf 94568470126724) (lf 94568470126724)) (node (lf 11879686309) (lf 1112467182681440268) (lf 11879686309) (lf 11879686309)) (node (lf 6375989263) (lf 1044931879968833548) (lf 6375989263) (lf 6375989263)) (lf 16980549813)) (node (node (lf 720660063086346376) (lf 6420241640352802766872) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1080969475564880044) (lf 1112492472791433248) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123710025195679) (lf 9445732842930482954254) (lf 123710025195679) (lf 123710025195679)) (lf 141304358756543)) (node (node (lf 86441664369572614550798358) (lf 6862999537914772619308) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1531963) (lf 140753059078272) (lf 1531963) (lf 1531963)) (node (lf 136905372803303) (lf 8707709964190497603610) (lf 136905372803303) (lf 136905372803303)) (lf 3195163)) (node (node (lf 8412526040113757855906) (lf 1117018066141511780) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228341807) (lf 999895883427070000) (lf 4228341807) (lf 4228341807)) (node (lf 140203907735727) (lf 9445732861622180626480) (lf 140203907735727) (lf 140203907735727)) (lf 3277151)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 1333096278779019300) (lf 135805658841139) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 70922862567473) (lf 5460875833932270125068) (lf 70922862567473) (lf 70922862567473)) (node (lf 17248952559) (lf 8781713150650979549278) (lf 17248952559) (lf 17248952559))) (node (node (lf 14161191059) (lf 138550008840236) (lf 14161191059) (lf 14161191059)) (node (lf 8707709976289488437388) (lf 1112477078420455438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134154714497172) (lf 5903624714399380570126) (lf 134154714497172) (lf 134154714497172)) (lf 1153058410315186360)) (node (node (lf 981886983952621714) (lf 954858788983521308) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 134702591025317) (lf 1112511164757819428) (lf 134702591025317) (lf 134702591025317)) (node (lf 8657838113) (lf 6936714443421567451156) (lf 8657838113) (lf 8657838113)) (lf 70926889590849)) (node (node (lf 8191210140077751713934) (lf 8486529189186280128556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 33539064504349) (lf 720654014831919118) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040943843) (lf 1044931881311010848) (lf 16040943843) (lf 16040943843)) (lf 3391797))) (node (node (node (lf 1543626759) (lf 3391869) (lf 1543626759) (lf 1543626759)) (node (lf 128104984289417) (lf 90169081258020) (lf 128104984289417) (lf 128104984289417)) (node (lf 106115288670369) (lf 8781316788803793485836) (lf 106115288670369) (lf 106115288670369)) (lf 2056437)) (node (node (lf 99516071190661) (lf 131954281152576) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040583343) (lf 1062930883906732052) (lf 16040583343) (lf 16040583343)) (node (lf 745555) (lf 6051252710184853962766) (lf 745555) (lf 745555)) (lf 70926889492541)) (node (node (lf 4093911069) (lf 8265105201110486532124) (lf 4093911069) (lf 4093911069)) (node (lf 1466535) (lf 1153018270220443696) (lf 1466535) (lf 1466535)) (node (lf 6778806309) (lf 8707863083279293595668) (lf 6778806309) (lf 6778806309)) (lf 141304224555201)) (node (node (lf 123705863938201) (lf 9150449853951027707962) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557187765) (lf 1062930885047582740) (lf 106115557187765) (lf 106115557187765)) (node (lf 139104396091627) (lf 9445804910420125663264) (lf 139104396091627) (lf 139104396091627)) (lf 3350935))) (node (node (node (lf 756688309476966532) (lf 86871887822876) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128655344124066) (lf 129754385678444) (lf 128655344124066) (lf 128655344124066)) (node (lf 745551) (lf 8707583855704349605900) (lf 745551) (lf 745551)) (lf 8389599349)) (node (node (lf 14429642887) (lf 139653010145376) (lf 14429642887) (lf 14429642887)) (node (lf 11216124835161333661736) (lf 1112518860668239898) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 191323345469468) (lf 1044931880103051278) (lf 191323345469468) (lf 191323345469468)) (lf 1139548161054703804)) (node (node (lf 720662262378037388) (lf 7084360464600666636328) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8120705081) (lf 1112518865231642718) (lf 8120705081) (lf 8120705081)) (node (lf 1099008066820260004) (lf 8191093043734633545754) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3293453)) (node (node (lf 55528894341157) (lf 9298185939426093072448) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905971869) (lf 127554087354400) (lf 139100905971869) (lf 139100905971869)) (node (lf 69826572574767) (lf 1062977066414997540) (lf 69826572574767) (lf 69826572574767)) (lf 3162451))) (node (node (node (lf 918828892453707908) (lf 105563719991326) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12684992677) (lf 1112477078286237708) (lf 12684992677) (lf 12684992677)) (node (lf 1835212) (lf 8191201122429109239820) (lf 1835212) (lf 1835212)) (lf 991351)) (node (node (lf 828750302635262088) (lf 954868684319883288) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 434227) (lf 127554087215136) (lf 434227) (lf 434227)) (node (lf 140202699612319) (lf 9445795893325266255886) (lf 140202699612319) (lf 140202699612319)) (lf 9445881521099734106302)) (node (node (lf 122606352326811) (lf 7084387488397454164012) (lf 122606352326811) (lf 122606352326811)) (node (lf 11585104750433446281242) (lf 1153051258992459884) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 136904835899561) (lf 8707863086577828479002) (lf 136904835899561) (lf 136904835899561)) (lf 3440927)) (node (node (lf 8412526040113757855876) (lf 1117019165653139558) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341855) (lf 1153018270757945392) (lf 8523341855) (lf 8523341855)) (node (lf 1144046262788374758) (lf 8781713125362212110384) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3457381)))) (node (node (node (node (lf 2483134469) (lf 3473779) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402149) (lf 135799216603150) (lf 128104447402149) (lf 128104447402149)) (node (lf 96718788228421268288241696) (lf 6936615359831718608908) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175177961) (lf 1153052362060857454) (lf 16175177961) (lf 16175177961))) (node (node (lf 1220629) (lf 105565196386356) (lf 1220629) (lf 1220629)) (node (lf 61026184060943) (lf 1062947927880466446) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134423) (lf 8191020979543525720078) (lf 14430134423) (lf 14430134423)) (lf 8523833403)) (node (node (lf 33537319477275) (lf 7084387479601361141788) (lf 33537319477275) (lf 33537319477275)) (node (lf 134702322458773) (lf 135805256630308) (lf 134702322458773) (lf 134702322458773)) (node (lf 17248821409) (lf 8781388850795878055956) (lf 17248821409) (lf 17248821409)) (lf 70926620958785)) (node (node (lf 35736342732825) (lf 9372026947921477763116) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570860061) (lf 999877191729397774) (lf 68723570860061) (lf 68723570860061)) (node (lf 1941613) (lf 8191201133424225517600) (lf 1941613) (lf 1941613)) (lf 3359031))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 8560118009301034123400) (lf 103363220308019) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9445602264933595545776) (lf 6493947545257412608012) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2056439)) (node (node (lf 7822230220957885309074) (lf 14363033686) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8781505959783715618958) (lf 1112519959777230868) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14967070931) (lf 1044923084009897998) (lf 14967070931) (lf 14967070931)) (lf 114852675792889672658419772)) (node (node (lf 4093878285) (lf 9150666010240467468316) (lf 4093878285) (lf 4093878285)) (node (lf 2023615) (lf 999902477677985843) (lf 2023615) (lf 2023615)) (node (lf 13134604257418382426148) (lf 1071984264596013076) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 9482770506747171700960)) (node (node (lf 8265006124671624773784) (lf 1117009268303659066) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 103916399665325) (lf 738675010411200538) (lf 103916399665325) (lf 103916399665325)) (node (lf 139104396091621) (lf 8707655926492527198244) (lf 139104396091621) (lf 139104396091621)) (lf 3547567))) (node (node (node (lf 122891) (lf 105563585773596) (lf 122891) (lf 122891)) (node (lf 59926672416805) (lf 130853897306222) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794253) (lf 6936714439023520940044) (lf 1794253) (lf 1794253)) (lf 8389566517)) (node (node (lf 88520954929301) (lf 138554572243056) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783081) (lf 738678303241830432) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332690001951) (lf 8191201123528620867598) (lf 53332690001951) (lf 53332690001951)) (lf 115457138711704186634747998)) (node (node (lf 846764701413179532) (lf 1080980470076669992) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12416622745) (lf 1153057309192093790) (lf 12416622745) (lf 12416622745)) (node (lf 131407277777123) (lf 9445471640749164757018) (lf 131407277777123) (lf 131407277777123)) (lf 3260687)) (node (node (lf 125906229436579) (lf 9298276011418640646208) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808194401697948) (lf 792723703497883684) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 110620845065368920025317422) (lf 8191201142220318539824) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3178845))) (node (node (node (lf 9961593105863866925062) (lf 131951999451166) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 15906349229) (lf 846775145632071692) (lf 15906349229) (lf 15906349229)) (node (lf 1522266157846519826) (lf 9445579719443640451084) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 2089207)) (node (node (lf 85232590957989897477251082) (lf 1135023664531472408) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1482931) (lf 1071944679626792992) (lf 1482931) (lf 1482931)) (node (lf 1144037465621446814) (lf 6936669407425293664276) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 2105473)) (node (node (lf 122608365609119) (lf 8855301941074556616748) (lf 122608365609119) (lf 122608365609119)) (node (lf 16845873339) (lf 693631317556019212) (lf 16845873339) (lf 16845873339)) (node (lf 1080992019110461608) (lf 1153049058291482650) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3277089)) (node (node (lf 11745435815) (lf 1144046260975550576) (lf 11745435815) (lf 11745435815)) (node (lf 17114341567) (lf 1071960074534895676) (lf 17114341567) (lf 17114341567)) (node (lf 1144045712696983726) (lf 8707863105269526151228) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3244397))))) (node (node (node (node (node (lf 155655) (lf 3211631) (lf 155655) (lf 155655)) (node (lf 11745419399) (lf 9298276029010826690656) (lf 11745419399) (lf 11745419399)) (node (lf 17114325167) (lf 1153043559525384286) (lf 17114325167) (lf 17114325167)) (node (lf 70926084186161) (lf 1153049060573184060) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 11678236815) (lf 14228455464) (lf 11678236815) (lf 11678236815)) (node (lf 103915728511117) (lf 135805256433676) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134419) (lf 1062977064804384780) (lf 14430134419) (lf 14430134419)) (lf 141303956283625)) (node (node (lf 120409073885339) (lf 954855490448588828) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661720085) (lf 806241101328810020) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510338081) (lf 6493974571253223391252) (lf 6510338081) (lf 6510338081)) (lf 70927023808625)) (node (node (lf 122606218043535) (lf 1035944474071318572) (lf 122606218043535) (lf 122606218043535)) (node (lf 9224227824150620029082) (lf 999876092217769996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7449976939) (lf 8191093047033168429088) (lf 7449976939) (lf 7449976939)) (lf 3408169))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (node (lf 97318121808009) (lf 135800021909530) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197744817) (lf 5682263784414951669772) (lf 141300197744817) (lf 141300197744817)) (lf 17248952553)) (node (node (lf 10182836931263069331460) (lf 123157785346106) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 97318524477583) (lf 1152999578523328526) (lf 97318524477583) (lf 97318524477583)) (node (lf 8120885273) (lf 6051225688587089690638) (lf 8120885273) (lf 8120885273)) (lf 17114816747)) (node (node (lf 1946378253) (lf 963886878959517724) (lf 1946378253) (lf 1946378253)) (node (lf 93696104730989123072213014) (lf 1153057305299779620) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15772459235) (lf 8707655917696434176020) (lf 15772459235) (lf 15772459235)) (lf 141304358969585)) (node (node (lf 10625756967207516209176) (lf 7084387492795500675124) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723839311917) (lf 693635715602530324) (lf 68723839311917) (lf 68723839311917)) (node (lf 68726792429613) (lf 1044957170078826528) (lf 68726792429613) (lf 68726792429613)) (lf 3391803))) (node (node (node (lf 1237127) (lf 3309953) (lf 1237127) (lf 1237127)) (node (lf 15772115117) (lf 122054918463582) (lf 15772115117) (lf 15772115117)) (node (lf 21744091140) (lf 8781343810401557757964) (lf 21744091140) (lf 21744091140)) (lf 2056403)) (node (node (lf 10671562903) (lf 16644735096) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446959) (lf 846761400327438362) (lf 62126769446959) (lf 62126769446959)) (node (lf 1126021967331868826) (lf 6936714440123032567822) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 141304224719037)) (node (node (lf 103914386186389) (lf 9372080982320913285148) (lf 103914386186389) (lf 103914386186389)) (node (lf 1515577) (lf 1112518862949941308) (lf 1515577) (lf 1515577)) (node (lf 130307766132901) (lf 6493974574551758274586) (lf 130307766132901) (lf 130307766132901)) (lf 3162371)) (node (node (lf 1351843) (lf 1080980471687282752) (lf 1351843) (lf 1351843)) (node (lf 106115557138605) (lf 1062934183582466074) (lf 106115557138605) (lf 106115557138605)) (node (lf 8855504637150434525356) (lf 8707709969688055742500) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3342661))) (node (node (node (lf 1206988891270258698) (lf 136349911810076) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 59927477723173) (lf 140746616209527) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679501) (lf 9445471633052583362572) (lf 1679501) (lf 1679501)) (lf 16712114357)) (node (node (lf 101715094446217) (lf 7084252369413516525592) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607913) (lf 846764694902824992) (lf 132504104607913) (lf 132504104607913)) (node (lf 105785658228184424664121374) (lf 1044957168870866958) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358985951)) (node (node (lf 52229017165839) (lf 8264925065921484406828) (lf 52229017165839) (lf 52229017165839)) (node (lf 12416524441) (lf 130857453862963) (lf 12416524441) (lf 12416524441)) (node (lf 9076870068535266394278) (lf 9445525683944693301274) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277077)) (node (node (lf 125906229502117) (lf 1080987070099226720) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592315) (lf 1071946880395362340) (lf 4362592315) (lf 4362592315)) (node (lf 140203907735787) (lf 1044957171152568368) (lf 140203907735787) (lf 140203907735787)) (lf 3342685)))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 9372063014101892137072) (lf 1384489) (lf 1384489)) (node (lf 35738356162593) (lf 1071986462813962348) (lf 35738356162593) (lf 35738356162593)) (node (lf 141303419363561) (lf 1062977070307311710) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1812111379) (lf 123156845821996) (lf 1812111379) (lf 1812111379)) (node (lf 130304812884133) (lf 1071955127001006092) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295908500) (lf 9445795892225754628108) (lf 14295908500) (lf 14295908500)) (lf 9445854497302812360888)) (node (node (lf 981871590655615122) (lf 7084324429206577840156) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447589) (lf 999889283538378788) (lf 103916265447589) (lf 103916265447589)) (node (lf 1056865) (lf 8707583860102396117012) (lf 1056865) (lf 1056865)) (lf 70927023611969)) (node (node (lf 8191210140627843104918) (lf 8412724198492798189612) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026781) (lf 1152998479548645388) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906726115) (lf 9445471644047699640352) (lf 15906726115) (lf 15906726115)) (lf 3260721))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 135800424562720) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115557105825) (lf 6936642381429482881036) (lf 106115557105825) (lf 106115557105825)) (lf 9445818464107210014896)) (node (node (lf 86321931657349) (lf 14228652096) (lf 86321931657349) (lf 86321931657349)) (node (lf 11745419407) (lf 1112485874916261908) (lf 11745419407) (lf 11745419407)) (node (lf 1549304248956272664) (lf 8707556835206096961550) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 2072701)) (node (node (lf 2214830101) (lf 1117009266290393116) (lf 2214830101) (lf 2214830101)) (node (lf 1515671) (lf 1112518862144634928) (lf 1515671) (lf 1515671)) (node (lf 1053968771944571042) (lf 8781496937186935144468) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 141304224751857)) (node (node (lf 123705863954585) (lf 9298023803242437673012) (lf 123705863954585) (lf 123705863954585)) (node (lf 95509714830349899919622172) (lf 846758102933405716) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13429788191944845590572) (lf 1153049058694135840) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3277117))) (node (node (node (lf 756688309476966532) (lf 85772107743256) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128654538801314) (lf 15570370679) (lf 128654538801314) (lf 128654538801314)) (node (lf 1884294) (lf 6936696424625011425292) (lf 1884294) (lf 1884294)) (lf 1728691)) (node (node (lf 14429642899) (lf 139652339056726) (lf 14429642899) (lf 14429642899)) (node (lf 11215908654132681343016) (lf 1062934181702950938) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 191323345518682) (lf 8781388847497343172622) (lf 191323345518682) (lf 191323345518682)) (lf 9445872513900345131196)) (node (node (lf 103914654638221) (lf 954857690277183528) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120639541) (lf 1153057306910392380) (lf 8120639541) (lf 8120639541)) (node (lf 9003074085041039229092) (lf 8781370839695903424538) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195149)) (node (node (lf 1351717) (lf 9150593972437638709312) (lf 1351717) (lf 1351717)) (node (lf 139101174472877) (lf 792721504474628128) (lf 139101174472877) (lf 139101174472877)) (node (lf 1957999) (lf 8707863092075386617892) (lf 1957999) (lf 1957999)) (lf 3260747))) (node (node (node (lf 112160656171140) (lf 95668115193886) (lf 112160656171140) (lf 112160656171140)) (node (lf 12685025453) (lf 806229005090111500) (lf 12685025453) (lf 12685025453)) (node (lf 7449731087) (lf 8707655913298387664908) (lf 7449731087) (lf 7449731087)) (lf 16443547861)) (node (node (lf 828750302635278484) (lf 954857689203441688) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1080969475564880040) (lf 1112511164489383968) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 140202833862871) (lf 1062977064938602510) (lf 140202833862871) (lf 140202833862871)) (lf 140204578824415)) (node (node (lf 88521357615255) (lf 7084360466799689891884) (lf 88521357615255) (lf 88521357615255)) (node (lf 11584834534455804051482) (lf 1071986461069115443) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 132506789404841) (lf 8781496940485470027802) (lf 132506789404841) (lf 132506789404841)) (lf 3244315)) (node (node (lf 8412490009117514285188) (lf 1135032464651026532) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228341791) (lf 127555161096240) (lf 4228341791) (lf 4228341791)) (node (lf 140203773485287) (lf 1062977067220303920) (lf 140203773485287) (lf 140203773485287)) (lf 3318163)))) (node (node (node (node (lf 89070240841860) (lf 3359091) (lf 89070240841860) (lf 89070240841860)) (node (lf 1333096279248805926) (lf 98415687041036) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 70922862567457) (lf 5903597691702104670220) (lf 70922862567457) (lf 70922862567457)) (node (lf 141303419363505) (lf 9445795937305731367006) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10403111059) (lf 139649520484396) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 806234502782550030) (lf 1433647) (lf 1433647)) (node (lf 16376307860) (lf 6051198666989325418510) (lf 16376307860) (lf 16376307860)) (lf 8523849851)) (node (node (lf 1286173) (lf 6862999529118679597084) (lf 1286173) (lf 1286173)) (node (lf 103915996881045) (lf 127554355093540) (lf 103915996881045) (lf 103915996881045)) (node (lf 17248821471) (lf 8191093040436098662420) (lf 17248821471) (lf 17248821471)) (lf 70926889525313)) (node (node (lf 1318945) (lf 9150611975841031946284) (lf 1318945) (lf 1318945)) (node (lf 68723570860085) (lf 738668413341433870) (lf 68723570860085) (lf 68723570860085)) (node (lf 1958123) (lf 8707655924293503942688) (lf 1958123) (lf 1958123)) (lf 3424565))) (node (node (node (lf 2617368583) (lf 3416479) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160329) (lf 135800692998180) (lf 128105521160329) (lf 128105521160329)) (node (lf 141300197695649) (lf 9445399575458545303564) (lf 141300197695649) (lf 141300197695649)) (lf 2007267)) (node (node (lf 117110136316053) (lf 136352327729216) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452239) (lf 1112518860265586708) (lf 16040452239) (lf 16040452239)) (node (lf 1007707) (lf 6493974567954688507918) (lf 1007707) (lf 1007707)) (lf 8658067517)) (node (node (lf 33537050976269) (lf 9371909845535072895004) (lf 33537050976269) (lf 33537050976269)) (node (lf 1466519) (lf 1153019922709741616) (lf 1466519) (lf 1466519)) (node (lf 7852630117) (lf 8781650059574266019860) (lf 7852630117) (lf 7852630117)) (lf 141303956250849)) (node (node (lf 123708011454621) (lf 9298023806540972556346) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557187757) (lf 1071938084302340116) (lf 106115557187757) (lf 106115557187757)) (node (lf 132507057873069) (lf 6936768495413189017636) (lf 132507057873069) (lf 132507057873069)) (lf 3375425))) (node (node (node (lf 92369178402950) (lf 92369446043676) (lf 92369178402950) (lf 92369178402950)) (node (lf 1417261) (lf 129751499858028) (lf 1417261) (lf 1417261)) (node (lf 876623) (lf 8781370831999322030092) (lf 876623) (lf 876623)) (lf 8121131109)) (node (node (lf 7895918115861830975622) (lf 131956697071716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97318524526761) (lf 1071941381091909658) (lf 97318524526761) (lf 97318524526761)) (node (lf 191323345518620) (lf 8707655914397899292686) (lf 191323345518620) (lf 191323345518620)) (lf 1153060609204256956)) (node (node (lf 846764701413228692) (lf 954865386858692648) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8120639529) (lf 1071978764487606323) (lf 8120639529) (lf 8120639529)) (node (lf 1099008067021611172) (lf 1044925283838492698) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3326221)) (node (node (lf 88255274414894044026257412) (lf 9150666030031676768320) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100905906333) (lf 1062937482117349408) (lf 139100905906333) (lf 139100905906333)) (node (lf 69826438324271) (lf 1071984265669754916) (lf 69826438324271) (lf 69826438324271)) (lf 3227987))) (node (node (node (lf 1171471) (lf 14228373534) (lf 1171471) (lf 1171471)) (node (lf 11611185293) (lf 806234502648332300) (lf 11611185293) (lf 11611185293)) (node (lf 1966284) (lf 1044938477038698508) (lf 1966284) (lf 1966284)) (lf 1040503)) (node (node (lf 1269787) (lf 1008922874964869144) (lf 1269787) (lf 1269787)) (node (lf 483379) (lf 135805256597536) (lf 483379) (lf 483379)) (node (lf 1144037465621479638) (lf 9445804900524521013262) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 9445881521099733975230)) (node (node (lf 88521357582479) (lf 954865387127128108) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819341499) (lf 1153052358504087662) (lf 12819341499) (lf 12819341499)) (node (lf 136905372803241) (lf 8781650062872800903194) (lf 136905372803241) (lf 136905372803241)) (lf 3490079)) (node (node (lf 1368103) (lf 1135033564162654310) (lf 1368103) (lf 1368103)) (node (lf 12953575611) (lf 999902480496836668) (lf 12953575611) (lf 12953575611)) (node (lf 1080995317913796782) (lf 9445795912016963928112) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3457383)))) (node (node (node (node (lf 106501) (lf 3506547) (lf 106501) (lf 106501)) (node (lf 97318121824393) (lf 98416223911956) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691421873) (lf 8190993956846249820172) (lf 106115691421873) (lf 106115691421873)) (node (lf 132507057856689) (lf 9445804952201567518828) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 83417800140907063963435012) (lf 14228553780) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 1112518859862933518) (lf 11879702695) (lf 11879702695)) (node (lf 14967038103) (lf 1044916486940033038) (lf 14967038103) (lf 14967038103)) (lf 17114833147)) (node (node (lf 2214830107) (lf 954865386053386268) (lf 2214830107) (lf 2214830107)) (node (lf 6936804533563976614036) (lf 1062947929356861476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 140752589668512) (lf 9445471637450629873684) (lf 140752589668512) (lf 140752589668512)) (lf 116061638510497148122693696)) (node (node (lf 53330676293657) (lf 9298023799943902789678) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221977645) (lf 127552879394830) (lf 35738221977645) (lf 35738221977645)) (node (lf 68726792478821) (lf 1044938478380875808) (lf 68726792478821) (lf 68726792478821)) (lf 3424567))) (node (node (node (lf 1122439) (lf 3408255) (lf 1122439) (lf 1122439)) (node (lf 11745468579) (lf 103366106611772) (lf 11745468579) (lf 11745468579)) (node (lf 9445602264933595545760) (lf 6936669403027247153164) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 2023651)) (node (node (lf 7822230218758660702340) (lf 15034122336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1450033) (lf 738675004706947098) (lf 1450033) (lf 1450033)) (node (lf 16846151899) (lf 8707583856803861233678) (lf 16846151899) (lf 16846151899)) (lf 141304224768237)) (node (node (lf 88521223397525) (lf 9298239962830412316700) (lf 88521223397525) (lf 88521223397525)) (node (lf 1368215) (lf 999902479355985980) (lf 1368215) (lf 1368215)) (node (lf 130307766132963) (lf 1153049057888829460) (lf 130307766132963) (lf 130307766132963)) (lf 9482770506747171700928)) (node (node (lf 1008911880453079196) (lf 1135023666813173818) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 139100906021045) (lf 792718205939744794) (lf 139100906021045) (lf 139100906021045)) (node (lf 139104396091565) (lf 8781442902787499622436) (lf 139104396091565) (lf 139104396091565)) (lf 3178821))) (node (node (node (lf 221195) (lf 14228357148) (lf 221195) (lf 221195)) (node (lf 33538393350157) (lf 130851011485806) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925325) (lf 8191093036038052151308) (lf 1925325) (lf 1925325)) (lf 7852564533)) (node (node (lf 84122774184073) (lf 139654083887216) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030849705) (lf 806234503990509600) (lf 132503030849705) (lf 132503030849705)) (node (lf 69825498701855) (lf 1044938477172916238) (lf 69825498701855) (lf 69825498701855)) (lf 115457138711704186634747966)) (node (node (lf 1302559) (lf 1135023665605214248) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 129757942218803) (lf 16711622837) (lf 16711622837)) (node (lf 15638257891) (lf 8191147086930162090010) (lf 15638257891) (lf 15638257891)) (lf 3293455)) (node (node (lf 99517413531813) (lf 9372062987713613070400) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401632412) (lf 846766899026427940) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 110621361578709332567638062) (lf 1044938479454617648) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3195229))) (node (node (node (lf 9961593105864873598986) (lf 136350046027806) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 15906218125) (lf 1112492471449255948) (lf 15906218125) (lf 15906218125)) (node (lf 14430150867) (lf 1044957168736649228) (lf 14430150867) (lf 14430150867)) (lf 2023655)) (node (node (lf 85232590957988797898440714) (lf 7895918118056491204636) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1532083) (lf 1071955128343183392) (lf 1532083) (lf 1532083)) (node (lf 1144036915530088606) (lf 8707556838504631844884) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70927023841401)) (node (node (lf 87421577519247) (lf 9150449846254446313516) (lf 87421577519247) (lf 87421577519247)) (node (lf 138001394393243) (lf 720652915320291340) (lf 138001394393243) (lf 138001394393243)) (node (lf 1117020816129425576) (lf 8781713113267584204826) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3326241)) (node (node (lf 11342766215) (lf 1135043459767304312) (lf 11342766215) (lf 11342766215)) (node (lf 12819325103) (lf 1153024867827712060) (lf 12819325103) (lf 12819325103)) (node (lf 1974385) (lf 8781650081564498575420) (lf 1974385) (lf 1974385)) (lf 3260781))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3244399) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 15503581351) (lf 9372063005305799114848) (lf 15503581351) (lf 15503581351)) (node (lf 17114325151) (lf 129757942448236) (lf 17114325151) (lf 17114325151)) (node (lf 1657386792662171696) (lf 8781713131959281877052) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 95668115988614) (lf 98967589650476) (lf 95668115988614) (lf 95668115988614)) (node (lf 130304812916909) (lf 1062947927746248716) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698569875) (lf 1071984264059142156) (lf 14698569875) (lf 14698569875)) (lf 136905641238713)) (node (node (lf 102815008776339) (lf 6420241642551826022428) (lf 102815008776339) (lf 102815008776339)) (node (lf 93091568025198314593337380) (lf 846766893926080548) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8657838175) (lf 6936696429023057936404) (lf 8657838175) (lf 8657838175)) (lf 70927023808609)) (node (node (lf 122608365592719) (lf 1117009267364134956) (lf 122608365592719) (lf 122608365592719)) (node (lf 1548349) (lf 127552745177100) (lf 1548349) (lf 1548349)) (node (lf 7449960547) (lf 1044925284241145888) (lf 7449960547) (lf 7449960547)) (lf 3457321))) (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289445) (lf 87970057445408) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197744801) (lf 5903624713299868942348) (lf 141300197744801) (lf 141300197744801)) (lf 141303419314353)) (node (node (lf 86321931657363) (lf 125356808634426) (lf 86321931657363) (lf 86321931657363)) (node (lf 131403519221927) (lf 738671706172063764) (lf 131403519221927) (lf 131403519221927)) (node (lf 991329) (lf 6493947546356924235790) (lf 991329) (lf 991329)) (lf 17114816731)) (node (node (lf 4093878299) (lf 1008922875233304604) (lf 4093878299) (lf 4093878299)) (node (lf 1515699) (lf 846775148047990832) (lf 1515699) (lf 1515699)) (node (lf 15369789603) (lf 8781442893991406600212) (lf 15369789603) (lf 15369789603)) (lf 141304358969569)) (node (node (lf 88521357631641) (lf 954865387663999028) (lf 88521357631641) (lf 88521357631641)) (node (lf 33538661785629) (lf 720657313366802452) (lf 33538661785629) (lf 33538661785629)) (node (lf 13429788193594314408036) (lf 8707863089876363362336) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3440955))) (node (node (node (lf 1368199) (lf 116558701756427) (lf 1368199) (lf 1368199)) (node (lf 12550791331) (lf 135804585312350) (lf 12550791331) (lf 12550791331)) (node (lf 15503908999) (lf 9445426597056309575692) (lf 15503908999) (lf 15503908999)) (lf 2056371)) (node (node (lf 10268893319) (lf 16913170556) (lf 10268893319) (lf 10268893319)) (node (lf 62125695672361) (lf 1112492472388780058) (lf 62125695672361) (lf 62125695672361)) (node (lf 8389402715) (lf 8191093037137563779086) (lf 8389402715) (lf 8389402715)) (lf 141304224653501)) (node (node (lf 103914386186381) (lf 954857689606094878) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543157) (lf 1071960072789655603) (lf 4362543157) (lf 4362543157)) (node (lf 134705812644005) (lf 6936696432321592819738) (lf 134705812644005) (lf 134705812644005)) (lf 3547567)) (node (node (lf 15235063971) (lf 1117009268706312256) (lf 15235063971) (lf 15235063971)) (node (lf 106115557138589) (lf 1071941382837223450) (lf 106115557138589) (lf 106115557138589)) (node (lf 9298240007368015970476) (lf 8781496945983028166692) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3162443))) (node (node (node (lf 9887652997285959254020) (lf 138548935098396) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926403915789) (lf 140754065358976) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480269) (lf 6936768482219049484300) (lf 15906480269) (lf 15906480269)) (lf 16980549861)) (node (node (lf 101715631349897) (lf 954848893110288408) (lf 101715631349897) (lf 101715631349897)) (node (lf 864788446912544936) (lf 846775146974248992) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123710025195735) (lf 8707863079980758712334) (lf 123710025195735) (lf 123710025195735)) (lf 141304358887647)) (node (node (lf 34636696870927) (lf 8412499018511429255212) (lf 34636696870927) (lf 34636696870927)) (node (lf 16711622825) (lf 130857454428270) (lf 16711622825) (lf 16711622825)) (node (lf 132506789404901) (lf 8191201130125690634266) (lf 132506789404901) (lf 132506789404901)) (lf 3326229)) (node (node (lf 125906229436549) (lf 1117015867118256224) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592287) (lf 1153011673688178724) (lf 4362592287) (lf 4362592287)) (node (lf 140203907735783) (lf 8707863098672456384560) (lf 140203907735783) (lf 140203907735783)) (lf 3162463)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (node (lf 31339370061861) (lf 9372081028500401651824) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738222010417) (lf 1153051256106778732) (lf 35738222010417) (lf 35738222010417)) (node (lf 16175194345) (lf 1071984269562069086) (lf 16175194345) (lf 16175194345))) (node (node (lf 10134659219) (lf 131952938975276) (lf 10134659219) (lf 10134659219)) (node (lf 130303739076749) (lf 1153019920293822476) (lf 130303739076749) (lf 130303739076749)) (node (lf 134154714497172) (lf 9445804899425009385484) (lf 134154714497172) (lf 134154714497172)) (lf 1153058410315284664)) (node (node (lf 981886983952629915) (lf 954857689471877148) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916265447573) (lf 999897534573559844) (lf 103916265447573) (lf 103916265447573)) (node (lf 794657) (lf 8781370836397368541204) (lf 794657) (lf 794657)) (lf 70926889590897)) (node (node (lf 8191210140627843104910) (lf 8855446056262632734764) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723839311931) (lf 666610819303374862) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846266603) (lf 6936768493214165762080) (lf 16846266603) (lf 16846266603)) (lf 3309873))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 101716705222793) (lf 90169080700964) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197728433) (lf 1044916486805815308) (lf 141300197728433) (lf 141300197728433)) (lf 111830139851395718072385586)) (node (node (lf 99516339658901) (lf 123158187999296) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452263) (lf 1062930883168067604) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 8781343811501069385742) (lf 1794139) (lf 1794139)) (lf 8389615725)) (node (node (lf 33537319477261) (lf 1135023664799907868) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023609) (lf 1071953475719815216) (lf 2023609) (lf 2023609)) (node (lf 1876069) (lf 9445579723841686962196) (lf 1876069) (lf 1876069)) (lf 141304224751841)) (node (node (lf 123708011454623) (lf 9298167918430513791028) (lf 123708011454623) (lf 123708011454623)) (node (lf 95509714816837451367415836) (lf 999880490264281108) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13429788193594314358828) (lf 8781713116566119088160) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3309885))) (node (node (node (lf 83572078723204) (lf 94568200896536) (lf 83572078723204) (lf 83572078723204)) (node (lf 128655344124076) (lf 16577790088) (lf 128655344124076) (lf 128655344124076)) (node (lf 15436791942) (lf 8191075021639542636556) (lf 15436791942) (lf 15436791942)) (lf 9224480056518695862450)) (node (node (lf 10671546503) (lf 136354475212896) (lf 10671546503) (lf 10671546503)) (node (lf 11216124826914795126824) (lf 1062947928685772826) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 191321466421276) (lf 9445471634152094990350) (lf 191321466421276) (lf 191321466421276)) (lf 1153060609606975676)) (node (node (lf 103914386137229) (lf 8264916056523206393896) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362543145) (lf 135805257105502) (lf 4362543145) (lf 4362543145)) (node (lf 1062977070778040484) (lf 6493992588950267789338) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3244301)) (node (node (lf 55528357437477) (lf 9298167925027583557696) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472861) (lf 846764700003172384) (lf 139101174472861) (lf 139101174472861)) (node (lf 62129856929839) (lf 8781650068370359042084) (lf 62129856929839) (lf 62129856929839)) (lf 3293515))) (node (node (node (lf 112161729912964) (lf 98966650126366) (lf 112161729912964) (lf 112161729912964)) (node (lf 11879686285) (lf 1112473779751305228) (lf 11879686285) (lf 11879686285)) (node (lf 16175079629) (lf 8781442889593360089100) (lf 16175079629) (lf 16175079629)) (lf 16443547829)) (node (node (lf 828746454143238280) (lf 9150395792063801491480) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1080969475564863656) (lf 127554086658080) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123710025162911) (lf 1071984264193359886) (lf 123710025162911) (lf 123710025162911)) (lf 140203773386943)) (node (node (lf 88521357615247) (lf 8264952087519248678956) (lf 88521357615247) (lf 88521357615247)) (node (lf 11585104751533025091634) (lf 1071986465699643500) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 136904835915945) (lf 9445579727140221845530) (lf 136904835915945) (lf 136904835915945)) (lf 3277083)) (node (node (lf 8412526037914533249156) (lf 1144039663905783908) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341883) (lf 1062946278210371632) (lf 8523341883) (lf 8523341883)) (node (lf 131407411994799) (lf 1071984266475061296) (lf 131407411994799) (lf 131407411994799)) (lf 3342687)))) (node (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (node (lf 97318121824421) (lf 135799082385420) (lf 97318121824421) (lf 97318121824421)) (node (lf 70922862469153) (lf 6051171644292049518604) (lf 70922862469153) (lf 70922862469153)) (node (lf 16175194289) (lf 1071986469256413292) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161240211) (lf 14228504622) (lf 14161240211) (lf 14161240211)) (node (lf 34637904994319) (lf 846775145766289422) (lf 34637904994319) (lf 34637904994319)) (node (lf 1761367) (lf 6493920524759159963662) (lf 1761367) (lf 1761367)) (lf 8389615723)) (node (node (lf 18143888236565) (lf 7084360458003596869660) (lf 18143888236565) (lf 18143888236565)) (node (lf 134702859460773) (lf 127555362652196) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101321377) (lf 1044925283435839508) (lf 15101321377) (lf 15101321377)) (lf 70926889394241)) (node (node (lf 35736342749213) (lf 9371972904725949218860) (lf 35736342749213) (lf 35736342749213)) (node (lf 33539064438813) (lf 792711608869978126) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925347) (lf 8781442900588476366880) (lf 1925347) (lf 1925347)) (lf 3473717))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9597689991) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 98418102960176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197630113) (lf 5903651734897633214476) (lf 141300197630113) (lf 141300197630113)) (lf 2007251)) (node (node (lf 6641530511650192507012) (lf 138551351017536) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131403384938639) (lf 1071938082557026324) (lf 131403384938639) (lf 131403384938639)) (node (lf 745499) (lf 6936696425724523053070) (lf 745499) (lf 745499)) (lf 8389566573)) (node (node (lf 1946329101) (lf 8855446047466539712540) (lf 1946329101) (lf 1946329101)) (node (lf 1564839) (lf 1153018270221000752) (lf 1564839) (lf 1564839)) (node (lf 7315693605) (lf 9445732846229017837588) (lf 7315693605) (lf 7315693605)) (lf 141303956119745)) (node (node (lf 123708011454617) (lf 963886880972783674) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557187741) (lf 1153002877595156500) (lf 106115557187741) (lf 106115557187741)) (node (lf 139104127639781) (lf 8191147092427720228900) (lf 139104127639781) (lf 139104127639781)) (lf 3408193))) (node (node (node (lf 92369178402948) (lf 94568469331996) (lf 92369178402948) (lf 92369178402948)) (node (lf 33538393350181) (lf 135805524836460) (lf 33538393350181) (lf 33538393350181)) (node (lf 876635) (lf 9445453618654073847820) (lf 876635) (lf 876635)) (lf 8121131061)) (node (node (lf 1253401) (lf 138553766936676) (lf 1253401) (lf 1253401)) (node (lf 106114751783085) (lf 1071955127940530202) (lf 106114751783085) (lf 106114751783085)) (node (lf 1826911) (lf 8781442890692871716878) (lf 1826911) (lf 1826911)) (lf 2089087)) (node (node (lf 846764701413228684) (lf 1008922876038610984) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953526453) (lf 1071978769118249054) (lf 12953526453) (lf 12953526453)) (node (lf 1892455) (lf 8707601877799440515098) (lf 1892455) (lf 1892455)) (lf 3162383)) (node (node (lf 95119098552483) (lf 9298239982621621616704) (lf 95119098552483) (lf 95119098552483)) (node (lf 7084401006900703232156) (lf 1071944681372106784) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 69826438291503) (lf 1153049058962571300) (lf 69826438291503) (lf 69826438291503)) (lf 3342675))) (node (node (node (lf 9961448981879698046982) (lf 117658348077086) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 15906218149) (lf 1112479277309526028) (lf 15906218149) (lf 15906218149)) (node (lf 16107962572) (lf 8707709956493916209164) (lf 16107962572) (lf 16107962572)) (lf 974951)) (node (node (lf 32437673631771) (lf 1026937273474383896) (lf 32437673631771) (lf 32437673631771)) (node (lf 417827) (lf 1062947929088426016) (lf 417827) (lf 417827)) (node (lf 1008928926708973726) (lf 5903651739295679725588) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 9445881518900173848766)) (node (node (lf 105014166282383) (lf 8265006130714777223212) (lf 105014166282383) (lf 105014166282383)) (node (lf 105016045559963) (lf 639588122027474956) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117024664621465828) (lf 1062977065743908890) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3178785)) (node (node (lf 6912548903) (lf 1117024663211278448) (lf 6912548903) (lf 6912548903)) (node (lf 12953575599) (lf 127555966402620) (lf 12953575599) (lf 12953575599)) (node (lf 1144046262788374702) (lf 9445804919216218685488) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3178861)))) (node (node (node (node (lf 2483200005) (lf 3539315) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289447) (lf 84671522562074) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691421857) (lf 1044913188270882828) (lf 106115691421857) (lf 106115691421857)) (lf 17248952557)) (node (node (lf 10182728842672787832836) (lf 125356405981236) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819243183) (lf 1071955127135223822) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553951382) (lf 8707529813608332689422) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980599019)) (node (node (lf 15944730714125) (lf 954868684588318748) (lf 15944730714125) (lf 15944730714125)) (node (lf 9002857885867424759972) (lf 1071946878650048548) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6913040483) (lf 6936768486617095995412) (lf 6913040483) (lf 6913040483)) (lf 116061638501487749844697152)) (node (node (lf 10625756950164884652056) (lf 1008922876441264174) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738221977629) (lf 1062927586512699406) (lf 35738221977629) (lf 35738221977629)) (node (lf 59930565189677) (lf 8707709967489032486944) (lf 59930565189677) (lf 59930565189677)) (lf 3473719))) (node (node (node (lf 10134610055) (lf 3441023) (lf 10134610055) (lf 10134610055)) (node (lf 12550791341) (lf 103363220791356) (lf 12550791341) (lf 12550791341)) (node (lf 9445602264933595480224) (lf 8191048000041778364428) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 2023635)) (node (node (lf 7822230220957683957892) (lf 15302557796) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416622125) (lf 738675009270349850) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967070875) (lf 8781370833098833657870) (lf 14967070875) (lf 14967070875)) (lf 141304224768189)) (node (node (lf 88521223397517) (lf 9372026939125384740892) (lf 88521223397517) (lf 88521223397517)) (node (lf 2023591) (lf 127555966754876) (lf 2023591) (lf 2023591)) (node (lf 128108474425509) (lf 8781713109969049321492) (lf 128108474425509) (lf 128108474425509)) (lf 9482770506746634698944)) (node (node (lf 1008911880453079192) (lf 9298185936127558189114) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 103916399599773) (lf 846761401468289050) (lf 103916399599773) (lf 103916399599773)) (node (lf 139104127590605) (lf 9445525689442251440164) (lf 139104127590605) (lf 139104127590605)) (lf 3227973))) (node (node (node (lf 1155085) (lf 117658213859356) (lf 1155085) (lf 1155085)) (node (lf 59927477755949) (lf 135805659054190) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925339) (lf 1044925282898968588) (lf 1925339) (lf 1925339)) (lf 16980582645)) (node (node (lf 88520954929289) (lf 138555109113976) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607919) (lf 738678307805233184) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825364418591) (lf 8707709957593427836942) (lf 69825364418591) (lf 69825364418591)) (lf 115457138711704186634616894)) (node (node (lf 18144022454287) (lf 1144030864859971624) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526441) (lf 129757942800492) (lf 12953526441) (lf 12953526441)) (node (lf 16040927463) (lf 1044931880908357658) (lf 16040927463) (lf 16040927463)) (lf 3326223)) (node (node (lf 95119098552453) (lf 9372081002112122585152) (lf 95119098552453) (lf 95119098552453)) (node (lf 9298010295745849426076) (lf 999889286357303332) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 110621361578709332299202606) (lf 8707709976285125509168) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3244381))) (node (node (node (lf 81605370723245044522893318) (lf 138549069316126) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 103915728511141) (lf 999897532962947084) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698586323) (lf 8707863078881247084556) (lf 14698586323) (lf 14698586323)) (lf 2023639)) (node (node (lf 87421711769747) (lf 8264852999531353325596) (lf 87421711769747) (lf 87421711769747)) (node (lf 1466531) (lf 1112519960582537248) (lf 1466531) (lf 1466531)) (node (lf 1843297) (lf 8781343814799604269076) (lf 1843297) (lf 1843297)) (lf 70927023841393)) (node (node (lf 105014032031887) (lf 9371810775139363586092) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325083) (lf 738667313829806092) (lf 12819325083) (lf 12819325083)) (node (lf 1117024664621465768) (lf 9445804907121590779930) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3260709)) (node (node (lf 15503532199) (lf 1144050659022061688) (lf 15503532199) (lf 15503532199)) (node (lf 12819325087) (lf 127558248104030) (lf 12819325087) (lf 12819325087)) (node (lf 70926084202605) (lf 9445732868219250393148) (lf 70926084202605) (lf 70926084202605)) (lf 3309933))))))
set_option maxRecDepth 524288 in
private def p29003 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d1c3a0476b905e1daa7a9c5971ea53a8e75187dc9f5314bc2c04f3788ba3cda7cfc4bf03023e7a6a3cd47189a047461e4d47826204946a3474d905e1d327d3cb4b169a0d0a7d2c46508e93e8e20b8fa18d6222da3f0c7e110161f027cfc10d1f3b003c0404f9b8276049c61f4f998d4e1bd27cbc6b90b553e5628d84789f2739cc1684f918a5e07ba7c7c2b106853e3628b84789efb0fe47be81909f1710fc42d438585fa0ffc1c24f89826604ec0938c369e33115422986b91e313e1e35c88b69da314547684f85917222bc38388b49f0714442684f8185fa0e127bfc2b50b2a09327bec32d08713dee20882d0848b09142304f7984ea3dde0e282509eeb165412747918f661e42790c47d0c9d3b761148edc9e333c642d54817902e18ba3f8c01103d91dd63f887748ff31fe44178f209ee7143c2674f71818a3b62784c1811e113cde39f8f370bed1d8641787609edf0ce421c4e87818a3a1a7b6c7510ef606927b5c0d9013d3da630784709ecf028c3b1c8210ec51da63b4882d0f793d960e281ee9ec7165c2304f618c4a11c27afc769105a1dda3bec7b30ef93d7620881a29eb710d41a186890e853d660b98f0693d314344f44f578a1a13327aac4bf021d3d4e0e582528d8b14643624f518dde13e27a7c02901ce08a402b4f4d8a363d2e30984789e93184c37385f69e8f197c3694f23805a3c8a7a2c1c504953d0e0e281e89e8314542384f3d827e3cf403647ab905e1eaa79fc50309a13cf622d810c9e77146c7684f398a2e11ca79bc29508120b4279ac00b02213cce28481a29e63117c1294f2f89fe11ca796c2751d193c5601681c51e293cae25f81129e5300dc0414f278ffa0eb43d6c80b0f591d563d987549e4b00440414f2384ea01ca3bdc80b0ef53c863c582d09e3f20bc3ee4f1d8b2a17da78dc00901013c663fe8e6709a13c5e2ca84609e2b09d40f44f13856a3c462ca8a0c9e1f04cc2684f0d806e0202785c59504a53c260488f07897e0432782c45b0cfe19ec27a4f03838a0052780c3330c96159277fc22900a51a1e343864e9dfb046476d808d1d7d1dbe405876e9df707141294ef982f213e2362c6e709f11afe35f86c50c9d3bde01e844c9deb09cc0e281ec9de70984778cee700c53bbe35c8269027616ac71680649ddb16ac775c7ff0fc510d6213843506853ba618082ff00293b9e71685aa9dcb0ad4041478f8fda1e3a771c09102de0432770c1ff08993b7e11a8edd81ca014a76dc059003204a40304ed980a2013c1b280ec9daf05d40bb83428fff1fb43ff45e58bca118276ac0cd093d3a7e33d84011d3d1bd633d86f48ba71a5433a86ff0ba61b72769c2fb015e0d6c1904ed18c2611da767c12518953b36196832903251f463e884588d2719e43494ecb905e1fe2728c6791ca13a8675083089d930da4728437185ea03dc1b84ec785ea0dc241dc7b5107320ec41c4ec59d421062761c4b902d203e2760cebb00c53afe07c8ebd9c5e1d2a75dc7550f661f123cac8290f291e8e41d87a29d7304945dc4eb78a7a193a2b9c6790ae61a322ddc6670b761b2a2bac67906ce197c2ba868c9d6b10142fa47998cd60c8a3a3c7470f310c2617983089d6719ec34e86f09d630bec1e483570cd60c82755ceab04291e1e40987868b7b16f43684eaf8f72209e41488269d5b199c3674eab8f0e204c415418f8f2620920c5c18b0672063a754c121186d3a9e0cf8ea58e9a3a8e417877899f7049467d48158cd61b3a3fac8130fe91d263a488150c5d3a863db8793906a1e4a74fc6a90de91e6e3a4879b06493a760988cf68cef191c1a145598cde0c8a28fc6770a3e156218fc2fb063d0c8e17d832287d70fac74dc69906df0bd41b74e998d3a1bca74bc591141b07141264953813e1d963e086d590161d9218ec2fb06391b4636a86330da115561a9834d12a5153e33f80c908fa127a221c67d040614ac2b240f38a9e18d42aa40eb81e60cb4075443f88860ca421f4a0b93aa282c3818a0c9d2b05cc749c09102193a4639583fb0de93a3e1b2823a9d1b00b47154e8b82923a26015806c9d0f0d840d580f0851f0a3c233802d00dd1fee3fd87bf90421efa742c33708753a0e33c83670d2539f673e83390ded12561af8365037d1236246863709293a063198645091539fe140806e9cfb19ec24f86450de139ee1b486929cf3081c29185649cef006c12c80631ceb0b3c739c74d105e1e2a738c0810106014402780d108060d940ff4e6f854617d2736c357087939ae2688e698ea2399e40587e09ccb16442304e6384fa1712730c62308ed1e063f6878086ef0ddc0b8810a9cbf182c2c585c49cbb0a6c03d4e5b835211ca72cc4bf08c1395e307847480c701640314e55801a393a729c61b0b89394632f868e80f7016c03d4e4f84de38aa726c2a10105392e008800d1c9308cc0284e4786ce08da722c051009e390e1b282389c830d842204e3f8c0216a271ec22500a138ee0088e398abe113271bc22d00a138d6231860b08e938ce3a58757905a1d5a718c0df068538be41687689c5b1ffc3f687529c5711940374e2988ba11ca056c0a7015a00520ffc67d03fe0d0a713c3c302b538961b081b101d9388e0ff85649c430d1c17981d3073a0c1a70fc0c9093d087e118821f068523be1a383890831075e0eb81df00290d461a3835111dd) (ReplayFast.packedGroup 6 0x40fe81f84e2a17f1ab42e450bd84b642f2819c467206542f62c290b5212542e613790b8a1770a940c2c185010142e6150806f0106117485bc0110499426e25e909aa16b1ffc3cf507f9cce3dca3a4c74920fd42ce287819ea163138c24b844aa15f0a6c03e481b807a113440d844aa12f009484b4e5d88da3972856c6b10a221352855c34d0ce542a629b9006a14f1f5c3ed46a98d52100437950a587fe0442851c8030d7542867338458a13f408c832909d8ebe1f9284dc59908c1426622484990c9d3dc67b8804ea12f09bc0375095896e3dca849c5371c7f161471f4e4d806e39327d5c2211f5542463aa8edaa11f1d44846c01d00c1422e234879ca113022440e50838032420c76d42a581020a94041508786b60c82842c7670fc90276009808903de0c0c04e50838e9e1d8c7b55039838a40e27c7c2ad1f1d0a9620182a4a047141481150818122044283fc8310d75076e0ed8014a0fb0ca40c6507b8886114283cc03f00820d0a7d6c37f022505fe0bf8fac9ebf12dc0af80f91ebe067a83bc37f0685402625b815f201203e283ac0e51f6d41ce044809ea0e304340448f6aa0df0594284906da0ca067c835c77b0eb541a60238342a0cb11ac8325067811a027a832c16500f1418e03c8e3300c13f2e0e28fca8b17162c72c506186b603c282fc5951cb14176126825103f6416e1fe82baa0b3140c266505788ce09f4039428988ce0a2403850558daa1d42829c25900c541462c182528a5b072c29640c18cca0302827c35f0471413605b86710171412e0bc8f0ca0930d6418f50478b1e16362c6864ea08b072c2a850438b1e1182820c2b504a540fe3e387e8a07b130c1c18110a07709c42e240c186ba1a3a05dc0c1001602ea81cc27703d940de12a8062a06b1304327503384fa01ba818c6c30c9d40be35685c09d6f1a7437c47f388021aa437c47cf8a863ada29dc53b0fe61f3a3fac7210d9d0c963fa8324a05b020401f8342a05711f424f50219f0218cc32186a32042171a814c52f0b89408630e9020a04f0a8474b5025896e03f2811c4b1099d38c60738e309ffb12c47fe50218aa2172280fc7c5203b1d54030501b8c3a15142e2501987fa3e0280bc6690d9d400e801900ea02b00b4140806a9fef00847fb5013807a013a808c0230a6e1112807c08d024203e21c2c6ab070940361a1900b8196033c00a50098ede1d6c03c50078d6218142d750058b3a134a801c7690889400632485529fff157c2244ffd8a02133a7fdc03d00293fe635886050b553fce0168ff2809b3edc0264ff78b523fd63fd84449fe709d40354ff18ece20027f7c26f00d53fb62af857a8ab7071c2ad4feb827a3a4a7f4c23301c201527f3c23305d91ede3d287b69fcb12c43e84fe3838600527f0c6e106de21063d488409fbf04dc00c80669fbb115c2684fdb801a09327ecc4bf0d893f5e06f821c9f9b00bc7e64fd5901a176a7e9c03d00a13f4625887c69f8712dc7ddc08d01f93c06014822500993bf625b879c9dbf108c7dd4ec38b2a3afe2af85f49cfb12e44094e7184c220d2477c0db01c60d0a2adc53f0ab614b2422c0431dc920d600e8062906705a436f882f800a01e22eec58505361772416c25505dd20a60218e389043015410ec21d045e0d0a40fc0430101207601e8fc2903700dc738481980ba3bf2409c0191d7d1f4e0138ede8dbf017476146838cf639f21b6c2f506d919ce33986828ceb19d436f46db8cea1b6a370c6750dc11b7633a86dc86e70bd41b940fd80ba03f207dc05d01f503e602e80f880fb016c03e430785e60c1a185c2f3061501de02d807680ff016c03f407980b601e23ddc3e511dd018602c806080cb0164032406780b2019a3d4c7bb0f511ece41487d28e8b20a43a247b18f661ec23b8c7b30ee11d9e3d987668ebf1ecc3af47c7905e1f1a3f9c8130fe5205e41a8816900720d441947a5906a1e923f6c7ed10891ebe3f687ae8f9b20843e647d990421f623e5c82d0f951e76416879c800f20b400347e7905a200a3ebc82d0fcd18be40f862e8fab207431747d3903218ba3e7c81b0c5d11ee3eb847a8f9b1f5423d47cb8fa611ea22cc7cd08b11f263e584588f8f1f2422c479f8f9e11623cec7c708b10c963cf83248e8b1e7419240078e8a001a764c6791d91174e1f885d29dab121476a4e998cf63a622b9c3670ae53a4633d8e908aab0d542aa4e7b8cf239ea73cc67d1cf11bc633d86f086a30d4c1a846f98cf61be2379c67b0de51a4633c86908d1b19e4346468b8cf21a2a37bc67b0ded026618080988d1f19e4347432185f60c82710c65d1c41388e33e8e228acb19f42b24e1f8cfe387a24fc67f093d19063208f008aeb1cb42ba4e9784ee3a5a405c0431c9920262ee84e50fd7202440587ea9d7f016408f808d1d7e019a71ec0291c793f3e1358a0c9f9b0d0c0718311016d3f2e13581ec9f9315743274fc786d6160c1284fc59d7611127e1c0291e053f060708027009d0a961528342901b1fb44064fbf84d607aa7dec6d90bb93eee2198fb69f731a8c1284fb7807200ec1a14fb58b0a17727d9c02500d9015e119805580aa002402b4fb18b2a0a8c1264faf8d7213420f9c22b068507ae0f9800d03d50ade02082b701053eb60be83428fbb1f74417877903453eae11a83428e830da43a047a1864a1eec3d04f478e7e)) (q (ReplayFast.packedGroup 6 0x455e2328fb2a0d301148345155a2ae45528afc9c3094e271a8aec6290b01456e09a81291b3d45660e281f0a2af10548ab47978a260692185c7970615455e2098d94a2ab367c20b8ddea29f046484651498086112a21ec3610879269619c832901e125ce131806692db11d42b6844c92d719a43654909880e1bda1d3ccc90a6e33b21d1c4ed0e52185c341439787460e9c1cb89a4873f0e7c1c68909071224321c6c39f071a0e4c4b640fd811a00648a480fc873f242c4b5839f12e545068a79140a2a7450c6365147816a451a061c0c7018600528a8cfb700290abe15782b30685453e1309142906738bc3ab846b106545360668014a297071401481eea2931dbc3a88066a28f19c41914feb9fd6319a8a2c26904ce36d28a1d1431bbe098c6dd514384ba09646e25141a23e31dc89fc25718c144ce62f853719091d1e3a3862e83bf077c11c511f84c2096c12f8c5aa157195c85548318f4620c2883c67d0cf617ca83fc45f08b601cc839c00d04a13fae1328c589dc701142264a03805e02da2f3c08f016d131e24f80d308990c660a091048293119462f81491b0e04c42f387511cce1d3c3df8753101a00742318dd316322c5422290230a6214d46e5831908a6115c25a84b30f6620fc28784d517c21ac42d0803d1bae113428a8557098e37541f8c5d90bb60fc433a46db84c218042d544c78b9a12d46e586b10b42131c6eb86db0dce184c501431988ca317c0a48d870262179c0ddd07f0ea105262f387511cce1d3c3b1874b1c5e119462f84631ba6052422981bb1aaa04947718d171fd603ec1b584cf09a61ab435886b91bae370c218814b07b60c3c18c84a70d2221927f5c15d08ca317c2318dd30bce1d3c3b187511cce05240dd8d551dc6345c0928453099e134c27f86b10d72375c6e18431029606f2771c12508a60074046913b0eb712a404f41bb8292114c2f387511cce1d3c3b1846518be00742318dd308b63b8c3ad8feb1a2e44ec26984ff0d621ae46eb8dc3086205040dd810d01ae41ca3adc16f0eb53b8e2328c5f08b604dc68b8feb1dc61d6e0b98cc908d6372a2f3c465220e317a0a4c46518be007402c84631ba6179c6e584b121f6345c3ad874b21fa018c0a491331aa91d6e2328c5f00b2118c6e985e71b9612c487d8d1708b61d5c717879d223e33243ad8feb1aaa04940b4913d905e03e23adcbe1004e1d6a88fc4631ba616146ea846518be3b8c88f8083010a00440ae816f1e1635541b580fa8bcf145c2328c5f17c200f4825844d08f233242f39107a1fe423487e91071a2d179e2fe85570a2e118c6e9846518be116c3a9874b101a44f427c86d70bce37542c285d8a27b38bc3ab815d02e601e46aa8005024a12dc07c513b826e43fc89cce69099d441e8838d54829304540a4908d18bd44d601e844aa267095413491051b85447e2c29109856a375287cc46500d91e26168878b0f121d343ab8063000201da58dc11904c2019258bc403080a13e23adc0cf21f20cdc194875b04723f4a3add01301ae033c87c840706521d6c0ae913319922c6c58b91091b0e05ec88f81ad034e396c6e58d5518be14040928860a21344d423c847509fe117423285f718be37542369108a26b18ac30b8dd71baa144423691091c9e317a884c131033e1de43bb874d0eae442403040cf819e031402750f9962e00f4027805106ca3b823adc15d2266332458d8b17052a100c89c90f9006200e401d8fb700ee08743ad80550ef644d289cc403052a05748998cc916362c5c6dc8e43001e00c401c803b1f6e01dc15d87590eb638d42ca874d0ef6374c89a805506b244e472d8c5f21fe09840328d17022a02da72dc4651cb601b289ccd870312064472c846518be44de00e90d4a26b2c6c58b80d71c6203946c38d17025a42ca721c04f1c860142899cb1b162e3c3401b80830806013c02890f91c8707ec72151319aaa44446c3512f9cce1352896c6d909c944ae1428070a253002c03651278eaa203a773cee700cd449625f817309ed448e7db8050a2431ac44f4511f82e23edc87c511d8d72134a807c4b7201d446e13e91198b22094288bc7e109a51ec63d887e4a22b1dc43f24ee3822a116c0928ee31aa9444e0b78080a22305bc786510f81ca443618780b6a20f045422d8091220e0442885c7530eba018c884c00100f1441e1bc813b1b85441622e845b06f2440e08891018026094287fc019026e018287ec125211943ee00e813700c21d2c3a787510f3a1efc7339005a00a111287cc04f00a2031410e45cb81220de408845c38b8611742e550f78bd243d610385648d430054774820106851a7e34f86a108c143ce004801103e10ae615c8177010943c601e8e38a1df16547e750ed8d363b1a875c3f51f0143a60218082a1cf1a5436e47238e4610142f58e98a1cb19ac3518f8106520ff474b831ea1c71c0c1f4841a8bcb179437950e18c36437e23184709e7f12c479f50dd80020182140c28100e5436e20386f8a1b31e743fb85aa9cff00b473f47978f0e1e5a852d0a51d25435e22f85c4a1ab04c403050d388b2434673384cc9d2b04f474a50cf8cf215e22c6c5cb0b8a1a7c2c650cd9ffa12c485047758eea05aa865c43705dd43267168062a18f41343274197832e0b42862c7570f11430e2b08342a18312fc0c850418b2a41027eacfd50f3d) (ReplayFast.packedGroup 6 0x7417c82f30f0243fa702c02f23512d9600e8fc521fd2cbe18a8fe311de280a3c0c1371ece1d3a3bfc1d5236229621d7c62908e907560ea8b2f075e09ac58f43af83aa2cbc1d781d5165e09bc545801b04aa0bdc179878103aa2cbc1378a8b003640da1d7c27116d907565b28275163e008c5b2827d16da09d458f825504f22d1c52c853705ee0bcc0ea86b90efe1eb417a82f3075e04548ab4b6594b22d9454547818ea61e0429b81d49b930bd4179813b0d720eba5b2c25505e62d9458f802904e609dc5a38b6d007a113400e91770ea61ebc6e48afb00a23f041168e2303ba45ac44e4dc985ea0bcc0978dc896cb006c17b82f300c61d4c3c081d50a6e2d946ffd18f16d9378e3978ec89b9310441d54da384b6424a1bbc14106ed2086410804f1fae0142410c03b007238c44104d6f84da0dd414f824a9a5f16441ba824e99c70a440374c7b8a0a12c489d4bfd800a1de43b0809e96972d2c7024b4d88c6188c23a4b4b97fa00f45fe8b4d00a22ff41168dc9242a31ec9178de3169634bc00c918f1c1245dc3a787bf20212d3690a8c7b169634bc91a8bfd005237247ef874f0f7e463c8088e0896972ff45a68b4b004e35bc67180371e1a3ca420191ea9adf2ff40138d6f1b4603848094d6fa42a31ec9178de317fa44dc3a58757007a43c43e98e0b08da0a6c03e815d02be35bc0488fa720ca37fa7d3cbfd007a112c226849d0ac23e9c25f8faca46b48bc6f1921518f62ff412a826104b238246e49233805208b40e2854503d948c60ad8856a45f485463d8bfd003a08cc01e8051231e00a40138e091b9234bc29b8267088a3aec7ef5215a42a2ff28bac02522e948b613e91b09cc3118c730522b81520052914c4630506164480d50bf848a0442833c583217d045e08b90669cdf16543088e6ea44f185c23a4e95897e3a52912c4b109a5488e2c8824ca44311ac832438582120e1290fc255049901e60b2846b0a0a12c403c521d805601ca90dc62908f148660d6804ea11712c4845521784b2019a836c16520d94856702896da42a119401e896ca42b00947e95213835610f2903c3ef0d360dbc42086dc831f481c0c790aa9e373c6c87c52118122042a7f1c0471fc5483e28d8476a1df03240764f89854643ba6a3cf891a8d483633880b5210d482e1aa8672832703440c94cf999f2049461552098ca619ca184c65b0611481e32b8306a40b19ac18f4151815e0542901c0c50311480611281eca3ff20e487351fd836e0bba8fdc4050ded47e638186758d2a19d28fbc11d235d45b600e916ca34312dc8d08ebd00c947d634d8674a3e70d6433781e106451a4633286908e8b00cc01a87448d230d7434851f18f5a1d428f7c6c70b8d1f263df87c8a3db05bc7ce8f3c819f100c0278051019e3dc407281fb068547ae02880cf1f5547a601380eca3cf116c23951e5840e0aea8f1c6eb02f613e28f0c48d11793a0e19c849e8fd7177c3f584e09cf739ec741805480f301e427151df8ebe1fba8eec3cb087d476e20986b50e3947660988064a3af00a4186822903d10d3e167834f05a1414e00d9052a3ab388c22651d386863e3c1ba824aa3a30de408545cb828a172a8e7c04300294736186822b03d1472e0a18e88a18b431416751c984f201c28e2c02d2389471e2328e8a851700b4145806ea38b0a2c03951c38086207c225815d092e138a8e0c35b063946fe06c819e9dbb00a476e51bd86fe092a8ddc0d7034946e622e82509fb709bc7ed51b7a09a122c05c47f180121fc2221c011088611328dac0291f9546ce0128e4e80f31fbc3af8078a3630094715417182e206e28d7c15f03461de43bb876b0eae01f403b8453235b001407c416d812a05b408651ab82663d728d4c31503d1469e1398a0ca34b051478451a38432070c0f451a1824a03e28cfce6900c9467614685912301466e2a485410c9d2026040808302ba0a5440451998352207a86bc45b21ad465e35c85851dcd46561ad80b501dd147e0fb851ea32700bc18a81ef00260bfc0e18fcca3230de4127518f8c3646362318474a17309dc7bb45898b0a162429d4fdb85423f6c037800901053f6e150845d1fb642e2810c26f08ce1644037800d049a094414f9020a317119c14880709cff119473f5189896e047407c5187826614142588faea163009413c8e2aa0cb12c43eb87570a0a41940b28031216146060e2837904a145de13080628f2f105c3cb51658f861ffc2d3481b9572459469a846b1942010c5da844d0896206c0418207002e00940148c331a3645dc8c084631a7e099c8c2c53723073f1403351819a6a11ac6508f0d01a2114c239847509fe127c32484cf0aca1f7c30d87bf202234fa8bfc0d1093d45f62a285c2a2f7159c73c5177826204946878cff22df05bc40f516588a6459469f916f22ee30cc8bd84ff0a2e14546878d4102621ac426887e50eaa44dc687517b976a00f4226847900a215b469d5177a2de45dc8bcc46508e545de28b8bb522eb00f4027844b01923b628b9c13122e3134480ed01d0fc945be69f916f004a2ed28b7d16f1a3600a45da516f9866005c8b6c2671d8240428b5c6490c6a124a244c4bf0932025c244516988c6145430f8470a2cf44e4033516588c6164423091650896139c8708d3aa2cb00f45da516382f2207a214c42904460bba8b0d13900c9))) (q (q (ReplayFast.packedGroup 6 0x11c34483430bf30aac37485f8a5b316042bf85230aa539be2af8e6ea5af14dc2d64077852a057403b52d5803a04dc7fb90051fbd4b4e0988f82a00b115c3a88e670e9e1efc8024f838d623e0a968c027019f00dc79480cf1e194b3e1168ef4a59b43c46de51938296464a965c22d005220740548052a59304640cf5089a112027a963c0371c6d4b162979158a23b12c488e5293811e4a4a961c1370d623b9a960c8010eaa45da95fc8010eaa414a0e3c1c700291d1e3a383069ceb39d48bb45899e262f6a2c3c5870b114af62cc824ca57705bc95a52b986ae0d0a71bc0291c6d4abe08c811f1a19400e25b9002a3db4abc8f652b788d245f22bcc64f0a8e15e295acf6706f2050422f810e9fab16147ea52b3a556445480752b19dd616ba957c00922254ab6040800f016e0d5c0dc52ab896e048426752a98d7e0f6a27dc67f0cf613ea509cfab1c620152272d0a709c91a1e17b8a128af30d0c0f986870af14a9e35c812709a14a960a08b1ea5470f8411f83da9dff00a40738efea54307ec11c529f8b0a422a94ec6b924cd497e06c925ea537097c35c90d88f1b1dec3c65299a25e1f0294bc1610972139294ac56308a14a4e048818c9e4f104c793529182ba03ea38ec4170db21c72947c36b07594a362c285aaa5171674266508182864202747ce8f016d4a260e28273061a07c22fdc6d70bf5280e0728a02a50f1ffc2d752858a6e361a941c3a1031d4a0604a8014a4ff0bec17f81eea4fb000c8c4527b85f60bfc31c864b0a9607ba93cc02701ba023c05c5277866e063293ac22904320d0a939c14502211e6e3cd8783042549c6062834294070c445014f7b84be3dea936c1c524d949be00a808f1f1d041e06e808f01a9032e0658106a4db09cc70250c384e63c4a3e9c7d3218611328c3c0290452461a935c01303d145661399158a4d3046c7ae4f9784be3e5a7cec1811f3a044a932c4b724c9499e0d28ea309a943662c2860121b13c9e12f86050d663c9c2d55265823a133a931c6b921a549760e2925c83e7086c0f95261812a044a92fc12b034949761bc82730495461e18881e8a20b1ffc2d642d3a4ba0b4a776d1870d723bb283fc2791e6b0de40a3910520fe3cd4039525d9d961e2a811c12d2045276636c89d8a07f12c4282903ea2fb01748be51a3897e468a92dc37907b9496629b825b0b51495e705881c820f0ffc083818ca4ab04cc28291871d463d723f3c7e70fed494e09781a2a4a3144420a81a285530aa404283f905d53a7609b81251d39076e0f381daa49f056c8d18156a49b00740929249249739a40334185807e0612924c4b7024a1342923c45b08be171a152c0410549491633e867f00861142921c13b026e341a6d0c13b1b41490623e848aa47f12dc2588bc08867387c3268e30846310cc11882eea077164481d523d826e342a91dc67d08a148e60989022a2fb12e43ce461d8c3a45f291bc4b902c203ea91ac30105fa0442919c1251a8540be2c1902ea42b16442e052138c3617028f8c06723e20eaa904c1c523d548063a88e671ff947f63eb84e0a3f302440a2802f062a02fa8fac4c3206947ae12890190499126e2c8849aa3c716442e451b788b646a622f85c8a2b300bc18a9158a347024408951a18cde0c7a8cbc6330c861542816ced72059460633f80d1068545ae1ec810107c1433e33e90cea08b16441288e3d20893ef62348fbca28f031407651458a5e1ab42e1510f862a07aa17bc0cd05ed43b61349196a013047480450038042400a7afc11d1ebd439602e8efca04304948d04397851e40821c6c397071903f608f80fc8bbb18042ee4eef80b23bba0c7c34d031d42e6232920e8a3314648f150938e1e482283bc261228940de013910ea0370a0c80d4fd9804211127ebc277246534be13d8d2e99c7119c6714fc587f2484a7e1c02923453eb61f491f89f4f0fbc8fa4f6784e6460276fc46500e10ef61de90e49dab0fbc8764eb582e63f62730c1211f8538f62c890b88a5b165c296459386b6451a2adc5930ab5382e33f8ed48ae719842b94dff91c222e438988e29b9310b41774b6d807a38f25aac0c503212d1e28b8e60965f12bc3c04afb87ee0aea56ac35708812ade30085da951716442e34a59845a0152271c4b109c5284e260849e921700f47e0482182ba044a3c0c4631cc91dfe09881bb837644da295c6b121a5126e1bc910102150be60178b2e85ef032424d91b685eb0a8c1754171804e3f04070813d10423b7c0b842f39d6a17ca178c0292401075602b8629046647f423c40078efe2a2c17c82f51c1642343a58e2f000e409456a40078efe2a2c00e805b05f20bdc705908d0e96001c0188a5908963bdc3a987af03aa284c17882f3156e009c0488015088614ac10187d3121605743c0813d15f605945aa84bf093a41dc08947818122284c17887811d262db422d845f0986130430d85c50a86193a485c77f1516007402d82f905ee382c846874b000e296401882f3156e009c048801508861d443bd87530f5e07547b38dff0f030bd43c0890b1b922d1a7b3c027027a2bec287819f01ae013a5a3c379168d382e7b38ab70efe2a2c52c80271c153d9e3bf81371515382e50982f1022a049409d813115aa2d1c57d809106ee03848878fb7009d382629185691c452c7e04891d08f03099c40e8b1e85e7) (ReplayFast.packedGroup 6 0x4ce29abcb6f16e20d0a67dc13b19f54d5657b8af906854d4e241849ea6a315641ec534f818a06329a6c113021a0edc1df82ee8afb19e433e86310c7a15f29a5c26d049919de31d8676a60f0d8407651bd86ca3b340dc4eb982623ae28add0c1022127a636886b513d13c0611287f103d63c0418193068447456c686812f1a55085e11182170685462614f91bc905f057c4179188a69304ec0988d9ea68f100c0de5345876e044a9a1c4b709a50c6618c932d0b894d0619e832b01d94cfe8788ce8a67b1a841028342a6770de40895339827634aa996c59126594cde09288329f733ee48f5533584e2171a2c6c2870b861b242c6503b8c4640ea999c131027632da998c36b2345492e00e813b24961ad479f503b88c640ea997c6b509a948be883922ea65b0de42e386c920894cae0928d4aa18f072c06290c6a65312fc2e5532781ba0132991c545221d435e86b84c10f9d4c7e35e864ea63b18fc245512d88da12e40b4912ca2a309ac1128029257246d40e281e9230e19bc2a5863d0c8614948f5824d01220a7c8a85075804e014483a8054a6370da407641ef81821a3c33081eea5f309ac14f82e8a45f0d0c15382ed07f617da153c2a7245d4bde28a8478a5ab19f433c857ea5730bec17f81e8a4c70604040522f85560d0a7e7c26d1f9d0aa621482a90685432617d92b8a00b0a8c7854fe98dce3c761518f1c9f9f172c22f91909f9b1cbc06049eb8dae3e14384870d119d05c60b889eb21d13aee17e82ff04a5386e09e92f693d70a840b846e982963f3217ac6b3251908c61508fce82e31cfc17a817104621ba430b84790a2e27ac5b4cfdf026e1d447338ffd1c2127ae605890b1a791ba611881710e7e007402c8e1b0b0a302c37485fd08f2145c708908b16da1ef430884448dd31cfc0b882311816386c17a8b6d263a184629b8dd684631cfc31484790a2e4c6c31484790a2e13fc0b8873f00b208c411392f925ba30445d18c05245e161423684b124c508c639f82f502e218a423c8517003a08c40ea80571fd208cc07381b3091a18444f589ef1a3a328c80886e91a8127be7ef8ebb1fb127ae29785370b42160468e8e51026e24ba308c01d0c224b546a090ed04da2d2a308c5371a3a04dc495423180b230446028be70b0a404484587bc82e305c47c481710c2e489c23c84ff04620bd499186b10292432480886110b5905c6118817113d617fc5b68c0893d70bd4118817116da1ac400e8c09264e16149618ee7024a2ec474a8bc282e308c417a873f0b3603cc98f847909fe145c358924d264e39ec99485ff200a2d9c5b48d79007a112c0b88683091a27bc38289eaa65308c417a86b1264216148029325a19216ba98fc23105ea17f498f8517264e4c842c2803d1f824014992532798124c3c5ff531fa63e4c842c2803d08e63f049919325a5aa34ea991c53702914c8635892f0a63f1ac460490c925194c762c290c90b51401629b8dd4846308c47c4862908f208c411392dd0a2e13fc17a92f9200908c631484790a2e1cfc118931ba44e4c6622e8ad98abe3ffc77185f305e6127c32286f4846318a423c851709fe4bec17a801d04621ac4926900503aa015c7f4823301be039c0db81ad03660bb414f829d047e043c56b858526312b5e56b8ad906854c6635885ff21da4b0c67d8ee6a00b1ac400e805926324c6c6018bfb08d612c409d90d3200a019a98dc01d0bfe43b49878bf4a62714dc7fb4231885a18a423c851709fe4bec17a826d0462075498c86b1249a4c4c1bc85cb02821e661ee879907ad4c4e5e3931317814c665d08b9b261f11a498753178d624a3298ac26d1f614c1627685f2a50f1f0436a80a4a10f4a1c3a9457d8aa615f218bc01126090bd6134826704aa0c5c17a9086a60b00340275087a44e3e240a442f585ea07547c48bdc85eb10b417a431784d2099c12a8317260a370c0e28bf7005208948da805503d203843379086a60b09a439f8b4b04aa18a40ea84790a2e2fec5cc931317e90c5e39f842d262a4c5c12a842d0e7e166c02c81c5260a35bc18b8c0918162e742c2846d0d62143498790d317fe12dc95a8bc2a62f099c6648dd70292375479c846d261e372a98ac26704aa1cfc31481d508f20bbc28b822717be2e545f28be7262711ac987445988b24c4673384d2889f00f4227530f8d62161402c85030962434a986c6450d954ba629f92e8a617199c36552e98aba14b296fc22724d946d611291b4862f00a411282f103d20bec18b92e90052089496f5309949e292c1a1530781ae0292982c217053a0b9a981c5850bfe169a980c013001a02fa97fc2fb05fa0f5a97ec45709994bee22d8474a5f309ac0ea52f781223f3297ac26b04a14bce2ff858525e518463e0845721a10bd630882f4a5e71acc09a8ee6a5e300747784311862241a2977c52f1de94a362ff928ca5db14bc7e552eb826a019a887c27f221d4b7621692dca5d318f42a552dfa3ae4b7a973c17302820de47aa50c9803a4322175c2a305d51cfe3158f948dd3161423684c88c4f1b5c39f44c980b21f0c3de87c50ffe1e743aa85ad0992019a2fcc6270abe1ba477185f9043d1ba631386e8a5cb47d408952b582e64ad2971c49d06854b862978444a5bf38c402652dd84fe0bba876c13b21d94b6e96c86670b010bae13682ea8dd3157c71c857f1dc6)) (q (ReplayFast.packedGroup 6 0x19f418b8e310806251a6aacef7040e19f401e844b20963c349d48175093e19243268e3100aa3eac15a85649a2f00748c14cc9803a317e80f844497c3431403d421185ba4a820b0c509237d0526096906e823f33246c3811f18be415c68b81491aaa050c8ab8be0829308446e58161023e317c01581491e0637546e98dc324aa393c6dc50578136332408f8c5f22ea2f82664c11f18be05242398be10fbb455c012803d0366013a08fc11f226e1f7208fc74b023e1f766c38be10422372c2588149121611cc68b84ff2275047e08f8cc90422372c3ee90649f8f43fc09b92008bdf02040428009040a23bc956902c823f047c5f045298bde081c294411f8422372c0a4811f211a1d4473384b11e5e133a08fcfc71a2e04a408f91309f8f393401b8f29004e390a7d9d2390262427c3f280011ec71d5486a437d89860df2711c13f1f65375e09c911c9633182c86f478ba49e3d522cec02b20ad08463c58c5f003a1f740a48211097e35549d1874b0eae38bc79c859d1b0e20bc66442118f16317c3ee81490422355458a858308c12c5600e8059096e2c52108c78b18be084474a8d870b96370c097908d0ea2399c0a4847309fe11849b385911ba52c563ce874b274508461088d170f16317c87f87511cce1dec3a78763026e00646eb81491e7211cc23a8b151dee361c24684ff0a2a18d406c81a509aa231434980a4962b345c3c58c5f21fe1d443bd874f0ec604dc00c81491e7211cc6c380eb09fe3dac06c884d2276067c044815302b60efc25788208423345c3c58c5f1bae0524108906717c212bc01e8f6323aa01423c2c5910b2e1532108c00d0012345c3c58c5f21fe1d2c717875500b2375c3ee8149162a2c645b28fc71aaa12fc83384b5096611847b185911ba614c429a88170f0a11342468e230a52222c44281f504c20842833cb650a5e43fc3a88e670eaa04dc02c87dd029243ec3e884d320ce374a7e3c4b71cc23f1c3e8478b82921e2c13c931c9d1305348e44dd5829e3a223c5d26f029201bc6e1878b1992375c6ea87dd1fb609f46dc8dd30b0a18047cb87ff25a6355402e84b70f3d4b4e0c08f9d250708fc042478b9bae37540a4878b1d9649bc037826f04fa36e46e9879b8b0a18047cb478b9bae37543ac92d3100a1e2c3ee8149162a2c64941807b006a00cc5f08025212e01bc6dc825504fa374c30085dd069e0b3c1f9879aa507375c6ea814925054c76937806ea5a71f740a4807d25070a6c6dc909717c149be0128be0a25705348955109830213e26ebcdd71b7205249134dd79bae361c0a48f389baf065415e81491da238d46eb8dd3082e1ac47c18c5f22121b4421f88b6a21342c45f04f8384c247643a987510ffe399c7fc845725a51f768848cc908d6372c0a487dd1e72361a3eec149221233242368dd5244e36e42358dcb1da2375c20b851120be16546aa815f023a1f748d78dd3052a182c86f84e90bed1f762298511082e1f747c15109a2123ca45f05109a4de372c2349108a4df05242cec81f08e613bc8a4453b8a42167434b853aa1df14bc13d85c29fbb10fc4444f0384fa46c45f04ac7828e4712501c0650ea61d443ff8e671fba16b248dc1c524dd245e10180148d271c4c941468b836e0d8487746358ad61a2c34986350656159248ac48d0122280c1cf839100523edc24680911e050e7e318931c8723193431c848a871b0494563438b873e0e341c889150716245a1c8c39d0722246a9d9c02f062a07c2063c0c5018e02029d8cc2d024230f29d7c6fd116d4eb64f588d2a7571ac477853a98106100c040523da74e48f462853a7825a04c461753a58d360dba274c4e908c14a0601481ed06b249d47db9280a747049403053a188ca11da066c485019a0262140c02d05014e7e331868ea73b1b2c1ec539b808611329ccc2fd060205bc09e810aa72712fc17e830127254e5e14182270a8a07aa9cac14d2315473e17f8301239d4e46199833127214e3e14a829b271d4e4e0b98112a723164415d8ebaa71f0bfc17e8f0b16dd1e563ca883ea71b012c024801492430bf417d8921122d4e2e12a9118a71309ec88cc2ff05fa44627bcc06f08ba3de29c3c33306620bfc17e824b04a2165415d489b85fa0bec44d88a1072a22da88dc2ff05fa446a9c2c45709a53cae17e8301159e3cac5a85383804a3fea802c2ff05fa4012860c331066a0bf4180810b218248d24b8c59b0c9618e417d81cd060a099429b855312e109c617f82fd04e244629c0c26b26c14dfe14a8f0aa6c308949b04ffb85fe0c047fd537d85fe0c040138ffa9f3b12fc7ce4ea19d421eea490c921072a246a9aec0b906b602fa1e9c287044e151430e83d303d549ce9ae8c5c86fb02441be9272a6cf04cc9b3537b84d20bd2294c5290ac90c4e189854703d54de673484d4a647089c99153778302021a848c6b10a22135484887e4a6eb0de41ec4f2586f23c94125537386d6044a443c8872382213a9b8c18123454dbe0489272a6db12dc08e8f82a6071ac49814f35850a3cd29b5c37902b54da609c93678d7213529b2c51518ad25ce09b92011fbd1fbe00d89728ee31dc43f74ab5a1ca1f6a4c6c0d10439253e4b7894f03a22632558cab515620d0a9b1ca6f14da0d0a9b0c02925714d7e9a6815b02194d7636c8c64a6b731d408d8c50a6b304c49195339826e) (ReplayFast.packedGroup 6 0x37f41cb8e5685130a244d48dfb1393008c6d185371fe9271613a91b09367105c5a5497b9bf225ec6fd89a98c36269e1cb847492f725ec1cb828904c2269c6cd85f11696395c3028dfd0b0a4bc24d3c97b07e11b6e2c286da92f737e41cb897b1b3617c42aa8dfb1337186c23a497b832a25ec5a5851d0d6243846fd497b872e20fe3128474872f37e4144846518e6118c6fd839707e2366c2f88b4b0da2181428688db08de23421f8c131226e143c9bc43978512119463984631bf609845fa8b3b167a1ac435786b7169617c46cd8131226e143c8b08d170ea6114c22b84b30a62168440690f11dee1ecc6fe8557107e0fc2144cddb12f60a246e08b6d17e90a261448d9b072e31cc4ccc13112fb099c00d9184872f119484b8bf4851325f463989991bf60a2409f8396933325f4639899919b6016c73f8dc108ca40443de826f1caa01c47d8813f1bfa359c23685851df926664be8fdb18e5263613385ff0b0a4eaa4bec17112f72d346fd49479dca165415a801108c202141c28f0a91e311b485747b98bd245ea3dac0d102251e662248ee3205507660ec90488be318947ca45558d621ae45a54433886615544e587151401155637f870b139110ce4fc89c50e0627ea20dc2731eed0fa6134825d1be90f4609b91391fbd0e2e786803724310e0609b8e6b1fbd0dbe00d806286a309b4177431d8016003c02841b9a0ee450a0d7c011001a01420c9c50d1305056601e8ef70896081c6aa81af08f217a40c982dd0ada0aec0dc83f702b1064e77b81af08f217a40c982551aaa081c01e844b08ba014402a800d0372075415d81df87fa09420dcc5e9040e19f422d90f70c8219247188b171c3d06be0c98d551dee081c33e803d0896242c231851b0a2e11bc0ef804f005206e40da83f7035d06e677b803d0896146c28b898d08ca118c485867d040e064c23781df009e00a402a8d5502b225f473d81b9091a0c741a889f70e16271a1a8c48d13fd0c7618e87090e3227ea18ec9cb0e0a27120dcc11f1912099c70c4159807a013c014819304aa0ce4194840307fa05640dc41df84aa039c0d9868b0866387c20283fd0c6e191434786cb07ba0c841c58b4b035337fc0d48a0b1332266a0d4c7050e161bfc4ed41939dee00f42258463032638dc0148f4f009e014477480df1dc20fdc201840507fa06a428d81b30a2e11bc73d8e0b1c3e075c00a86370c8a076436583e1071622545a5897b128d06a622d847909f243dc3248e1e8327355477b8207032606a402a82d503be11e41c085e908060aea0efc19308ca118c0d4805505aa0a4c6aa8ef7040e00f4225890b08b6146c28b846f03be107c0da81af835e1e620efc49500aa0b541498387047e00f4027800b091a081c0ca831d07aa0f441f4832907c6101415981df1c1215bc2f883510f72155420d87b50f4623c49d2836f0d322842478c48d13751ee64cc88f108361ee43da88270f4642ac33993a50caa26a24ccc7190e12269a2f8c5f1091a12ac47945f1891a271a1f4c055091a081c15d897d0b9a17c473d8239068a0fa44cc89d513ba26cc4ed86ff240d26664e5899913371c1437e89d687d312344cd83e911e21c644d3c713141d23c647883e508361ed43d1836f0d322802478c4ab11e10fa61f487090836481c3da883921ce22aa4cdce7b133215562aa88e0933334f45b48c888aab1c2c505431d837204448de82d9880646020d4c1931aaa3bdc103867d007a112c485846308ca037c07381a905b2146c28b868b0866387c1fe86370c8a0c8c36583db053e0a4a16cc20708f217a416c82bb07ee4d1a0d4c20708c6119422d8195034e06cc7128479070217a416c82bb05260f8c20283fd070e0f4427c8e1f0c9243dc2b581a9091a457c46285550e12106c3dc87b5104e1e8c85593a5134d0c5e37e8707139d06a624688c8832700f477b845d032606a419c832907ee100c1fe815903660e04839805082b300f4225890b08c6119422d804f037e002c28d85170226127c0ac86370c8a0c8c9ce41a98326355477b8207062e06a40d3847900aa0b742f482ba862f064c6aa890b091a3bdc18e80550702146c4be8e7b062d26362f8868292fb081c119855f0575125619a864d093d0e0623c84950ada084218ecef7040e19f401e844b1216119422d80df03663894718843308f213e417d82fd27261c8c1ec81588327355477b82070cfa00f4225890b08ba0e040c9815d063a1e6471882fd05fe09423ccc03d00aa06e416d835f057638e411c431d891a118c19483f7080a0ff43cc831d037a06e41c5851b0a2e11bc70f8b4b0da218dc3478947131625ee382870b12f9251e4bd89990e06266a1c0c45b0702100c1fe810e8703116c91a816d1216123477b82070cfa0d0c718805506ce0c5e47684ab130d064e6aa890b091a3bdc01e844b08ba0e044c683170bd211e428b87990326251a3ccc329083e0ff43cc43179dee081c15d833106ea0c5c128498d9dee081c33e803d0896075421692ff1b0e110c6b78e3100aa26340dc4d878c2e0aac23c8e310a2e064c0dc43819aaa242c2468ef708ba0e040ea820708ba0a8c22185650c8647aa1c0cef7040e19f401e938707020fdc15d8e311c72413c02a43819dee4e1c103867d007a0c5c8f5825107020aec7188e3900aa06e40e082390a2e3b3218bcef7040e)))) (q (q (q (ReplayFast.packedGroup 6 0x23fc47e84d91205078e0ee80e1015202cc1fa8a411fc643220eec35b064218c417d83f50c66078c0ee912301dd18ce1fa835b064218cc31890eb0cde071417d928101dd319e35c8139125d2fa605980a91fc50bc61ad832101d219bc17841db83b646820fec0b3245507e60fe81f888a343d4228419397d236d46c78dcb18ce145c79c8ddd08c600f448585f11c6e12345a5829318ee064a633cddd1b96319c68f918f0445372e4b68ddc9b6b2fa46e98223007a372c2328c67026236d26e5cdcb051200f42258ef71ba6088c23984750a2a139c2fe8b4b08c21ac42c185e30c5a25b42b68e3718ce3f4c63b8131002e3b9a6e9c463133637726e5c4d717d2372c23184650446347c6334dcb89ae065423984750a3a18946ee4dc59ec61f926e1c0d911cd282e01e844b093a272c5054dc18a1a1ac49244bfd8d623cfa0b0c16520de2ff40b04dbf8c3e088a6dcc59104ee38f40e285c50b8e15242a08fb90d46193c26084609a3f0a2400e80591a3e363c86a8ddd0e9643c494f8de09a3f00f44858d1f026e36d64be8db51c6e37726cfc02500dd217e0b288f08cab0a8c7ba447d90ca11f432a886288fb219423e8db883f307e400a447d8cde219442e8d9f0942217c23e848e9b7342ac42c46558caa19ca6cfc0b5095621326cdc2751ef1366628a8f4a8d4b1a943784d87862a3f0a66fc61919bd35be0fd82ba9ad70f3c3684d65a1462092694c591049d337e66f90470d86150c2e14cdf8b8a171c2a1853d263d336635591ea97e700ac72746438c92190c2624b3b8c561b7a59cd3110ff92cde9428da8966b1cdc28e4b33868e3a82223ce0b088e005236fc515274118460a78d6a8b5f0cdc194823681fb2fcc36f80fd09fe45e207ec6df22ae46c408a825501fa37d48c78df081fb03f469486df08ca472c6b284b708ea17f46ea8b4b0d723c6426887e30fb61ffc87285af0b0a37dc796860f0c21204e0a18f228dbf31c440986df1bd603f46948b3516722ccc3a88e6717e6242c01e844b1be2366424e8a0b1ee612dc4e58d64966731c484688138dbe37ac07e8d29026236640928e951ac91f2e235813116751b7e26b86df1b3214745f980fd1a522cd459c876f22f233647d98c708dbf03f436f8d288edf242c968474781220ddc17c46df92162fca1a6c15d267503f6010834d1bd603f46388bf3004a455c08a87470fba05346b28b4b011a1b7c3b68e2f0ec61f6c051911d060a37d41478dbe8dbf023480786df02ba3c3466c474797e603f4638809b22e90d361a68401013645d45f9440188ca3ce21a6cc7101fb017c1a6840101fa3ce2200cdeb1f8e31c21f3cfbb222a4aaa1a6cc711b3204a401080d90a1e2fcc01e844b092e43fc3a787510ec61f643bd8e67014a12b40cf81a509aa0d341f383a119bd0fa62c89208872b004c08940fd826e03f46b2840117e503f62318df50a2e04dc22e8b37166612dc07e83e904ce2d2c6df841b06d63eec3b7875121fd03f604684b7026e006422d8fdf1a2e03f4409874b0e9e1d4429a85370a6205743b18e6709ee027c05184d3092e0e541a586af0f961d1a200c517166a2ce40b984bf09f23ce42318df51ade345c29b8df11b7e38dc7a7800f1f6e10040894d6f9bea0fa41338b4b256a36fa240c48108fe04426b5c46705224872418c6990d7620c4763469383a21a4a16cc1fb05b11cd639a86349acf0bec1ac83429aab101475b4d2b87da3a6a66fc4191d5e42aa66dc32b067a03c263bc223223e06e46334c73807a014a5fcc537023d0c5e384831696d3183c7f6449b84f6126a214c27f0851177623685dc968b11949134b4381224292189c22b06252cf60e292f4820f00e408346638cc6490230ec2830c39221e1aa9092901311a440442f982960be23f5c4690fd50276005809c91071a9423047dd827e43e23e9c50f22c1088e5b48b4516861f746cf8bf91c0200f4225896d18ee1f4c66f92d1258e3c349d48d2b04463714149914301a23eac06c88831a2e074444347d397f238044b68c77003a3bdc2af8e07007a112c3ee8d9f16d2377c236829b167a116c89b8fb30e961d3c14487571c5e1d8c24e807d105e05743e98d6a967b31cc23a47d38fa62cf2639c7dd1b3e2da45fc8e0112da31dc3128b4b22aa144c6398027005234ac111914301b23db47ef4c739c022fe477b856d1fa51f765fc8c7319be2da46ef87dd02b2380448590f1091a381c14d8896922b024485289148fbb38042398b691bbe31cc66f8e571c0e0a6c79c82890be22d2c36c87dd00aa038424688c923f6225a3eecb691bbe31cc66f8e571c0e0a6c2f88b4b0c0608341168dc51cee1f7463b4c73968a2d0c7008bf91e523c340ac817702ea11cc7d581ad00a92da65fc803d08962da42328e010c523924119921b004e015434582ed02b231dc99c8bf5891a056c42e4b6988ea18a47004b3d98ee4d246cf8d2b02b641c23e9c03d168a2d0c4e587d29677419403c874b21b92c5e28b93a0857311ac02d879c856f0adc15c902c941f14541444a0b807a1f4a4ebc7d72385275623690e50e96435400080032011272e0c1837f234526a60968f6a934f00f471b497b9f7217221cbc585216a38fa144cdf912f631cc1cb82891b8200b44d3860f0c3618946fe8dfb16961ac42398e8d00da13fc12a8115251a44bc3fe42898512) (ReplayFast.packedGroup 6 0x137c721808290fb3934220833b019d21de05783c707920a02348c6650cf202bc1ad82fb0d221a3c218842101da03c4864822120e9109e21389288a5b14b40e482050495215648880f7219118ce9b7837d206914b60e4801489bf16040ff8576886b19f477b431f87ee093a10cc1b720c1070e10c81c281ef13ec07b41dd8c662d3a0e7c2fb06b602bc1e483b3078e0f1421a8911063e07748db85c301da184418a936f0c46186c11c811f039e136626c8c410262352226ec35b016a03b221cc169256507768db81b70356107c7188431021e077407b431f886a244405783c9078a46dc1e383b320c206dc0d5841f0862043c0ee90c901ef19e433f831f15922d6c07b843889b711041fb8d2e886b02bc1e483c5086a170c1d982df1a510a9619f82a489b304740928c50884b0104212428185022172265c125024230d207bc4cb09b203dc430871110cd136645587111149132e43c871110fd10e643288a901ee21f20e7c85510c6073c42b4435815e0f241e285c306b60cdc07483ec884b0cdc19f837087db118c239439b8a1a140464143718d42020a0eec437235213e20d8c13721fe415405240e9836e1ce422040af86b602bc074920517d23ac20a8c3ed06e103a690688c706b603a40578337087206dc90688bd099603a4057835b066e10e40d88150838f10dc23b4151a41a2172057c1dd015e054490681c710b90b6e43388690dfa21920a8c1b102a108262328072815f071c074920d015e10fc0d8885c815f077417d82db067610d4057915705f60b6c19d843520c102be057815483bb0b6c1fc81dd06b6082422f810f036202bc0764209884a07741cd80af04110e6e21281dd05b60fe490882099df647020e3c2db07f210940ee8115038e484408791c108be3bea0e3c0e9038e06dc21f87391f4a351a0e3c11505b60fe40ee81c7041248441cd8d46884f278c26589ec873704540e3835b22ae03c2104c677038f045416d83f9084a077410481c70216043c0098f30838f47040e3802d1b350a0614088c68643064c09d8127187508260ee891105b60fe4213920d064210dc10484cb118e1a7c40a42098182229446788d309f212f440a88d10736082221bc45b09f10c8608a9211086e471c1904437917a21d426e88c8863f137c18f888109b221da190cf9b05110c7e26d84dd11990b6e07481dd241a0d6c21c90c9035606c4318831f064202cc90882da884b03a40ee920d06b60fdc21c90c9035606c4318832101660fdc86486310642484418f82db9b360b6c42e442383560fe40c6438d87ee081486442f1835624ca174c04725290b8621e870f0dfa24fa0e1c1c303d90b6e16d813b07190b6e19f833b26c6049c53e41c7838e04dc67d41c78a5a4ec2074c35b038e077407482e305be3d1418f421d835e092a0e3c0e9043a02cc17180af00d648340ee81c705b631d4170862b1f890b869088d69024a217216dc62901d1071e07486310cd6087405982e3015e01ac90680a903ba0d6c17d81c711fe432416d921103560a9449942db81d219ac10e81dd015e483405982e305be01ac0e38d47036e38a4127421d85be0b8c0ee8f452381071e487891d073224ba074c479038e19bc90680e9238202cc05786650c62077417d821d0b020b8410f806b11fe217210ec0e9238202bc0598fef01d206dc90691c1015e02a40ee835b01e239344999211127221720f2c21d20e903a60e3866f06b60c6c23c81b701d1071e1ad831f03ba38f41ad831f084a0c8421b80c103ca077476981ab2422405421180a901661b4417482d705b6071c8648acb150a049417841c7838608140f681c70a950ba61ad831f03ba24f20f2c2270b0215fc0f2890305d1137e46988cb09be21e249ec26b1e8924e649c935b188124e649c8d69025e352249cc1230232367249ac6790cf61cea227c5450b0110f649e89410e0a2512212c42506b6113c21e92f9063d113e21e83f703ba0d6c18f82e11e8910961ad831f084a0894078442586b6109433f867d089e03c2212c35b05f61094190907520c124ce1fc8900922319ec1fd90c892070fdc33e820721912406101818891ff0fe421192111a8d19de1ad80ec8a5b14b409c8127184914b609a8cfa84131bf45a54203a2b6042a0fec203041107761fa81dd23820d6c18f8631219207241ad82fb20d207f2104c20903f90a8602080828503132c45e41dd87ea0774140835b241a10e4150901503c62172178ca8516c6240c5a0428186b60fd40ee8439038a09ac17882a105020bec0fe8fb71d0d0a861ad8ed3015e19bc074d1b501d10a06140835b07ea077421c81c504d60a7417892bd0a5a43aa140c35b07ea077421c843d038a035c86486770c6243ac1908ed31d2609ac059845b08be12fc50681fd05020b7c15082db00623f2c29781e308ee13fc399924711fe24445398a7d14d62a240b286b912012446488906d15f2240c5754911953a2a64481c2690d72244247fc1e305122a045a982690d72280a0f1c1e314e604cc53e41e3826204ec57541dd83c606ac0ee80e1015202cc1ad83f511fe432433b90eb1e7a285a47fcbe903b923f60938b828a5b0cfc18d82fb1d261aac26088ff03fa193c0f282090a59078e90681b111fa078a47fc45f03fa081450648fd82762172319c63311fa24cc26f893891fb137426d89348c67)) (q (ReplayFast.packedGroup 6 0xc9c199823b066e3bda057c1e7066e191c31c8331064e189430d823701662cc45ba839308761b340578b48872709cc9c3438d88261acc4ce40b383ce0cdc11b822d146e17f40f383370ae2189430d823705f611348798031041a0d5419886470c720c9c139843b0d9a02ca1aac29b08da2f8211bc333064e3bdc11b43378ada190218fd31316090bc66d18a9485cb368c53a42cf805249fa163c537160908763598921136a0e4c4d641e78c1e054430781e70c2e2ca20f3c60f03ce182c30991b104f218e432386cd057a0c9c198843b16d602bc59f41e78c1e185c0f38b28843317a478541e78bfa183c305861303ce2d7c10e820d04322dac5418e710ea61ffc854811e843b2d7c541821d0ea639c210ec2ff05fa1e3c9bf82ce843300a493d41fda71e105c3c4815d02be059479541e78c1e05420f0c6470c720cc419382fd05f60e1c359843b0d9a07764e989b1071226fa0a8c33302170cc41938335261103be016927e81672a8c54b80af8826226a035c06b06b603c40578431083e06ac0358151078a0f1c1d983c906b603bc05980a9242214b442a40f7970204dc5d5406b815e01ac0a881dd086203841ad855903ce47cc20f81ab078e0ecc1e482fb00a20c7401d8fb70216244407b41dd815e0d6c0f080af03ba108421781510d2201ac33783c507660f241ad82fb03fa004401d80371f6e244431e873b0aa2183415d824a83fb01ac1ad8559015202cc00a85270cde1544035835b0ab202a4059801502a202bc0ee8691078a0ecc1e481fd0e7614b448841fd8ae206ba0fcc01d1d8211120eec35b015e07740f0c31501d907760f081af06b602bc1d981dd078a07d412541dd86b601ac2ac80a9016607840a886910cde02bc1e283b305f607e420e81dd0afe4b548648fb7122d077605783b3078e0d6c035855901520f14337869102a207840fc8e4d05e210742ac82fb03ba0cfc0f241dd8cde0f141e383b307922444864867f09f60d540ee41f9888207e43c2831e83f315fc29190df0aa50786035835b03c2086423c815182a201ac0fe91f3015202cc0f0866f015e07e42a9863d0a4e43249c6841d0b5d054623180af07920f140db835b00d605440fe81e115160866172857108820cdc11c41fd86b606dc0a881fd03ea02bc1e283b3043a08620fec35b036e03b405783150b2605440db806b0cde0f141d983c906b60d540fe844107ee0b1c291855300d60d6c0a881b7015e0f241d983c50cde164c18a835503fa136a1aac63d25aa10941aa854c83fb02bc054835b083a02cc864838d03fa0b1e2c981b70d2201ac05783c507660f241ad857f01da19bc18a82c706aa3d4c2a64355a48e4dbc26c42c78c2203ca10ac6ff128507d61fb82df088105460db84dd0d2202bc1e283b30df610bc39c872b0b260544211843503ea19f410a894d1316261c4ba8985110e0fbc2e891ff104508561e283b307920e1c2d182c715c62cb4338812d248e2b049b78aac83eb10d42c9842302a21cac0578421085e1bec0db84dd0d220f141d98387219207d410a85a3058e19c424789551376221c1aa8eaa891f1a5432989ff091e3b544f987a5120620f42e989a28d2b1a6435d8831106e0fbc41389ff110e257a338c11d024a04846258d950c223412163c2c70582257c4aa89511206481c2e88958842b25344c5898712ea221c1aa86950ca60fbc411882b104a20e43c388030dba085430086ba886b06dc1ad80f106b602bc21082fb03fe06dc26e88c1015e0f1c1e2806b23e602a405984210b26108c0a8872b0df606dc26e869107660e1c21a81f9219110d643b867f086a232424789b7094226ea247c3ef0ba23b5442090e6886b04740928a728847054439580af08421bec0db84dd07660f241c3835b05f626f4500842312ba07fc4fa85d1240d108e0578387079206dc26e86fb0b260ecc4de872b140210d43c1869113fa0f144c4815108420b1c1aa821503ea07dc864867d13e905462c9872b0e721bec0db84dd0d2202bc1d9838713ee123c41187a3107227ec4dc869b1daa3e9c0a880f509ae108c4a4448f8e561ce405784210df606dc26e83b3070e0d6c17d848f0ce2256c0fd90c90cfe12844f0467192b626844fd89b903fe27c42eb9206891f02bc1e481b709ba1ce4247865313f1164e05783c7036e137442e448f8df6482a21ac69b0f4620e40a88ed51f4e252c07a84d7084510963088552871b0fdc1c686a0839f00849438fd8816b3a74466406b80d602d48ca41c398e21ac463640b5815e0f140358593016a19c41ad82fb038603b420f8e310c7e123a0e1c029038501ae46580b3015e0f141e3806b062a10d40e783c9117e10944558c530a6e3122212c35b015e0ecc1e383c5039e10d44658315016601ac45f88cf05f602a4212885d023a310c29b8c38919f2a2429b8a76884b4844178842502fd232e1ad88cb01d923364668ea9184d2336096811d1849232e05783c7079222ae0db82809153048461d4877804a01aa26fc131265506c600c81b0886b0d6c43b81b701e202bc1e383c5111621dc0db81cf086a137c42e8677826204dc68282611a19137e05783c7078a222c43b81b70d22073c1d9835b05f602cc054831509be0bc4908885d02624d64133932a886b06dc05782fb083a19dc21a81e490fb04dc4be44df9c9a00dc43e84210e72) (ReplayFast.packedGroup 6 0xbc08a908d0e9e1efc1674151816605420bcc0b305aa01a2085c0690c9618e42cd810b04d6154a085c0b30666042c034826b02f10b560b88a14859f02cc8088a3083cf161423687d082f301a400b847508ba05e400b847508ba166c05980690c8e18e417f82fd05f62da416786d304a60b5c0f38a310a6e2354453889f1162235c2ff865b07122ccc5b28a7a83cf079c29b8b20859f09b403441dd844e07aa059c1dd0b9a02cc163c6411ded02ce163806904e202ca163d38100d102ce31c8069002e0c9c19a823325b207f423c80550166146c8f441fd84663f4a0eec1dd00d20ccc1988327066a2d349ab90f116bd07760ee80171f1a01a45b6806903ba192c31c859b0aa607f40f08a8315e208de4cc811e83fb005c31c8327046611e48ae85150d1d079e80286470c72166c3698b490d72235a0f0c0171f49077601e8495089505e616a8eba81df145c23b40af8dce3d1a034ca3700d22c14180881c80d302bc51b8ef70c8201a48c78b2a80d328dc9c18a7900d2095429b937d13de2aaa057ca3721e22ca2034c2fd05fe094422e8475002f005c03480ef165202bc5958179160a099c1328a79032611940ee417980d203bc594801704aa0bec0bc81eb045a28da0bcc06901de2ca400b825505fe0bec2b881e9005228da077c01704aa44640bc80ef002e095417f82fd03c2096c12f8a75023e2c24128845d03bb01a400b82550c8e18e4198832705fa0bec31281dc83c305e40778069002e0954323863906620c9c17e82fb16be2c74543862508ca095c11181dd80e20534365844107b105e6077801704c209649c58b1c81df005c12a911902f2005c077826114a503be0bc80ef002e095417f82fb03c215c40ee81f083c305e400b825505fe0bec0f481dd805a2852077c069002e09541998327047603ba0bcc01704aa00a495c822d015e2d7c1308a83002e09548d88150815f4e2c00b4069802e18a431180af00d22a0c1338b5e80d318a4311801704aa0bfc17e806902f22c72034c62b0c46191c31c86cb0c4618a400b825505fe0bf4034817982f203be325863905f6152c0f54069815e005c12a82ff05fa0bec03483d905be092a057c6291cfe047c057862b0c4618a400b82550c8e18e417f82fd05f6099459f824b05be4e72057c6290c462d7a034c06904ce09a4584406994ea099453d401780d2005c0f3864b0c8e18e41988327015e18a4311862b0c821bcc34680ef26c215345af8b6b17f2264c4cb89950bae1c244b382df12f103be00b86290c462d7c00b86390c56188c32380ef04da1b32077c0170c5203bc1368b3e81df005c31186290c72192c077854d05c618ac17e82fb16d6047c359853703b905e616e824a81df09ac00b40af802e18a40a8406983ce005c3148b66802f079c00b861b0c824e6c057401780d205e454380af002e294c1998331064e0cd478680372222412c0ae8acf16a239f47e08ab0802f03bc0348179150e0cc419a8333064e4d5405785fd239e005c0f0862516e6105c03187530f1e0b4414a8f2914a5078605781e703c105e605781e702f218940f0c641273505e607780af03ce17f4316817903c207f45ba8b01046e1d4c8ec42378b0a1ffc53192c724b22c8a0fecf8315fa07f43e18a29258e404456e41fd8b0a0c9c198844105fa0bec3ff86db26f61ab457383d904e6496456e41e1815e07840fe8a63043b3ca40ac847283fb07f405741e1815e07840fec517092a45220f0c0af02f2079c19886470de618e40f0847308b63be43658b570d62140c46841e18bfa1614990417983ce0cc432386f300d203bc05785fd151a2a3c2c281e1052a07f410e817914fe3ef44028ecb1ff105e60bc843708e508762c2851714fe3ef43f3931683fb01a419880ef064e11045388a8f082e191c31c86cb1f41078603480af1e522852034c46500d209e46ea86390c9a124c4454069815e078479680691c5600ac51e8a53146225c450e4069815e07840348a5301de02bc0f08a3d0c720c9c323833105fa0bec0a886250d9a10ec5318413043901a60578069239d078601b80251dd103be0f3864b0c7207f40778a7908ca28dc6cf911b04ea09e45958b29160a154c59386250a6e078407e41fd966216140fe40ef8bfa03bc11b85a903f908de00e8ff481df03bc0fecb2b0c362ca2077c0af165228dc96382c6815f02bc51b81e7015e03bc2fe8b2b16621614180881d26fa0c7c55540ef83ce4e42057c36f015e079c32085670c3603bc54f8a9b14324e0c1678a69152a4afc17840ef83ce0ccc320861b0c4a159c2ab80af06620aec2fe832705fe0cd417e80ef270600f4167844b046e2dcc54381fd26aa094c22e8f39092908de0f385fd05fe0bf411b8a8d164239c429b87530ffe41442d44237853611b42c285db100a1d347658e7105c903be0f386410c3618942b38557015e0ccc19882bb0bfa296c5318a53053611b42c282370bb60cdc4028a151d9603bc6d18a3086df0ccc1988327066a3bdc1b7862526110cde2c28393066d0dbe1988ef706660c9c19a930903ce28641b7829b14b50dbe17e82ff06660cc40f382bb04a6160c9c3861b0bfa296c5318a53046e09e41398a15066f28c400d8ef106de1d4c3c7880d05a21c0c2ee423794a6298c323863906620c9c51e843b0d9a0e32059c639064e1a3a057c1e7015e))) (q (q (ReplayFast.packedGroup 6 0xde413d839504a119c61bc827b220519be0a081731ea919a68358f5c8ccb118c30f920e8c730c0404b919a8bcb18e409985e48cbb4a647ec4545805e00a401685450a5e2e1c5b28bb08cb712f48cd43558c0209841aa829b000239d2159c2b30b2a094c12683750525193614984632429174e97e8ff886cb0d942e9464b826e22a231ec1c504e6475a31cd2430bca04e46134609825a30aa2f4c229005201540d7835b03d117962f285bf826216fa2f2d243189913f625f910888ff11fc24543f786c20fdc16e8343019213f22ebc3f907ee02122e2c8830bc9170e83c8086840f19f410383428b7f04b40998c2c8b5f144499745098a1204a406c9083000a41b22d1c61f0b89167630c86bd0b81134625b812704ca4ac426840939d72024c0b885c3231a2f12049c0930b5e024c2d186b1012617f45de801d1de616142df4093977a04dc5d28eb902762efc2f48bc901262f142ce801d0bae14bc29b91591775024e08a8137174a04ec5df860901262ef45dd825908c6164413d85c50a5e07e2049c6c1144a28840178315051a3a5c8ac8f430a8a466c0fd80931d1d1826231813b177e18241468a8a8c132ef409d8bbf1776096487781f88bd32ef475c85e9178a146c86f45e9826e2e9409d8bbf003a45dc3a787bf003a404422292c51775175e96090068ba707ec16e45a38b462f122e1c62302e22f122dfcbc70c1e2f0a2d7cbc90c4a2f0a2d1c61b1785167613081711779164e1398f108ae319fc33e84488ab305c411145539c6639722a6ca0714121c4c4e8454388c6394a29fc5b70b7e118229dc14f23890fd61fa83f71e1514b613c806e8a4f19a4245452389621ac482c452183920ab491144f189e245fa27dc3f90321137e0a0849a89bb12c423490d289b70efc8f144938cb21a5c290862e8923133c3ed87df0f3a1efc2c190291fb10ae625882b8891f12bc266447d8d624ac45fe444fa60a3ffa21dc55513d910d61308e3f0fee20043ab87551cba00048bb442f9f9a113a212c25b0325108e7dc85c68843050c2ce43ef8b22119c23043e197aa095403091b118a5041e73087691fb1018612c826104ba01841118d89020e0f840148ef5045a36a2083c3ef04c2018412e822304b236241bd81c515ee2be415e8255083e1084336864f0a7e149420d8f67141a0dd418592af005e49b4083918717a9041e0fd8af715f20b7c9aa823b01a6041a210c26100c2097411182591b12107c15e8421061647e433b4421883e03d426f441f803a14bc62f43ef8a5e098403082591b12097411186370c92152c1f0822d24da2d9468643e184c201845ea408fa4da023c93a437b8b320dec20d43c7a48a2a4a1dec4bb08c1018612a806104ba09641de8ae11b062f2c23191190b2244d477b84610906148c17f85510cce171c3dc860b0886488a17fc4630c36150c17f85c6877b38d42a08e3d0a8a16445068463223243d41de8bcf145a0dec23084490906466a1dec5450a82164450690f51ded018612a8591083e095412c825d077a0fbc2c886ad0d8e3634030919107c101861de825904aa09741f786c71b1a1b243568ae1223216440308d03078e0f861859233096e143400e9170878f0de412881cb0c6501863638d8d22322b8436486ad0b220af400c813707c20c2c1bc82510026072c0e492e5080601843a88e671e7e36140c083c705750f8609b8019096e14348b843bd84aa096412e83ef0b22017c15e8a0d038a456471e919d1d3a054c1de81eb03e207ec01483e10772108439185750c3608ec1a2886310b6219442c88691c421c243c9882508f9108612a84630b890f860fd85c307c20d7c0fa861904750ef612a825904ba0fbc8ce8e3d0b220ef420f43ef8b22360c1f7841f88c617221f7c463038a0fbc0f88029179d0fbe2c885c51c7a1a8c40a86191b390cde32c853a86170cdc12a830b23622ee2185cd49066e0c2c6a28c3704b209846a18d4b1fae2ee2100c20105750cde19b8d4887b34ea40c643c788c6397a1e2c0470ac6113219bc3371a860c2c6a28bb921e200a4116803d1a9a014c89a896d186e007403187531fae071440e87ff1a9603340548f911c7d0ece304918c866f0cdc8c78d4a8727157c3cc438d8962401c358850321a21ff219bcbb9066e25b461b438988ca395a1b7c8051f690cde5dc833721e2353219bc01b061635149608da2863f030c076430b861618a46a4430b8616350c5a68d4b0a6e35247d28c3704ce2ee401e8e49004e27bc67b430b96da2ee2183c6b922e10bfe360864e85e300bc48d41ab8356451a172c1ad09b90b8e1b18737273d0b7e201900c85bb100c93842d78cb60e8418342d58cca0d7419140d381a64532035c0c300d5084e32e81d10616084a167c4570a0213320f0c1e1007600e450941e1809e01441108e3082a31ab48b840f181e202cc0a88a5282f302347af415184e201a2085c33306620c9c19a811d26c503c60f080b3142a005c16a80f10216207c8a484ef08f1042e0bc810b022a430405a410b803a0544085806905f642343a787bf088a14bc0ee82ce81e318e432682d509220cd40598179064e03c400b833105fa0c0424a914903220b5c08a8153211a044c3a8845b095e399c23884ff099d0b5e24a90c1016a239c251892485ab18e4326848b066a02cc0bc832701e20bec18080bd0176) (ReplayFast.packedGroup 6 0x332207c7630eb5083e207820f059919ce1a186890ce527ee0b98141037927de00d921693eb22d481c49f3a0fe064a4f8d0f118d507de3c7880d0eae07da4f6c2611fbd27ae3db836c93c300740b2825d082204bc03187510ef63cca4e9c5850f0520ce7498b4324f20642093c833024e1f6c7fe454d968615324e8c595056a3afa4e7c11d252e1dc491b475f8ebe217a4d7d0110fc226ba242c483090a04424e6cbb301b22f5246bcb4311ad15a67058569017d26f609d89bc937f04ec8b049bda33e20624ddc26112e526e60b29254935f12c428086b909991f4e25887d28ad3153c05b44e3a3be138a28fc15f24d10d562b48c72864b43c46f441f784c218042c2829b08da10d41aa8e5d0bba23c41a785db03ee147c01983f3064926ae051908509a5261622184468ebf1d7c0f3497b803a0984843917692f3362c0988c6291c325e44708c3292f304dc0908c448de304c489b8e6912f11a9e00e91728d4b1a9437886a708c1253612e894c8d471a8c756494d9f2620d233bc2891aa60c6613d8591129a0c6209ac67720aa04d22f4c6b50bd125de3f991fb1a5125360a0859d930a167249ac2632495196e32d8eb30749043e0a0810e91c3049467f48df8b2209dc2e348b59d2e209e10e8d6e904704dc4a647a384ee208a389c05f0f45194e38986528e1f04c46d0448785fa121a336d39512f5168e33f866c8a7b117c413433388c6168a152c33305490bfe29e82fe8d0324d47ad44db89b63e020f3c05b03cd0a9619e82a485c31a0417046fd836601522f4c13b22e1014601480510bd23eda355c89111261bf444a44878d56121c327435786ae07aa32dc9770cb61c5438c88de8cb722d438788b6897712ec32d48dd804200745bc468d9f0a27ac9d6871b11c1132e265868d188d236646c88dd0dfa236a4c8c00b24d50e961d289910e321c2c470499191b21c2446e497791b6236438988b292df1e1c98340cd819a0052050cdff01424ebc45a4705880e1bd22a6c02f01223f8c70d43178a9a0c5c502870313990ea633f923a874b22cc45a870511710e764b783a5135e0e744e743a587520e944d5496f92de26441d08976922b02440178915017d26de09689948d2f04cc09c8ba6882b1ad434b841502ba4dcc1d64833824e20ca0a8c4af02a10f661ec8080936b3c7c7fe49b3860a03640d849b18ea2399c91c49ad8ef21ddc3b58757227926860b281331eba48843bb498993120d0a4cec02712a9014e02982cc9333143c4cbc15f256525e64bc8b64932b3f643f084ce93270974925491b852a246a2f3cfb712a9036e01783150296036c2f347ef827648043f7498b896e04948b34989804e4c9a4c2c4c321ad25ee233827d084604fc038442388ce108a3d8c13908261ad479f87b10c3125e68a284d492eb0064975497182de1fd24b3c17b1ea1257e20b8511034525760a0859c92b71d5487e47d382621f4a1d8c303076125668cb8643098a18dc2a846e38dda1b8c28e49558122005240ac69f102a1b3a4a8c48d10b9253609d8bac929709a413081929293049404945c3a67a170a467c8cf044525162979159044503560e2900a811f0c5401781c50b2a09cc20d863d234e3f0c1ba82af05be3edc04780c301a603521c7c38f09a5250e25b92a692832dec95d8b8291ab163c46a423b83e208ec6b3493f8b2209ec8c84939976624ce2e58222826b0c1409a8002924b0c141114921895e172a165cecb1e3e1ae47cb81392709014e10682cb2376014a48ec005135102be84d80ae92370dac69444db8786136a411c1c51045245e13e85910e7625ea211c27d0b221cec2114911827e3d62481c4af08c123fe7c48ba091af05b470d48d5897a1182247c6ad091d233e2ca8f66919b0894936915091970de47ce48b1974a2b1c5d648ab8822497a454c86301fa10540c948a786564cf244fd07f1989226e5c8907f1731221e83f8bdc90ef1ae478745af826616ba432c4670b22398a431c4111365186612b83050d6a0ec21fac6c70c32171a155c2ab07ea0bb242cc125061521561ba82b1049d20e625f93451e0d185630a8fe8905712ec3e7482799b20942100c25108060802412c279128d208e2c88422903304ec7d748158c6e1312401c4b706151fd609e92108fcf018441a466d8cda3c823e8c4b71031134635c84d0814b4d9c0c940a18e061c2446f4003814a000c05047b9892e44d23d2c40526791bd67cc88830de91e8e0988ecf06150c261a38308884b0994212479388223db23c4ccdd029e32723c3c32d1edd1e1600e8ee68237046c67f46739f561602329c65306a635943394783a0221fec92c469d8d3a197c3fa43e184be0f823b4cc070d722fda366c5371bd91a860db8e408ce3088c0dc913f22a50d26413867286130e84184423b865a0cf411d421d87fa38f2109c3490425033e10e80ce8b3b1644338438b8b1e1672085c131021503a61b080e885430ab4150421d871608721f5c0190d990b9606c86a0818b031417241ab86c206aa1ccc39907d51cce3998d6a89e3120c278473b801a40ca39cc27b2659038e07192ac8e47006496146dd8252420a366c26925e51ace01e92ca8d43008408b46978266494234ac4ef03191a4632f869d0d950f261e48e6c8d1f0cac74242d7868e0b5a2a5c6670a951a3609b8d008cef04d43f743958b22)) (q (ReplayFast.packedGroup 6 0x59c0bd8b87023e09645ff84b10a0242f48b08c070276252426f8bf682f7059c14d85cd02f6047c12c90530e961d5c72e80311f82123444b888b02b2090489a8ef708c247942418e8282f70a6c08f89c918fa12c42808c8508c644d477b8475092e155c33285fd144a1faa0b3cbed0b9a31ac08f816708c644d448584430cca11cc24680fd0d06379469189350db204dc0c989310b261bf20b3c11f003a016c36684450f7a379494f8dec806703e4236851707da05ec14d8975037e00740f0825920a627240fc87530e961d3c3a887550f1e1d5c71787631cce438472e88f114aa29440188005006a00cc226844b092e074474a8949178a12dc58a8167204a134c23d84930f521e841078d2a83a312345d98137013e028c25584a903a2279c2b7895683c300748708a2e837f2dfc4e490e1171105ee1f6851701f203c40bd8b8117b606fc74a90e117de25244be41bf8a2e438407b897d17dd05ee28b85f108e603f4782850d23c2009c07081e102f610dc1fd81be9493069c49341c398b2070c6368585202214dc8b243ed87da25d45c3811f003629345248063180e45a42318591181639642868aef947a2f0a4bac90b12e927ee2318f3892eb0a6c246889702b23ce21f6c0f907da2fb248dd2e717790fb628b8c6b07da047c28b85cd12163e342fe862d1bda006c8768193086227ec325897c871b096c1c6452b892e25d207dcc07149a29240fb40f981f603e4314891b0e7e11e497d84ff00ae463c0b88c01181e2f8c49a852b12722aa64a48bc51ffa429c896491b81f204d63148f8c81f303e45a681711216301a07cc135169a03e21ebc1371ff903e639f811f02e2383469c8e190962140449a813701f2088c1eb8d76826b1cfc28b8b47091a173408f891b0a1a05c469c8f390886301c7148e7b02b2279c9a584ab026a088a48dc1711c3114ae09b852b096225cc1338263181e088c1eb80f9178914ae6008c0504ce17fc50440fb81f62d34485852a81f72d3407d852b970e18a490d873f1f1a2e2427f846d00b616145c28b8d096214aa07dc48d01f6015e314847900ae06dc7f3815908e903ee0799133117d01fe3ab8e2f00fe246c07d47c98f924042553caf315de36a40318d929467344468c8aa9154e018a517cbdb17c628cc5178062963b09a40334b0981b22ea23b2d0110eca0b924c2d135130a3bda582d13509ce3992580c4bf1cc92626119913503fa0154064849f004e18dc98d92d885cf05940af8c3e853b0714135918705ce0a7c14e898885cf071413582e68ff31fe430186011b611fe65ea829b17b22f3c1f084130ff20bd256ec6291f49274e5e58bd513a62f32056c04f088602b2567c465004a00f471180cc959718ac85c48b5916a49b2564c44313391d260ae93308c4318848654653896a12cc3a444ad8ca612b2105c1c90ac20a741054ac1896226da558c48d13c52ab613281390e8926ae18284b7011a26aa48ac1451229283629b8a0c9557447c7f54771893212742b0855d0ee1063e78f87610fb242b4001818f09592296469920711492a8e08a8b431a8d2a7e0af92c88cab09b41ba865495334ecc7048e04952f29145cd8a4314ea2eba150c1c5054209cc94491d292a714a423047f58906337a2f7c2771c7a3a5c4a983fd23ca1132263c55f098e3ffa23fd14f02be11fa1bfc16f0fea04f41bf85ee81c7020400480e2952b09f44a949758aae1faa4a9c5910022011c128905b2445245e2338916927b060440f48fd823a2dea173d2bd127a43ac17348d581b223b2432cb8502e23002091c123012515662ac8b829057049447e460d8dce18342f947a58cf61e921f7c46711aa219441583ee8ee307141bd827312a6474a0b4c26912e903e6046816901f21dc48964a939fe2000a545c33d24ed1ed670587b5093d15ee8678fc90af5289636c8c888c97192c67c410d9c16127c260810c8bf71d5c3eb807b09c20a542fd44df84f6137a3b5c74d0ed649f486a45998b32300a4aec6d90fd51a5e0988137174d16667e38bb4885b1a5c5e7812d17590f5e0a0842d04da0de454583d70cd6166226fc3790b22257426f825109e2004483d45998d9616645124a8f9f8e3002546c59126692a2e0a0925a937b09a44de4a87993a3a546554117a4ca421408b4a7d897e0fba4a9c3130c9d1b267b3845f0b950fd613d859107e90e569c4827b0b2224fc1bc8251002607240e582bb15f60cec1948403072a4b9422d86c926a217220ccc08d004212dc08e89951fb2400c0cc8952922b0c5448a4a7b88ce164413e88650b8e14bc356929908891dce300879b053620043c88f7a8e8b1ae4334c5372022102c3e184572209102e88b9010871f04cc282866882d700cc002840b0e8a1dcc0b584b7071e40923c5c4bf0f1519a60b2866910bd26f67778457137929e635c87530ea21ffc73393851f2d29de1118a7583ee27b251ec4b7024a44e487e44c98992404251bc25d04c2088a512d1012079288613081f880c709840fb806288ff38cc47840b9a09a11fc05c42e985d2382c7f141f78ea607dc3a5475b8eb64aaa4a6c4131299287612e8f9300c9284e28684ce8b27164413d905c855f0abc2c94a0da2ca3f62504c1370d623f7c391875108ae4c42503c6d106fa1b2a502d0310b81280610e91e493ff09cc68d49fda1e23212066c44b0886) (ReplayFast.packedGroup 6 0x164413e873b23d5028e20080a2835f1b4421d416b8f361ae459c41678536161430085dd0b560d3c16890e310763eb2051c19500ea17340b382cb057a028c23180fb1c7a3a5c1ba8a010576081422640fb8b22426c72c83e881470b2c0ca807503de059c0d780fb014615c414d82bd039a11b403a92e904e64b9c1bd93871292423466487530e961d3c40687571cba00c4002844d0896155c24b849907d6193c52a8a51178a194458a84b70f9a161a051c19500ea07bc16581af003a03ec14d851702ce073426b846d0b9a28dc41a81f90ea61d2c3a78751101a1d5c71787631cce397403e8031000a113422585570ac2125c1f58a5514a2088c09d80a31d2a2f1458a84b709a61f3419b40a394a2295400282bd00ea12345d980a3013e0d2c254816b133e2bec4e143eb8b0a2ada07dc2cb032a01d40f781af01f6098460340fb81f620d2165c3eb0a2e065403a81ef035e438416543eb832a01d40f78517035e11b4264921b17de16141f58e95162a2ef21f5c075032a07bc28b84c9243606bc51c8bef003a059c5d5848d01ee079c5de8173097e449424484f9093a246c00e80f10326252c87683eb1a2e17f407e852f0a321b940f985810d0a15ea264c19500ea07bc16581af80ea065420081ae88772fe421d449388d617ea247c27b0b390e568ce83948737036c8c9427184e20e6a23dc01b131910de55185e486ff4e641bf43ed84ca1d121f3c4b707cd0ebe20983ec8417142c1d74047808e082a1f4c27707d1105615e9140854b0cac15243f588c6162a1f9c13308290bfe17f854287db04e430c43af8c061c721b7c13d11ad0b2e5f68171168e301a0d7c0f900520fb414d8517035e0af42e682c78a2e00a401e8fd3226a3bdc77f84731f1a479c24e84630c5a146432081fe83df03e41f981ef058e145c8708b890c0228542b8829b08da016c97482cb1d2a0ebc5bd8547096e4a6c7ea8b830aae0dec84c42cb8c020a6c23688dd16f2079c5bd8173097e4b9c27c8b830dae0b2c1b741e78b0a11b402d84b7024202340f3879d0ece1f6c3ad43af96f612dc8ac8b8325362e24231861b0f450b1e5c381ef853600a428b82c7035f08b42f88a59035e3d3c23981ef01c20564246899f094e268a163c5cd058e0eba1f9c3ed170e04d45c043ed81e203e41d7c9a7007a00a42e6851716da44d477b8fd31dfe3ce47c691e7093a07fc23185190c5903e607c918f03c200cc0b380f9075e11b41f984b10a020fb40e887ef1b2a088c0308973147a45845ea8d0d061604542e59135004e1a1a1f6c03302ce03e40f0846d075e0fb40e88bd487e707446d343ed81f218a40b3803313110ebe6c284b10a020fb46c4846321c20ebc28e8d8100c2458409d83f51b050fb600e8adb15be016c2c28063211636043ed8ffd179604dc9ac803d1c96267468141e181f2059c0198c49189e12c40bd8c5321c214745be8c4f096205ec629861b08c629c453985cd075e44d477b855d0b220fd42308c4d0906049c24f830b06721e1c26191f50df21a14361873c82f711b402d85850f9103e60b3803301f22f4c2e6803d088636942808a3d1f8e0c2c4ce8d0a82cf00cc0b381e107da186c23190df09fe28f40bd43ed88da0fcc1f681d115f22bdc6ca829b00c21f9c0fc8bd50ea61d2c3a8852f0f1e20343ab8e67226a3bdc24e88f10aae15840ae84371b62143430185db0bbe0b4422b8703099910de28a8625038e1bac33943ed87e611b41f68bd508da07421f6c629046611e402a851503a236c489a81fd093a13b4013848d0d164c6c1f643f395be2b6c6c4801d00c636043148bcb046644d47e9847900aa127427680270a2a1234345931b1b1a0fb696d843283c300cc0f08b7c8737118c81d859121360ef43e741e1806631240b381e118a60c66870820f88c62c120f0c9c90a6e404462587c30c521ffc23c930326c906fe5158a2717aa018c5e64167806603e408f816708c62d346c987e70ea2164473391691cb211846d684d9095e284a0bdcb010615059e23681d11b5103e6628803380b603e4019816702f606fc0f0820f04b2414c4e481f90e961d4429787571cce23c40ae8319096214047e3908b1ffa13342c1813b12921ab41cd846324250e6e5d992a504450c66600859108c6186c87084610b8213fc247420f803a28d45188bdf145e140430d8a3d1776438418c851b17ba264c5f341e1853617342f881e104b2414c4e481f90e961d4429c87571cce397447880311f82123444b888b02b247ec120823f1192228c1f9820f0962140499b8ffd0db2133409d8830841f266c70a8d3308c21434257913a83c317c400e81e11f8e463c4858a3283c3007414d8b11161a2c3c5898dd100c6180c2868dcd129a28f430d8676837f059c0df81e11392463c5c441e1853617c41cd89c903c212c489a8ef7231e125c2ab8c8d0c0625720f0d18f18fd06fe14d8c5d096214045bf85f118ca49cc30191350a563bda0bdc0f90066059c078817b037e2f6c00d857117d612c428081e10c36438428d8a3d01fa17a40c98319177907862368bef03a3006c2c282670a6e13220dfc16702f611b42f880fd0a1a06fc89a890b231e125c0e184b10db24c3c2708d250fd204dc4da41c39a4221f46f341bf8be203f46db918f261e36ea0bdc5f1231e03f463685ff0385059e236805b0b9a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43543a88e670a1e04c402f8d39199222f442e84d5226a03640d8851502b61ab473d84ed03a60c6c70c434d88c640ec29f8a8c8697123400d90d50ea2399c287813100be188c3158d391c32332445e885d09aa3bdc89a80d90362056c35686350746074c18dc26d0d550a1e143811e83d3008c023846d063607a431481d10a1e04c489b8fb319921d445ef8e67215a4d9c26a8be717ba16942d0851504da263a18dc023008e00cc0f482878c5208cc97d8055063a035c064850f0262017c246801d21aa1d443bd819f049705749af815310b907a6011846d03a2047a0e7c0890699048e12885290495011e011805f00ea03e401985cd008e118c2c88e972076406c73c8ef717a5011e011805f00ea03e4023802f057a03c401981b5145a2f545e9822725be0c447e58bcf0a5e09a40918d16836b08940da88cc808f011c011805f00ea03e4019862316da2f4c8708227272e10bc30e40478046017c03a80f9057a03c4019846d00b609ac0e2801d16da2f545168ba717a6161434b81e7044e011c866830b17a246245b2852f1f7e1fc48ae844b06ba4b8a011c05b004639fc0e7850f03d20a1c1e9846306964e5c30e932320360c6c35685830b1e1b3c26e916917090f4e14380231cfe07a450b81cf0a1e0af4078846d171216140518b7b0696089c188c02f04d607147a1895523120c421a5c0231cfe07a45c3428783d2008c73f81cf006612340758b7901b204b4473815b050e2e241e98b86850f008c73f81cf0a1e00cc0f480eb091a2de406c88f5025a11b402d8585219a2e1428a8b8d0bfe23e43148b8683d32db401141b58c524b540da41cf8066008c73f8b6d16f9008e0f48add0045014629b9302804707a403a80f90a1e01440648b7f0046073c5c4834b1706285c31482bd01e20a7447e8286869707a402880c900ea03e42878b7f039e2e240118133050f285c138903b170a14bc7fe87e10889073e2368585202205ec05187c1095e2dec73393670695032601381fc80a301d407c850f03d218a415e80f1006611b402d848d01922dfc50b8b7901d6036409688f511ce056c0a980511712118c1438491095e12c42308b850b1e12243e7858c80a304b406c846d00b6161402890cd171a14545c240c9969a08cc02a80d70c5211e403a80f90a1e00cc21c848f186204b489a80c90d164c6c177915d0a5e09b449281ce891f08cc18e80550c524bec23c846d0b0a14dc808817b01461f0c3e084b10ffe399c98193670876123c9a681ab06a1123e61f8515188d10ee5078b4a887301d424680f908da016c6148c61025a16148668c5d0a2a31942ff86b113f23b2496d407f9c5e46b403f429d828a123a0f4c1e917e646cc5a6803301d61234079829d1762301c06c8bf911ed0a760198bd283d30a740f4434b8b962e0a14ecb4d00ea03e4287811f190a05ec80884af096e1f046208e6726ce172c63a41e9969a321403a848d01f2143c079913313c600cc236805b0b0a48f408f8c2f219a036463e80510a2a32220f0c3ed023d06d6112802f04d60714936829d2312461c2f340a3956a4992028c12d0b0a17fc35890ad0fc61f7c3ff8763262e169c0e98002806707840f4807500be00cc0da85cd03b607841a5850100ea017c24681e9006606d40518fc70b9a38f43f988bd00a2232428d86d9176d0d2e03a81e100be12340f48033036a028c2e68e97140238f43f988c911821744461861b00a22ffa141d01d1ff907a60da807503c2017c01980a3050648a439f8bff003a188c231903b151a0cdc29787390d5a11144a487e12449076e01784630b2209dc71e8e97038a27d41fe88270a82152415d926d03d20cfc195820503b6121c23041e183c20d2c0da80750b9a17ba028c27700a107860da819500ea07841b7d39508c6164413e873b0cda01c491182510c3604fc0ef8f81232e245a1a5c1b5069639fc9148b8705070a0c31182250c42372419b434b836a188c0ca80750cda078219bc62308c638f481d86a311bd01462c891191c7a3a5c0e2905d07fa0aec19f8050836b06d4796834b066e06d48e3836f087614042328bb317c62fbc21c8bc5180e11d483f862504461ec4607443b836a0d2c19b8add180d0dbe1a58337014630021a5c337036a1194236805b0b0a0d2c2588501219a05ec86981150d623fcc08f883f17cd0d2e0da8f2d066e028c1a589c917bd0d2e19b81b5238e12340518beb08ca2b74565912b035f03cc0d74337836a471c2e6896d159d06d6051807500660d2c19b843b180212c428081b51f8e28f45d98bc50d92088c51b89be836b0d2c19b80f117de10ec051807500660d2c19b8c010a02173452b8c0724361cfc3148227181e4b7497d86d91552088c09d924b04aa0714023918905de0dbc37b81b5091a24c221dc33706962e221f4c9a7005226121a5c0750066028c236805b0b0a0cdc1a583e9003a0d3c866908b02761d2c8bb80f101ee064c51c874712910d3e00e834f17d50fa619b834b0b0a028c236805b170a12c4280879f21a6203435686b10d722e345c18b871702146c31284310c4e17721a7ca451486018a1a5c3370b0a01d4019805b069618a411392dd069e140426e86b90ab10d3e19b80a310c90d2e0b88b87066f01d401989a700ea00cc01480a30b9a2612142c14d050a3b7a165c46d00b6161435c845883df) (ReplayFast.packedGroup 6 0x25a20c7c06300062e2423f8fb3226e2f146008c070ea212fc0118e67127216bc60740b381b20c12031c0630006161414d801b006611b42e680750a1e1dcc05189c90166063c8588f2d032e344a0c7c465031e22c40cbc0d90621063e584831081671dcc05991b122ae050c0a782751aa102ce23280b30a76204c5df40b3910e2eea031c063091a000c14d801b0066173403a8197016600a444b826d202502ce001829b016627243b9850f08da30a406c812d1dee44d42ab849707d620140c788068167000c300829b08da02ca0cbc50f00c61234001803301d609c445e88510a2a03645db8f8316f102ce130819707d6155c77b40638166000c2c2803308da143c3b980a31392070c0e7806303a649b41168c4083a74b1421a406398722af455f8062839f351c61e8ac3158a07dc84641c38006070c4e480b3004e073c0a281d3122a0c5425f85692269074e9948c5d16222c3403141cf800627243b983a3160e316c5858062838712c43af40b38b0a000c236850f014602cc5bd8a1f1446018a059c003042e4ca410b89c90d9207945bf4063803a018a001c01b000602cc5f7817b92da37b2059c00302f6006c0598115025a455c5d540b388da143c2c2817b0036028c001848d0066016c86680b322ea143c2328beb177a03ac5d58ac701b2064c47a86b90a2a1b4447d40b380b611b400d8585219a143c0518033016646c412a829f07da073c6db40b3891a2ef40758bab17b6036429b88e7028e02ca0bdc00302f6006c0e191b122ae09540a78193039f161428786b926ce1f8c3ff82f50b5603f42fe86de8387000c0bd84650056161400d846d0a1e028c5de8143012212fc85f820882f7070c08a801b08ca455c5f584b1026605ec0c991c517b5070e02d846d0036161401585cd013a25b44c2409da19a2faa001c01b006601d40e9848d000630ac63686090a1e008406c814903ce31a461d809d18b2011c92e85cd052a0c42023c15b0326249c0238c66813b006c01081e71876052463484bf0b0a03642878537202202cc3e086d50ef626a40e7819e8007006c0e9834f0a1e44dc098874f0ea21d8c3ec877b1cce133c26a84b5013a0df469280d9000644d40d28497074212b204ec131199214bc89b874f0ec63ecc00e834f0036070c6f28d211b6e08b406c809d1039074e1a7801b08da074c636850f0b0a028c61d83d318d212fc2178c59084a04cc20f442f88da161405183a3187510961f6841f8b96064a1e9c46d00b605943dc903e8747024440e41d3869e006c034846d0a1e44dc0988cc9147a1d4473381d307462cb46f68a0b1ac10e8e2878131099e12bc26a81d1215a4d9c2d080fd032614541d18bf9122a357a1d1c62513ca24dc0a280b114b2353a1bed1370ea2399c0988a3d199242b49b380fd032614540118e2917f23d9c6af41d39f660d3c00d846d1bce074c0e88091103a36da1a7c01b17022fbc00d913702623ecc5f68751069e0d7673390ad004603f21a6c01921fe1d2c3a787570ec60d2e48e8e5c86231234182c89704da21420a4c12d01b200060a4800102c10a7e858819282c303640b0428781b23a943cb427188da016c1388b8916f22e142c2812d219909c603a8fb3152e3002136d34105760ce419480ec80a70a6c12e805323b200c42a9426b88da0594271885e80a704c4208825d143a47643a987510f1e1dec029424b84f208220cbc805101e20343a687912216065c03242178ee62e0c51d8a3f04c207dc8ec420782be499484e88f0840702440a28379218218cc1a0833b0405074e6f38d5d0b0a2752059c193084a1ae409c8305152616b2023c5150da1008e31292f68037081c0198023008e02cc00d81310a1e074c113862925aa48a489b874f147a1d8c5e28217199214bc7df903b06062ecc4e68002842f089c12542078b0a00cc01180470166006c02f82071d72085c01780eb091a054c4ea8dc31749085e059802300663ae400d80b30046011c4ea8bc3044e4bb46644207803602cc10b80330046011c059801b038a09ac8c482bd01e211b42e6826d226e49747b383790e960a5422f85970eae01ec1038031044e4752103c29500f601f4018815d089a49840898207061a2642136c131091a03ac02f815b121e09a46e18bac842f0714017895504d646242b880450496089c5258216849700bc13592b9062107a613683790b96051422f90c104a2003413680910b963f3c1be814506f2117c260829f040648441288341218d05463158f4081672db400dc023008e00cc23681e9016604c428781d30c52092c00d90d50e961d443ab8e2f1cce20bc1a6801b21aa1d44733813103a618a45e28ffd1ee6054460084af013624e42d792f7181d092e51a8be304e207967d98bde83a7301c20f903a82a3006c86a87511cce1dec2878131176627344d981b1034a1354111830308121ab413693748167008c023805f006611b42e681310a1e0a1c00d90d50ea21dec05986290466015418e92fb01ae03240cf848d049502ce00d90d50e961d5c717882f0ea2399c287813103a60d2c1ae8151057a02cc5b18d771396079424e91348697188c3158d770636386425f85af1265074e00d90d50ea2399c28781310696074c1aec31b069b118c54686ad09a90c6e7fe8e0c83a7006c287813103a605462318a8d02a20d320e9c48d0036)) (q (ReplayFast.packedGroup 6 0x244c1368029007a296406640638066000c01a8047024601d407c801b091a00a414d81c50b9a01d477b9135088e059c0318d07189a2ba45728a7682cf0e1c1f0815b0bca243c489823f23ca060c3c5412396fa289c5158bd514ea2e9a023c0330036000c01a8d051896365400c804703ce0c2a023c0330036000c6ca8585189600d4682813700ea03e45e68029038a11b402d848d219a3644023819300c709cc1bc863d063e071477b8a590245011e6828c4b026e00646ca838702d2011c3a784a90ec6422201ac063005640cc01a85cd00c602b68ab802b12da00f4056403580c6119401a8003003600cc5ea860113a63c8c29d811502862f3c40182ca80ff00f45644063800601d407c801b0b9a076c001807501f200d4019846d00b6018c18584b700fe314c5be929b189a49b41168c5080ff00bc01a8003003600cc030801d03f206fc2978aa700fb08b43598f6480c7071401780910d9225540188063103a2df2031c46d00b6018472e87590eba1d34765878f101a019409d934902ce16147e840358006006c0198bcd004e00d403190331b29018e0018033006a006c5e6915702860c2c25b814f0326045416540358066000c00d8c4b00ea03e45e6846d0b9a016c0ed8d950b0a0e8c1858713096e0074165879d03261ef49709158800700d4001801b0066173403a850f00c60a6c103807f00fa09f48d88197174901f6001807f08ce018c14d8035003600cc23685cd00ea16441ca827d1cb246c4216807d0512070c5d7407f806a1234019807f024f054c059c0b510b901fe00180750066006c01a80630536143c231848d08da17342c883951cb2056c2f28927122601f428e826d0512239c20884ab123e1cdc496407382621822031c50f006a000c00d806304fa01cc8d88bab132e2ef2039c00300c609f42338591003600d4246850f0066173403a8395032604cc72c91b101d62eac01080d914f623d430f851c80c700d42878003003611b4031864b00e609ec059807f031e2ef2039c12700c7000c2c8801b006a123401985cd00ea0e540ad85e508c63964031891304da239c06c8c2b1f663482031c033006a006c00180750b9a0e542f2815b091a143c493859108c6396428e861f125611b402d85cf219a01cc6344035800600d40159032806b0794031850f040e084c5368b7b14de00d4001859104f644d43c0848305fe3102109c003006a006c2e68075040305140fbc59104f60de449f82010935079600181cfa26e04c40e74035800600d4031850f040e00cc6a381e508c611b414d807d187e2dec2c88461188244d427390e083cb000c0e9d137039f1d447338b2f1ee500d600184630136018c04880350a1e006c2e680750b22076c72c81cf03a61ee413541d38006118c2c88e59039e006c0198c7d14fe2a0430d8ef70f0243842ae84c3098214748fa87cf19be1b0c32641cf97060e3c5c240358536000c00e913702623ecc3a9874b0ea233243c787571cce39744788f73006a0574257811306d6073c14484631601073e208825d23e2084c16640b388da073a03fc15f096e499403f87da80c7143c0318003003611b40598127031e073e61d811d02be12dc93287db04f601fa0c7c50f0006006c7d98a3d1abe0c646ae41278a1e000c00d846d03260c840398c3b02be12dc09389ad18d2068c8b488a8816702cc0c79329028a0244001846300c6009c00d8c6907a6160c89a846106f2121470f80b8831f44dc09887511cce24847b940b38006118c2878063003611b40c9813300e602cc03e8b0118d101f60b28ffd213a01f2059c00308c6143c00d846d0b223964634816509620f4c7fe85d509c901ce0c9813308c644dc66487510a5e399c26a85af0d5a03f430f921480c7006c0018053a31e2fb2001c06300e6123402980030536006c01985cd00ea143c103818f20fe02cc67e41c38822143c010925f0ef21ddc3b087570695063e287806300e61234001829b003600cc2e68075044610441c780b3117a22b40c88d3280e701cc001850f040e014c031818f12da35da0c7c14322ad01ce02980630006143c1038bc520fe014c01580630006143c1038bc5028611940398223071e3004062c4bf048a4202029c063018a1234001829b003600cc2e680750a1e081c0c781cf0386014c0598c3080a700a42878063000604c41a68cc900a634e429792cf0445073e031800319fa0d3462141c38066006c00180c5091a018c0e1850f040e0a6c2e68075070e143c059837918622acc5578d1911460fc40988cc904b21a641b991610cb214cc3d484b30c5d070e0ad85e505261054487418f818a018c001829b003600cc2e68075139a0c42062c09b031e009c03180030a1e081c06281c3188604c466480531289070e062809b0746063a0c8c515087d0316001850f040e026c0c78063053611b40e180c518862b345688d5707e244dc0988cc904b21d4c8b086590a663bdc4068457096a12cc3d98557106e17842ed86ff0d750316031809b031e070c111850f00060a6c0198075028a430404880270b960de425f84c10172484406e84fb03220cec2018899112e3d4c28e80c52551070e287802700c6000c14d801b0b9a01d41c38411071e04cc149841523ee070c9c38053151231fc621809113960aec19e88a68387258c483896512c202c417188eb0956) (ReplayFast.packedGroup 6 0x27845c441ff809e023c0ff821388ca081e13a81c51e463c5c0a1853c83ff023c023818303ca07fc8ec89b1038e0a220ffcb8513722e0a0f2c2bd1296097c5c141dfa3b226c41444183a4ae44d2047c04f011e053e0a7802b0495023e047804f0306077c99481e500c7183c03141e58a1e2bba0efc183011e077c7d98c0083bf060c098808f008e098403289b103be05a45e041df8306011c098826100ca26c4047804f03ca2ffa0c1c08f009e060c0ef859503fe183c2af844f08f107fe0478b8683cf4c0412841df80ea062c1738b870abe1e6443a418383ca2e1a047c50f009e011c03a90f10306023c0ef81e7147a35da0f3c1310a1e098403287511cce4994098826100ca1d4c3c78f8307e2070c35685a11af6184c76886e70a2a3cda0efd135092e023c3e58075009e060c878850f147a35c2047c075009e060c8788c411506023c642418f9d46257a047c11d0ae243c484a87df0f7e4044047811e83070f142b89135012205148609037031e077c1a181831e0d01e603c847280c7157c23a8fff00c611e20f2c60f25f6172a0efc0271dee44d433e856305ee127c1a184c11685071e35c83f0832f250c751851e831f009c06e9279209a4902091c8bd08de230a03cc51d0c2611d2027c04f031e048c2328bb11ed23ffc71c8497006201e40cb8bae837f42c40aa418f824603ac0bdc48d01b221420bcc4112539048e8ba804f808e1234027817901d62de4091817b139a21420bdc48d0c1e0fc40e185a1118505e60ef90f10247123469c850f07e23e0c0e18fb31a7a168469886130a2a2792027c48d01b2013c0758850809f43c406c8047024604a476d86dd199214243a58751011200143ab877b02f21e5c0278e191da2117403bc6130a2a1b9c7a48077038d05e60278e0c824703642468047024648f45428c851506143c0bc83c5188212fc82f845d02f6063c20b86b124cd05ee30985150dce3d2447a81c705ba0fdc3a04123829231f2027c81d17f1011e0238003009e048c6378bf1015a000c8ba8bf08247011c0278123037e07940bd915723620e2408a814f032609d40f041e5837e011c0279175024506fe023804f024611945f68fff1ed238e424b803100f22fac0cbc4e71e2d048e4f88b80809f011c09191b3008e048c001804f1916065c01381fd190d065e001850f1866065c64084b1136e14dc5b68c62832f30cc6438b6d226a18a4119921b18c6139c18e84ef0eca4d7c622404f808e03c40df8123007232140918039004e079463e8b6d1dee00f47e98197009e08bc4d780dd03fe195463a41e58246009c30b91350ae211d47e98479093a13b422e822f054e17da0dfc047024627f40df80470246077c2878b6d21e22fe45608c7c837f011c09189fd09ae123428781bf02b616fc4938515014a1b4449741bf808e048c30b84790a2a063c0df81dfa1e230ba0dfc12d004242b43ef87630f7e40447ec852f032e09fc7804197a1e2047a0c7d0f11911048e0918003168a303473f8bf317ca03ac2468bb500762ab43b2812d17f62f1c0a388e682472e1c0018e6f1715018e22e9304807300e403140a58d721ac421d4047808e02940918ded000643c46f94123808e2fbc052c0f1008e000c052812316c22d7470b850f026244dc0e18b6d226a185c3a889b1023e11e47338e0d0a6614e47b984d50a2a13b425a84b30d5a39ec70c881711b220443034123814a18a4119847925f60c7402a84ff01ae000c878818f006a35f2052c003181a295c603850f026244dc0e186170abe17e47ff8751136214bc7718c0f1cce30045b485770b5e135410f866304461ab420e86ef0865011e091819702d206fc11b81cd0a1e44dc4d880470ea2357c6f280a51a45070e0988cc8837f43c40df40a59cce12fc48a80a4837f000c2879137136237bc51e875122da0c946b18e67259a011c25f93671a4e24540c9419782d2048c0cb90f116da058a0cbc19702622db45fc8cc8832f000c5b6862908f213fc1198055063a4bec0c7916d1ab1063e06b82330c52017c064935f026205740d5882d019905a608c8167a29e1d4473390948247048c098913713621d445f6835d17d5048e0918f891cde058e8b6811e8247000c5f880031812143c09891370ea233248b68e670a5e2f940239367044e2ed48878bfa81f3000c60140cd9d4e019201dc0d9176900e630b82251c6e296472b803b0072039422e922e80c7185c1198e4b0afa0aac83a40478262143c06c8edb03621d443bd8e67034a067c9b490ad09aa0d1c16b81631d8900d60af876b0ef22a7a019c50f02b6067c1df88208037463c5e94003808e000c9168034800700d4001803300362f4c5168a29008e173403a804d952a1e0413e84670c3643841f7844b0fea147201ac033006a011c8ba8047006a000c00d803308da016c5e680eb17aa2e9c2328585009a09d47918115091a008486681e717a20c2c83f8bcf0ff20f8428a88ed0952260a026c03300062f5400d8bcd0c02274a023c00300ea03e401a801b006617340e280470b2209dc74b81df20ba4e1c13682bb067e0cac02680750b9a00cc00d8003006a03e40238e9704da018c13b848d16fa018444540639d2e071413b859103be0aec195833f270e41745e6804d80520132023c00300ea03e401a801b00661734023829b0246018c0a980b5091a))) (q (q (ReplayFast.packedGroup 6 0x50c8ba40498256046a01ac001009e011c15e80350162012451b8d4702ae02bc28787d30822218407c819103fd02c601a804f00063034023804f000200d402480af0822000c3878a3700ca1d443bd80b10a1e1c3c03287510ef61d4c3d780cd24a502c6001850f24a6059460140af80062fea024c035009e02a201ac001009e011c0018035009202bc0588d7d0a1e057c3b587790a3d02c60238003009e000401a8049038e02be0b48d6c8093000c6458c4518f2143c0cb40358002013c02382bd000600d402484bf015e009c04880b1146e1c3c0858b7116de088c28791d908221d4c3a887af0ef60fcc7ae8e1d02ba14548d184f706d6272c1c183ad07561ab418180bd007a26740e481c50486072c6ec839d0b46253c3c38fab209d042e00180b1146e01943a987510f5e1dec085841102f2057428781a282f3468c1b586b90759042e00181c30a6e380c52c8dc68163322c63c850f0d72097c09984d5026610443f187e50f5e1df41d68749235502be0578a37016234fc111850f23b23a9445540b18bca056c26b80650ea61d443d7877b0162143c20885e51eba03360ae86b9251e1e2a058cd2d0a1e3e0c06c843b11d102be6458c7900f230ca024c001009e011c0018049146e1c3c0ef80af0fa6384a057c50f00ca1d447339366806b000402780470006035c2878035015e02c46458223269228dc3c991d88163135c048850f01ae042c51b870f23b23e0c066875102ba1dec78381a50162104421d88bc8217143c63c813302f102be000804f008e000c05780498092322a057c50f0002013c0238003146e47643e9875105121dec208870f0349012663c89b9190100d62878001009e011c15e896f0b7e056c01a886110b614544314035800602bc0a4828900f2384a000c001029e013c02480350a1e02a451e80e980062f1a054c003171500d601a8001004e404a04bd0951889023e08e8131188900d60478049009e011c03a8097134a480c2878003015200d45e340a9821603a204bc08f009200040278047000603740c480b10152062c0af8874806b057c08a84d701ae0af443c80350a2a10241db83cb0e661a848d7887110d621fc1f183fb0d320e6404b8880831735f46228f831af2008c6bf403590f221cc28a8417191e00d46bf40a98002023c06e80a8831301240278047000602a4085850f01d1042e0af811d10a503a66be8c4502623e0c43085151afd02a60248387008e000c03a818907c6101c1fc83ff0a1e135c054841702f62292054c8a111721a6c7f0409790821b82047c0490002026c1c3804f008e0af400180750316023c2878097134a336c43c82bb0a3a21b437d8297042622049038871040621ac15f82c110e603a443d40978002025c0588003009e01240478075031621d2052c1310199025e00080e501ba000c027850f0092023c03a818b008e0af442988790216029428e809701520dd411f82471ade21ac702825b12f102a637d80e501ba009c1c38871240e22046aa87a50e5602a41ed409780ea062c04786fb014a026c1c3886d052e025c4bc825b10d6080c43892071102084e395872910e60b1443d42038fe60eec1e083b5110221bc43f887306121e54873409784e63d146c38375023a2b5a024c001028a02440278047057a01d402485cb06f2117c90880971ea6094c101800d2099025e2018901067a0aea024c001265201d402489a5000205145aa8b1e8093000402493290a9e44d2024c001265200040a280751066130470f91348003013c00180010092025c40d8cff0a1e057c25b811d135a067c858803a812f036408c8001009242c40754049809e000c0244095891a239a024c8e102a62542000d07f0002013c0238003009234fc619850f1f0609846a08515091a45b44ff89828093036408c8001097e013c02382bd000601d406b80eb268209b404a804915722aec69f8c330a1e04c47c18261019a35040ae83791ea614540899261012e03b435f8ef706d21d0c31285648093011c027800100ea0af41368095025a254425f848d009105ee2779134809303ac4568897057e0b0c4458885077e012c0248f7124c23b6204ac1ab260e025441c4001a0fe013c023800102f602ba08cc48d10a100060278047015e04b415e807504da036400080031c2632048b6925d1b9d02be0018d3f186634d413087d2814b322c08c8d7c811f057c0b28d7480f304cc28780d902f1013e03c808f008e0af40278465042e013c1098079011e135c02380af0149087e27484ed0bda1122052c8630da222dc28788af0ed2183c45980a50c0a1ad411140a5814a303a057c4650c261454057421380f211948bc8ef7226a11d427385e308c1013e03c808f009e084c02342179da210fa109c2bd042610541498d9910c63f72109c2bd0426085c0318bf708223664368843f0ed222da10bc45b057a3bdc89a803d26fa19f42b1849d1dba0d0c21b89cb02ae36644318f8a84270af47688863087e417c0ffc1571a8e216a0c1c6b9026619a203cc0790306023c02382bd082a0a4c0ff8213170a30048b68bde84270af403a816510d63df444484110fa62e0a0ffc08f03fe088c02390f10a1e268470641ff808e023c89a90f103fe0a2409981e083ff125c87889b90f9631d20c1c08f009e084c0c1407988ca01e20c1c08f03fe088c02381831802) (ReplayFast.packedGroup 6 0x45e2069c031000203362328e88818b3cb4018401f803e26aa031c13726f23f7a024c637261900ee35c8269163a3b9c3a884571cce206201cc4c70c8a18dc7ff84951c720114004800f0ae20f142af860f00723da422e8ec315b20bcc2f987a50d0223bc01d86d28073183c28d8ad908ba11d201ac09b156100c60248031007200040318be3006a2fbc12c81f9180e14bc03b4063809200c401c800102e2018c03b852f144245b45ed40978c6e400203bc3c50abe183c5b48e470aed018e0248031007201dc031800102e22fb203bc031009200040b88039012e2fb2024c03100722e245bf8537142a000480887c30f7a1f043ff8e6700ee183c0248e390abe2e041e28e3b008a096c8038b8d0b2a0acc28d860d0d022e14356808f859e0ae203bc031170e00e603b80390002242c878803d226a3bdc24683c5092e047c69c8137011e39146f6800d04b2222c7e3885d052638341df82191f19023e0008617244e11e47c6845d02b213fc706831b0bee11ac25887db0dae47f203bc03921e2058a01cc9fd00720002026c6b11ead00e68789133023e40443e187c10ffe399c01c89f104b6401c7a68c888073185c39f8f8d1912148c63e4031809a023c018859514a6295c01c8c01078a301c307855b1c72157c7ff804505e617cc24c86ed0af100e600e8283129204ec46740358092301a018c08f009a00d400e803922ee1d2c3ab87530ffe09842ca83c50ae2018c307855b1c72157c75f860d1ffe00c402282f30be60a5424c86ed00f611542bc8ff914c5018e00e91770ea2399c3a587570ea61ffc13085950002018c22d8077181602f6358850d0ba501de75a86c500ee2f0c0ae80052041018e82f8ed1178637046054039800205c40318bec806b00d42ca8001078a15c404b860f1c72157c7ff84c715b2002402282f3092a18dc322851b0d0200e43694097803a45dc3a88e670e962ffc28084b105724a2c5104035800205c45f5846b147203c40e2859500b600d45d5802f05d22fb47ff84c70c1e157c56c809701a618dc32282f30a361b4c34040b38c1e3e32058c46b0069013600081c5016201345c440b19f1216540478a15142e2e045c38fff1c72157c307800f0012011417985f30bea1e9401c81f3170615fc35c86890d3a198c5c6860513f1025e01780db0071023e0e28001009b00a401e83a920260f147fd80791c62145c8f389668093185c03184750e7e4c6201dc14b221900e60e28273239a0aba000c003000200e45eb803b0002000c01c8049245a3152024c001000600e401d80491b2e01846d590e109fe28f41858b2f0c362bf457f913b22c2343c14e870e80932d3401dc001000600e45eb8003000200e401d8c5512da36aa01dc001000600e45eb8001000600e46d58daf0076365c8b68a211b1614bc1168a5901ae452c18186b30362343a01dcdab04663f4c4d380271b1621f468740399c6a165400080390076119478b8bd30abe3da43078fff0be63b8c10f9352808f14ec103403b8072011c01d859500022f4c30784791ffe2df42af8e3900c613fc24b87e700622f443a584b10925011e0008e6f17a500ee0008bcc8073000401c838922ae42c408a8f2d1b5207846ce4039800200e401d804721e231446c98b37144100ee000803a808f000401c804721e200a40e2800118a22bd4578801d0fce207489a874f0ea2022406987631cce01246ce813b0d72134c26a84b709520c2c04f80911a15012631e82ae808f00048788d92807300ec30b8f1d007211e4371804709da44d2023c2a31f123a4417582ed0466047c6d287ef1b3900e68028f8918a2312401c8e4b184e4c545568c4c807743c46d440358962140409b899507a2167c8664001806a000c01d804f000100ee000922d007600d402380010006118c5a69169011e01240dd859112050126001808f188a31bc647815f031e025a01dc03b0092000401a8bf300ea02c491680030ae2296c02640b180760004023803500922fcc30880b108be118c03a81db04fa25642e48333102901260598035009200ec01a8027130902ce8c7800081631e04000409589fe2c6201dc047006a00ec00180e913322ed201dc03b004a40cc000403b808e054c01a80030162455c075803b012a04b45da40b1808e02be24680b280f344d42238ef6808f011c0008421008e00d4000807914fa000c5da8149180501e6000922d008d013e8c78c08809302a40018fb31805011e0008463160200d40008047009204bc0e940498006143c6408b4d134231ba023c047006a000402480350002000c03a8b4d009e04540fb870e809f000401a8b4d00ea080400e828305110126001807518f22d341004047808e0e1c2f28bf4808f000401a84631602000c0238c331f6634d2023c075025a00840b08289169a0e5201ace350003000c023804f000200d403c8049015e02c4606850f0006065c5e340b1809e00d40568048815f000c0568bfa809301e401a8001009e011c15e800302aa455c01d80eb015e104402480bd11ca10fc28a850f11d102be0018d6d133234b203cc03508ca01e401581430412031405780470162013c0018c0d000626e46014079815e013c0018bb5009e02bc0018c0d016201e402340bd800602f403c80cc817b02f469f40cd8292384a05ec9b91a6902c6000804f00062fec057c03522ae)) (q (ReplayFast.packedGroup 6 0x3382174c00119510b9e0008cae85cb000465342e380022e4216bc00119490b4e0008caa859f000466942cb8002306a163c00119850b160008b988587000450d42c18002331215fc00117290ae60008c94856700045c942af80023302155c00119690a9e0008c228547000460f429f80022dda14ec00118310a6e0008a6a852f0004656427580023272138c001194109ae0008c2084cb000460e4253800233a2125c00119ad091e0008cf4848b000465f42438002337211bc001196d08be0008cd0844f000465c42258002339210ec001173508660008ce6842f0004675421380022e3a104c00119dd081e0008b9c840b00046784203800232ea100c001182d07e60008ccc83ef000466541f3800232ca0f0c001199d077e0008cf283bb00045d141db8002331a0e5c001143107260008aa4838f000453441bf80022a820dbc8bb118a129442841b388d2470a0d7c00f001202da0d3c18125064dc20cbc0112081050e1308142832308f400a418f81b21e5a0c5c6250d1216020c4c4c109861f3c90a86ad0d860eb48fa836b1ea501ee2cd82bd032a1b4421f88a91f4601ea0bcc1bf22ad05b625e8882815b02b4018416997164c0c5c6416583ba089c060915c82c3118c30f816082c7180c4ec41618b2209ec8f741238c3e16442318e971c7a09dc46f821d06661b1c35e8f810a8a18e409141198b0a04620afc4b10b0a057a0acd0b502b1057e8508dd682b3099496b4149827e44a4488414380ca38b436d40ef81b61894077845b0a3207cc936413d9ce2449c1f541239d2e071410e8015040a0aea08dce1f0c924d042b2409f803204dc04f41198bfe3ef2085c00119d903e63cd8eeb10ed03a69b38eeb0f35037e3aa807481a74ddc41e82950c020b447d68fb4817b0efc7ce8152816304b41729085212902a6046840f0ed9007e35c801e812b010c8b190e9103e190c2788450811f1e6c35c8411011e1ff410687ad07623c52047c6010f361044169408b84c2099c5ed40398c1e3e3401c40458c1e38e42af8ad9220e011422485f305e6131c23c84950e4e15dc2bf81f3012d01ee7c38b4a80ef302c7c18bec80eb44dc3f34063824a25f202dc13110b1015e5558670809f025451e400584c2001201dc52f00ee2fe2018c0e922e900163028a0880070a3c1b74001800a118c01880010006013c8e3805700b62f945c5803b17e2096482981f90e961d44604852f1cce186c870851718060ae4817808e80b70004485804e80af013c002803100ea00ec0ed404f80ae00140188003009d015e02b801d00020014231803100063ce402d8137231e34ea02dc005231e00c400182831c1d015e00080050062000c074918f190d00ee5a68004806b0b1c1f440078a0200ea002c00500620004001800701d23032003c0050062000400180f9238e3cb40668bb517ca2ab45fd400580ae00d402d86ad000a000c0008031021630345f88e710e961d44733808f18063a545e389492685001600180010062042c00e8007032a04645da812314ba288409b89ed1f8e098429a85310e961d3c3a880630eae1d8c73384a909a6027c22984b3096e12d4002808b20c601ec3ea82970ee9016e0018001006200d4485805b1a7e3f1c7098f8d0a2e046a02dc001006200d4485848d1dee015c8b6805b0a2e3e3445e84a7118a1cb431a405b8002242c018800300b60fa46e780b11a3500d602b80310002000c06980a91916242c77b8c33017a321c2f889a70ace323c631850d0a6e00d205ec7310a2e02f2069c003006200045c58f8d1f2a02f61f480d280af037c02b80bd023700c400180010236242c606411b8062000c2468c0d1dee22f409e8e168233000c0188c0c81c3038452c40bd81be046c00081710062000c08c890b17e2302473882610c4a1d4c3a88c110ffe399c05e411981be046c00081710bfa00c4001811902462ed4604826114121894608411980ae037c246800100623bdc8f38143050222f425484a7023223140d386350e4a13e20a1c00100ae11cc0ac8e291dee037c08d848d02e200c41f48149028604f6253856b1189048e018800317e1046e01880031916015c0008b8b190e242c2f8848d2242323a086c1f30735037e02b8478815300c405440578002145c0018031023615c400b85fd09fe015c5c580310002000c06f8c0d147a26f48b68bc717f61d1c5f240df8062000c2cc405780620004001811b0a36015c316890b226a3bdc1f487350ace15b437e805501ce037c0d681b71c3e043431b88e10646123448f8905125a24bc49486931231015e01880010006015a08dc11b09fe000428b851b08ea057c00180311716303400180310ae2116c0008123147a45b452d8bc717ca04f40b6854c82471234091415f80620004001890b08ea0fa40698149891a00c400181231c263f1c69f41238292288409185a1118d0526018800300b637a40588d26828700c4001844317f2487c4f78d3a8237000400180310a2e146c02bc0571716042e0b88c0c80af2db4069817100ae385a069cc8b1902323c63190110fc2148a018ce350061031623188de806300c40008401018a00c423280011e76042c08d80d3044600048e380f917de303c5d98c010f622f8a08dcb450061042e01884651cae00c423280011e76034c8e3848d018a06ba07cc00101d300948ab90130366) (ReplayFast.packedGroup 6 0x5248b1810f00f203d401a813706f900d68b1810f00f23ad409a897d023e00d410341498166458c08540b3a2c603bc08780791d2a145c059826b0be2077c246850d124e05044f48222821f11940a440b381de3a548b1810f0be202cc1388005048d043e00e82610b9a161430090ed0be2145c25f817309f23a548b186a9021e19bc39182ec81df458c077829705c60b4c05985f103ee0b9c19580791392001416b80e105ed07de8b18b17003e183c17340efa2c607dc8e38079050a098409284b7003a019c4c5897d0ea2143473384d30d72242c2b881cb040e0afc0ee80ef05890a168b181f704ff242c19241f7a2c609bc8b1827f060a0c940108f8d021618944d381df03ee143412c898a813f423404f913a84ff458c13f82751f1a02cc2f884010bfa09c418480790b0a1ac409282610f0909fe8b1826f04fb0084046812104c2262c033809f89521d3c3b1809e84df100403c426ba2c6049409b82971d2a0c12087cb4b0d52043a09ac51708e604d45a3916308ca01e40b8810a84cb05c4192423b8cbe1b2a10bc23b03d9033e60280cf1c2a463c70840cf842e2d6c72680fd04ca34dc5ac8031019e320c01482611ba214dc4f74265842e2d6c5ac876f1809097e35686a684af07bc00f8320844f166c0e9c1d30c3618941138c0e84633cb45f14227864a024c0ca80d108e611942898a3d1711074e1038195180e118c0e941ef80060c92049c09316f60654171846503a70344239409385c606540498bbd178618a423c80d18086207c8a493a901a21a52049c093211a1d447338753101a287c51182e31786332491c83f1037619642298457096612d4414939b178e155c0e98bc51f0614c42d0813d102e176414c883d0ce9074e04981d2830f1f4c5ff41478856052c47781470a3607020a3c42b029623bc18780bb035e3a04041896b25450146001829e803701445eb802d00362df4232847308ea14743128bd2805b01445eb802d00362df2016c46500a22f5c1598fdb1e5a426c5e68bcb005a27245ea40df88ca06047ce8e5904920212028c2b3008638e45e9401b856628b45148bd300362f542c2805117b2089c2ff847b030a051c7778bcb179a2f3c152862904fe0aa2038c6f3030e01c2028c05117a207bc5e684690b0a016406f8fe4844f2f440f78bcd00c212c423480590d6243620f7c4b10b0a0acc0f78bd90bfe1b642818043101107be23485850c560acc02c87c70fd211e427f91c280a32f4c312805082c7045402d8f090d2d051e2ff8585056601843918ba7028e3c249b891a5022a0dac7938bce828f1ac402d814280a311d402892f717b1014600e845d0b0a0acc2ff86b121da2f3c02884b7061646945d38005141a2f341188bca80a300742ff90ed179e1ac451682b31452010c28684cd0fc61ffc36d8051179a2f2c21490ba827f105c22081628257101437a40ad88ce00b42c780ad08c2130c48b802d0b1e119c056846109860a3c8cb861b084502b62c786470c8a18ec23382910d82172414782ff232d023e86d86f900e31014042402d8b22119c230802d0c6e19241de84c100e2000c14784670522462c6718009001a023c9ca829108ce4e842e386c70a39023e9d4861b0aa2136c128402d88ce1184016807188ce118413e873b04a207bc0828070805b000c233918b19c6051c00484c5010213ac239400384fa000c0158e2a800709f48d8802d00060aca016c27d236200b416282130042119409582070c3602c4171859114f63964282821c805b09f48d88213272a0acc1c3827d236202c41b9401f805a14dc056801f005a023c12d86010b0a04fc109814f038f060c162413f84b63fda047c0ad06222fcc016801f015a14dc1098aad03320b1479a82e2805b02b4047813f003e02b4016413f803e1194056907f027e14ec17180b1042504fe05682be811f0c4473f82be805b0b1415f825f0266023a00fc01f015a0aca00fc01f08ca04fc038826f003e471c05682130fba00b42328149038e27cc3ee802d13920dba100c22f1392076a0e3c139155a0b1c1c181da803f02b40e38311015a39fc15f80ad044e471c10981c70402089c00f8256844f071c10084b70b0a0aac5f98e7f05ea07cc090901108161ef435892b7055e2cec1134257815a0334162420185ca0c2c1008e7f050a0b5c55682e884030c2c8e382f6803f048400f41c79e5a02b44e482be815b1734056418980ba433203cc29f00f2269c15140b98ff6014203cc29f040201e4151833d226a3bdc2af80b9169a18a423c823304d60154556868b06a20b2a05cc2a7053a27248c7826a80f30a8c48583330402143c013803d226a3bdc0e3829b1c92157c14e82a7139209ac23190e10c360c641328e0b0a3a12c40b0878100f20b2c24181330822095c70f8cdf099e02e411e87e302ae1ebc0c44319804e00f4724829d04023bdc2af82a713920c64135438f9b8a48e21c1c4b102d50006000933e86fb00045434375800223fa1b9c00111350dbe000889e86bb00043c4434f80020f1a1a6c00126650d2e00083a6868f000454d433f80022a7219ec00118250cce0008c1486570004658432580022e7a190c00117410c7e0008cd48637000465e431180022e5a184c00119450c160008c9e8607000464d42f78002324217ac00119250bce0008c9685db000464c42eb8002)))) (q (q (q (ReplayFast.packedGroup 6 0xee405803a80a70dfc5da403b805601e4029801b026200ec10e84b10375014e0158079006a0992028c501060d00ee0158005005a202c03c8131226e1d44733803b058a1ae428784d48077202c1038005005a00ac03c803b226e1d2c717815108ba04c4028897d057d014659e92df1ece0dac1098e61012500ee01d880b064207742ff8585005601e4002802d0d621444028825504d2099c16282bf00a6169c2978165040d014e002802d005601e43fe88011cce1d54924809303d243fc10940518d6200ac03c81310bfe16143c2403b901600ec002802d0b9a00ac03c86b10a2204c41ba82bf04ce14dc501403b901618540ee4035806a0334813918f006a118c13b911901c200ec0b08a4f1b7100ee07080cd006a3a5c15880531c6a0314059803b003601441978a6714be04fc52340e1806a3a5c0298e35018a02cc01d801b0c3e01441978a6714be291c0fa84170db222e2028c051016600ac5c2803b00362e342858053082e38d45c586d908d200d471e836b08c6164423080c5139e2dec8ce8105170610fc099892280a3463c0598bff0076006c070850500a1038601a8277223238f41b5803b0036118c2c884610a8215248fa80931d7244dc75e923680a300d413b859100a1031601a80b30fe638f2059c0c5006b00d405940c58076006c231802b018a285c50a859101f6106c0b0919d08c20dac5c680930976021c288915907ce2de2062c03b0269014601d801b08c611842e484af04bd00ee71a80c5006a0afc161803b03ba1cfc091403b818a0c8401d82c5000a087401a82bf00a21bec36c82771d2e38f44bb83fd066e014c15d825d08261a3c4bf40c5a2de00ec002802b247e03145c28b7b10560382062c005247e252406280e19c6a14047fe87db0fae463c0d98c08807700ec00280c5a31e2ffa01dc035007602ce8c7811e807738d42318665018a038415e80b3231a16cc230918f008600ea062c28d08c6478c146866508c600ac29785410a92031400b86230c1616c4059846101d2285c8fa8b7b1c7a148442a836b090e40b4083832d0dd22de2074c665018a182c23180050c4602cc35285b108c2005c297828d233a3a5c71e837b0a4221541b584c50c7e40b4215830d2546052c0748bc9020e2eda074c9490962140c4ca8bb50db2466446940b380a20774281919d1c7a22d4171894906d60f9c1094035a31e04945fb81610166081c01a80e1969a014a01ac0ef000a118c01685911cb2024c09780ef000a058c4fb874b1c5e1d4c3c785cd057a00b407480e104b2118c6058591082e00d423040e9803603a402940ef97fe2d3408740e981d203ba087c053021e48044fb412f9c6a3022087c131021e006a01ac2d1052a00d2092c02b170e0494097800517fd04960928135839e006a092c665024904be00d812f04c60e1c5a680530822118c0158bff22d210fc0778591121a39640ab4125926a302a087d18f022a252409d816f09362fda077d18f1c6a30248c78e3501de302c2318bff0db21a9445c91dd10d103e6900806681df4634002802d08c616d472c822681c3038460540e984f6218a043c02b00f20014016812d010e2de2070c603181103368c78206816700ac5c340ad8716281204ac4b10efd021e0158115023a3c245bd403ba2260252015c02b007603840568bee807700ac07080cd17e21614232859b08ea17f47968bdb0a6e00ec5d58a0d0d6202cc07e403b8056038401d8f2d17b614dc232847309fe11d42fe814f2396021c2688bbc81c33f6c01d40cd8076119404f40879fb6064a01dc02b06222d1412b402b815a021c1188f2d08ca00ac0668f3b238e001404382bd057e2ea45ef8be723da141c5dd84b9024200ec4ca40cd8056471c002808704ae47b479680cd17c62ea45f28bdf17762f7402e846902bd00ae043801b08ca03a40a791cb0126143c25b802b1e5a2f8c5ee80f917c900ae074802b1c5611940438f2d01c103a679680ef0036119404382bf17c62f7428780e9128e2f92077c01b08ca021c1458ba920fe02c404940e1904a0afa06fc0d911e5027e15a8ee50b2a209485b4087810e02b404f81ef0036119428780e12396037c4e6848d01d623d428e8c070c4a3e92070c1d31f49027e29b8465013e3754043801b015a07347d284730bfa13fc059853704b640443c187c308ae1ffc4db9007176d02ce312848d01e622fa04fc09f08ca02cc4a389c917f502ce12d80870306006a04fc25b010e006c0e38087003611941c38dd5042614dc0cc8372810f1194043809f1d120b1204fd1c708ca02b48f6809f17662f14111814d1e36057479792b2813f00148f691c704b603345d68bbf0512048404f8b4b0c0a14dc23e409fa17218945fb4087870e471c0028465015a021c04f8c011766251c60680b3181e0ebc28186d90c061eac42191da816742e43128c06813f001404391ed247e0e1c8e384650d722ab45d78ba5128e01745da858508d20562043d1c7000a119412b821d04263cec3d881dc806b12bc22f824d049e00441b59291010d00164fd813522c6001418f803505ca09bc046c4b7024a02cc179808d013d02ce4be82c7059e03841884035a2c604d4002810f00f23a54179831f026e25f416382cf134e0c42002d16301de03d408780790166052401a916302e600141024173a2c60df201ac0ef0166) (ReplayFast.packedGroup 6 0x3c15f8053006a0c9401c853700ba1ab400d84271ec203ca00dc053001e00ac03c851b0386006a02ec035001e0c9429b802b00f200ec4bd831080a7003c0158079006a0c9401d831104c200b410e81dd0c0a014c16284b10d62140c926838105c6084c36482bf0a6e4c92029c00f006a0c940ee803b062200ac03c8261005a492c10e4051801e00ac03c8035064a00b410e803b13760c42021d3a906e100260488081010a4844004803f05fa0ff49ae85c2801f00e4015805100a6285c50a8043022a003c5bc805d00d22dfc015803b170200d45c489c91716183c03d4069838a09cc9368315005e08ac10d80bb0186474a02ec02b00a62e1a007c043022a00ac0298051025a048400d800f16f5010e015803500a62e2401d8b81005a2e140288043171616143008469170e00b40158b850a0200e4866805d109621244238b7b0c4a050428e40438056014c0218e39170d014e02980690126022c00e802d00ce1d44733809d1ffa2f7a04ec97d00d1022e01d808a81270144861805304e60074034809d01264aec00d80eb050600e4016803b17d62ebc13088d4812700ec0498bf1178e09f45da4093805a01dc0498baf04fa2f0204ec051218609cc0e28a99273501a601a80ab00d200b401a8c01096202743bf801a813b00b401a8c0108d212c452b837f12923ff428089d70fb501a601a8bb3005a00d4547405180a200b401d8035005601a45c48a17170a2e045c18585096211a40f286010f364a6c77687fd00ba006c7338b7b1bae0dfc5bc406980a2016404e801d0166031403380538262252409d805300d2006a062c02d00761d4c3a587ff253e2fac3cd82888167007404e802d006a3004111813b01f1014601a8051015721146064051908a00b40158c0317f62e2c258813b003a014204ec03b006a28dc4a58bee80d325c41bf83791481014e098801b129204540558823001f444c0b7800f23a100e601c8069005a00d4015809d181a300c5c5801d04c21f4c00d80f90642297c0158b8b026e014c4a4409d806a00ac04e8b89064a295c24680cd005a00d404e8c0100562e24051c01d05050276246809d0b0a01a44e4802d005603145c28b7f096211a40b58b830146006c03c802d00562e1450b837f03122dea051c02d00562e142348505014602ca062c09d00d218044e4802d003a098403b90ed1a2e2f7c9628288813b01a44e4802d0056031404e8b85043a291c066c13112920dfc00d40c5805602ac0628b7f16f204b409081391282006a062c0ab026e252434b882325762ea2055c02b00f204dc109409d88d212c40348601139200ac04e82c3039601e415f8059003a0984876813112920e5c162801b012214bc06d8377021a081a04ec46900d216144e4802b013a2dfc055801b026604745c180b38d922dea055c02b142a285c08a837f16f620ac8be87db0a462e3428d8431037a07040bb80ab05f1027608a81311292006c4b8911302de4e64020803f010a038c1fe839f068501a601c802d007600d40158beb062228e45c0806917de2fc4234809303a201dc5ed8115026203dc09d802f003602440c9816f06ee036c07185c2812700b401d8beb08d200d45f7858500562e044a4802b00762e0402c802d013901de25884690b0a016400e8fe5253e11643aa87bd00ce16942224039816600e400d8077012600b44148186816700e400d8077012600b43e9821c807302cc01a820700721232059c02d073e0e4415b832d20564522049c03b006a0954049832517de3c4c12c8be28127095401d826104ce1624188408787fe04240c6407b8056274403c407780562e1c1c9802d800a00b42878077010e00ac01d8b8100f202cc06680d3171a01ec20b86b101c203147cf8092818b00ac01d8077170202cc002802d00f203147d183c31f3a024a062c0b30d6200ac01d80771702181403c8005076e0f3c7ce88db16f6054c30780c481c3218445783cf11a1034e01180cd805601dc5c340c5805601dc5c5803b170202cc002802d0df64db43f187ff02d24c5c297825b22b22dfa049c02b00ee0014068807880ef02cc03b82610076099c5ed806914720c444a58bed27361dc48a4407780ee008c0598005005a00ec04983111f060772049c0b3000a00b401d801d012603f409880670ea2399c8564093818a117403b8829000a00b40598e710ea2399c3a987ff02623e0c60881431b46155406690951ece024a062c077000a00b4062860f0bfa02cc01d80d301c22fc42c281310d621e12070c005005a3e0c05940d3818a001401680770c1e304428780d2818b0014016847109fe03148ec87530ffe038460880d3816600ec07e8005005a04c40a186af0d6e47643a987ff1c7e2994530880d0f1e135c51e877f0a62024c22984b3102e010c06940e181660014016803b262e3e0c5f840c5905201de0628d9901660014016803b00ed03360598005005a3e0c5f340c580762fb460480c5000a00b40598207019a20043aa8b1b13da2f0c8d28bb0819b02cc30085850b5214bc5278207018a0014016803b1f06302c28a80cd178612fc0c084fd0dd62fe41bc925d038a09cc08982ad0016085a066c005005a47643a88e67040e058c84a40c5800a00b48ec87530ffe2fdc059879b181102ce002802d0a1e00d40158b89064a28f449e8bc4807700d401d880b0649)) (q (ReplayFast.packedGroup 6 0x8e201bc037000102de0078c588167003c6dd40b1801e36da056c00f1b7902ae0078d80810b0214000408181020002041c083000102960c08000814705d4000409d82ee0002049c00f18d102360078c6e8117003c6254089801e31aa03fc25522d6000a03ecf8f000101ee007843f10c607fa03cc001035e02dc94980808007003c001405786d20b72021c0430001014e000804103f6020a028c0010e0a04ac042404f86820cec0c640479efe0002022c317008a1c44383871b13bd0116022870d0e2e2842022c9db0e02277201fc00f07ba2b541ef403d800245249cd90e9103e13c44a9402f90c200bc426403b85c210f410a893a80730cb483e4035a7360002018d149000100be0ce885a805b000401f817d010100ae23184c320850066002801902a5007e003802b000a007c0bc402b800a007c0a980ae803f24f40004019800200147ce936b1f3d003e4058000800706e402b4001803e003c001807900020064098801b0405006600f800f003200ac16983f5044a000c05180788057003c001804f00f1007e00783b30033000400d800f0032438400f80071dee15740079169226a125400080270ae2186c23185910f02120c70f83550159006600c8006803f003c28e820f000d0066007800300f2000403f8038801f003c03c8019021625b400340198002003c03c91c7003e00641018389048900660078079003e00045f98019059e0e2412540198032003c03c80010136096c015818306ba0172015c00f00f2096c1c4801f000e42c40c182ea8033003c03c801f0002119400c8209008e047a00cc01f071201ec003400f801e00640b8802a8033003c0168019057a000407881b5000d00b6000810b0192001a00cc00f0002001c0138019026225f40fe811e8033000401381fd0405003e00c802b001e001c000890b22da07ca007c0190056003c01682ab000e00f4017834d046e423453c82030c0238e4122402f800e44d4000802f00b64b1468b402f80020c540178145122a12fc2b4402d80360002007c00104c2252c00782ab0d920234172402b8032000413f831a8037242c0034019826242343a88e670032000400d8347067e3ff484a8219000e282c14b401b826242343a88e67003200042878f73038642544be9367095e14bc0038027003601f4160401b8002172c8ac82d6803304c484687511cce04c408581950002143c7b981c326ce00e400384af06962454121400f84c2099c163400180320004002800f0405006601580191f4a01e200cc00f04ea0364003801b0002006402282d3097e006406c804505a6143c87f81b10e9e1d443b1877b1cce26a40d2819f09aa02240ae83a102260de4121402b800e003c00080050406003c13a802b0c46187c00d800f000601e487f87510ef60142015c00f04ea1234049802b0c26000428a862b0df6003c002810b040600b4104850f01b202c400f89c9124e23d4169815b023e09b492e402b80020014007802b006a024c102850d0cba13541a587e504061df40188b6d00a601e201ac10b0d620812015c00f04e9006e08a81310115003e0008005013a001c049803500f2006c00786290c4a186c18f831b0076077a007c02b001e00ce4d38006801f000404e803500f2006c0028033055e077c0e481bf03c2003c4d98b6522760fc429c85330ca500ce00d8035000e027400080050166030c019831f0466486c05592fb063a05ec9af40338002001c00d80b30186144401a8079013a024c0028b4d016243fc89d86f105ca036436e8751095e095405280890ef605740198f068187001418d8b4d055502ce00d803500f20274000800501660c6c030800f165e0f42059c03500f2001c04e80930075006e04e803500f2001c049801b12fa02cc3078625005a091c0f08143005208b45b292ef0aa902ce04e8007012600d403c8001003625f4002802b03c200a4116913518e612740768b6506d23ea2015c0230001006e01a80790036027400380932121006e00390f1000e000426b809d012600d403c800512fa00ac1168029048a2db4155908d00c2180453c8d1725de006a055c0b1052d0276000800505ea001c04e8079026202ac1798b6d169a0ae44be83048157001c04e807921e209c477b85570002001417a81310a1e42343a98a3d0efe1ffc17b8453095e1e04182897d027a1e6c15c829524ba0bb204ec003060a007c1c48270806b00c40034001800e000401880788003001c0008303096200d43bf82f4806b0004181803521e209c42f8918f06124c3c182403584ea00060008fc70449000609b8001006a02745a68b6d043225f40ed409da43613fc1198629026e12c44b9899504aa14bc0ea82ef166a457201acfc7045d000615e8fc7000217344d3918f0069024e08a81370117455c03c407b938a07e2034d0f1000d01768ab800680030004112405382520146167818f04090116287811680770a1c87f403980be080c16984d902cd00d61298201043100b601680fd0c520812016c62b0c4a0b3a015c1db000a07ca00dc289000a08da007c4ff21c1001e007803b062200b401a8325000e180419082070b2a0112003c00f005a08740158079006a0c9401d831104c2001c4a4801d01f1001e007803900360b14015800f00f204ec016821d006a0c9400e80068073003c028821280371b242e5814508b6) (ReplayFast.packedGroup 6 0x14401dc03b01b50016054809d0df602ec002851d00761bec28e80a301aa043c022403b8b7a437c3684005802e1bec09e800502ae351c0578125004e043c0c08073017e0324368803301ca041c03e867b007502fe01b80810f0213ac07c4005821a058400240bb8152027407080bb002e02fc33d817c817f043c01b8081017e011404cc1a909d60262087c0170cf205f204cc12508de026205fc03701021bec07c84eb017e005c0be810b8c6218ec36540f9802e05f4073cf0508e502ee07080e70df6147434680db0cbe3b240608e5107aa0f0419680bb035e0564240848a81cf1bec07340a381460492070c0e10df603e400283bf00e604ba07cc0e10df602bc073c12f1d3e01ca057c10d015d038637d80e1003e1472070c48d119222b438688bc81ab1bec06a851d01b7036c45c88b70e0222ba06dc0db11c61c5c46940db8e061c3446840d5800a043405a80cd90d2216c38188668153027437d811701a600f401083cd06c202a4029848d0df6147414040a9803e1bec010803d06c2014a051c6fb0a3a04bc2f58478813b027444a80a311121c2c381870d0e12223c449888d112215d46f180548147006437d8085807a0084042409d8df6027404fc07100a1027600c86fb013e0274444409f813e223c237888d08c61c6c38b80a2813f118c04f88890e321c54051c89102da224a04fc0190df602760b4803d010b0d8402a407180e2087c37784770b8a17ac2798084808f011c008813280e7058c0994005800a01ca04cc24108c101a601480d480c701840b5405d8042196a029c02702ed01360b88173068500f60a580cc8043052c0b340198032006e231918f007900660418021000a006463f80370a0202040a4815d18864acc00d8c308033005c0268037024a02040518571003202740348054803300dc0a48021000a006402e8d7312e6014a02ec01d131614047064019800a00842b88037010205740a08017008200640958175021e051c02e80ef04b2373202ec501256634e200cc037029200640b7404d803a11143e08e67009a00840028037029235cc1eb8053803633f200cc0190082005c01b817502922b4c095404d803a11144ad87c48043005c0108037024a0204051805300ba018c02689af2022050c3e08e670a463ff42b880fd022a146c21881c100d3039c03e4063806e02040ae8149000a024c07c80b108ca3a2c29b900301c101760298021006e0524002805d01f2018c058405d80be014c0108037029201344be801b02bd014e01b80810146049400b81750ae201f2010c01700423cb401b812502ea00cc04080a300a62a1403e4053804200dc0148175024a098400d848d02f2020405181490282005c02982d9025618fc33c809903ae260425089868043008402e804d8106027c08f8037024a0a540a484b1003617c4265804d0fc6203408c806911c1027e01b80810a02005c08f85710036123404e8055035a292204ec17302e2042a041c037004a396c040405d804240443e08e671ffa045402e802120221f047338ffd010614dc1c689c90036132c7a688e080430014010853704b640444e487bd1c5e020c01b81250102057404e809f0036036469a409fa01e27bc61f409d800a1194745809f1a6a403c6ba4021800a00846a98083806e0522010c005006e02040ae80831a2a0084090900f01524aca041c005162600c600b817c8033031404e8084802f005c1c88327006e3ba40408025004e006424a88bb0062451c2518850802f005c018c005092a00c200bc33506020bec1c88083066200dc0408017246a007c0c64017802e4bea05fc4630b721182041c027017d010602080db010505d601480e702e90396072817582ea05da0c3c03701ca010a0c2c01f0307009c01b8ee90ae205f20c0c037004e3ba409290190c7605f20bfc037004e0644041417d806e009c040808302f705e41b28007a026001a0bccfd3000d05de639800680ab015400340e781ce001a06ec0dd000d0396072800682eb08a40034173846a001a0b8c221000d012e0258006804b00940034027804e001a014c029000d00de01b8006828f0cbc0a3407b832a01ea039c07302b505be5fc8d7680e301c435240578cf2015a004c5b7001105b6390869082d7022c629825b189105a61fd816786be03320a6c0d108f102ce5fc814d016503a6280850f01d101c60b68070814b029472c412f921247ec04240a5814a04bc1248084801314942a5400180120002068c0d10001023e047800080e301c40004165919600020a3c1470001058e0cb800082c3069c00040bd85420002039c0bd0001003e007807282bf003c325415987b200020a8c00f1151053e0078712813f027c000414d801e1b320a5c5d70001052688980008287003c0c940fd801e03f2063c0c7000105069d48000827f0bc4000413d830a000209ccf25000104d6931800082673b94000412f9f3a0002095d02d000104a60bf8000824b43a40004123a3a6000208bc00f23b9044e8e18000821f003c0dc410d9f3e0002085ced7000104260078df2820f003c31640fb801e2b8a07cc00f1ab90106020800081ef003c63640f1801e3652077c00f1bcd03ae0078d9281d3003c6c840e3801e3412070c00f1a41036e156800081b30ad400040d3801e10fa066c00f088103260078292818b0ac400040c3801e))) (q (q (ReplayFast.packedGroup 6 0x22f2005c00b018e00140ca80ed06b6007c01b814101024d3c07a8125005e123400a88c5113a222c0008657047e03241c388a3001a0f94015836c801b00041c38345000a10341b683490f4d002e2468005032a049c246812500160904445400b800a0034005884f0336215a005c00d024a00540088409047e0324092800700aa002c08892fb0c4a1cc410883592545003609280d9005e123400f80370102004400281950812056c081810108c211bc003800d04a20f5439e808f0c8a1ed40db402f802a00dc04081250022005c0028195081219e416a80330082016c02c80c9005e1cbc951805d02a500be0928037010200140ca8017006610240308153016a00ba030c0410cf200dc040801700bb04a41b3805480b7004401b8081002a049416a805b0e5e1cb423c405b800600140ca8409254601fc0a94059891a222a019d34100ad00ae3db87ba802b00140ca801f006600ac0148037010212340e2801501fe21749d38004805700dc040806902b100460028151002200fc00f802180022a4461a80370102049400b80cf20461f7c3df817b00523224632918f20223232008c00100420042011c0010021008604a80048023007c0674005803200040108001000a00ac03080370102049400b80111b622be40bd817d005234344f781371fbe2cdc3a880231cce3ff46d34011800a00ac03080370102049400b801100b200a40198af502f5016600080171b1a2b840be8d0313de04dc7ef8b370ea2008c7338ffd1b090046002801d0056018402c8125006e005c29b80d913de004471f87f710024a7c3aa806700b604d4576817d1a11004600b8aff02fa343a002c011007e00dc0408125002e00ac539800502f6314c0148c491392036462a402b802200ac045803f88ca0094296402b805603c48b6803e8057000402280fc8023000400880fd00560116231861f08e900ae015803f815600cc075402b81e2050c07d8aad0062038a008c011006e00ac01f8133008a00c457c8aff003a18048764051804e00dc072813e808b0044015803f00be0114064803315ea00dc0408029024a012600b817a808b0044015803f0276017c1f09230807f00fc022804788ca0094037806d007a05fc0538006808b005c539817d184d00fe04d803d18a62ab4624803318a100f6232802500da055401dc03701020494232802500de01b4120810308c100ae000802188c6463c23a861f1b5900160008037002e0494231808108ea187c581800518ad00460008b4b002236fc8c68222802300446268037010204945758ae702fa05ec2f2802912fa360a008c037010204945758ae7000b00940bd4001800a095402481830001002600b857102f50006004801902a602d400f800504aa011c00080190df604bc16d803b01990026002802b008a000c1bc8255008204e406286fb008e05940978001003200fc0a2800904a214747144009800a00ac00080190df6004400680810042002401e836102ed00260028001005601fc16a8008804300b4010807f06b2359c3188322808b00dc04081410002001412a84630b22171c30d85c9014a1bec04f8781005a00640438103208a00fc33080d3001100ae00c8045000a095400086fb00a20174006802b014200f4010835680bb0144022800504aa000437d81c5005607b401080a080a3011400282550df600a40e280c103e10116014800504aa01447a180450df6071401580c10011014602286fb000a09540e2802b000215cc05040458df600a40228019004101160028255038a3d0c03581768057011c04f86a923710026050800180a2001412a804500321bec00081c500823a3400b8a73006e049401980290102005403482df0012039400f80ca80031bec00b800504aa010402281c500560144746800100660222015c33906760ca4062812324461b42004c1c51c7a0944368810b001202f2000c417000a09540228e8d00321bec015805d01a61b4471e87810002041442d405d805a01040028255008e011400c80170df646741bd8165021608ec36583430cce19ac18981eb020e0172015c00504aa011c37d8e99082e0114746801900f60dec0158153016a216c0388021079238f498581ea805701141bd80190df649b48ac80210b7615cc1d24001822a38f43c0802b233a0e1480b85e503c60002038c3c30772216a028c037010201140148125000a006400b805100c203ec0bd40518d5a1444098908f026244ba022c00504aa0114024c0251c5501160028255008e0114024808d016e006c07b80b92021012600d8045000a095402380190d5a005c37d80030092042c0b585270a260144631807109aa1f8c3f6820b18ba05f400f4071822a04b408e8c291872281c2e583790cd6117c0f34051882e01040028255008e005c12d803719160204301815d00a20454096811d1862310c013809126ba04a2028c51309aa1f8c3f287ed0efa1c7c25581a0808b001412a801b008a1bec02485270216006400b8037024a0204286817d02f6007c006851d124e38a47138250808b1bec024852700321ab4002804507e2018a022c1150df6053c086850d0a3a22f201dc3630079001600c809d0df602a4002827908ca0114038803b0b7a1a7c367865f074900ee022801f0df61194038803b006e043c04c8080807709e437d803a808b119413c86fb0a3a) (ReplayFast.packedGroup 5 0x255404880050086014c886800a800f0024001801b030a006484687511cce001c7fe8d171b4e14dc6c240098032006c0048003010e003484687510ef60224031400d824a00640c2801b00260364074801501de04242588ffd08d200343ed4015824a061400180d904ce02c403b80ac8027000c00d8185003a019c3a88e671ffa345c058853701dd003e01680018002003c31285f10299003e00c800e800f000c043850f000e0192007c07d00fe003c009803915164d3c06180548027004c018801e802701f4000867f0cf60064027851523ce13d2007c571024a01f4034801700e6007c0ba80388013017c001c0030012009c00f400980060004092807d0a2a039c02440038012000c01b800f02663202007c01b024a01f40048003150231fc04980490052272462e4009824a01f401b80251c5608f4041803b20160562001c12500fa000c01480088007049403e81830082036400c8501091a15c4024800f00aa000c05a81530026249a001c07d00fe00640168079009a0d7c617800318a1004e00c80d0801f01f4092801b000212340d580c700ae012c076806d094201ac70f8035012e062c08d40079d4a01c2000c1250002001c2b88016800f00040038015006100060438037001e001c00c8013006600ac63d87d1000204d402c4013810e003c00c807b0052004c09880750ea21dec03885050045004e092807d0032004c024400f824a01f40038019007e00bc007801180520122003c125006e036400c8085007e001c013803d00de0174010812d026a054c008403d80f6096401e80d700aa0834040807b00a220d201ec07b04b2006401e805b139201848c78044807b021c41a81311d4a42ca003c12500fa0204043801900f601240bc80070026003c10680d704b204c401e878d216500fe01f80468113143c038408782ba01f2040c295024901fe01b814080fb00dc040404580320112028ce730079005e00b8050809b005c0264057802e015a001c00301bd000600080ce80f7000407e4079802e04a2039c01700f901c600181a280df000462b406d8006271a035c003138101860008db080bb000461a405b800236ca02cc0011ab501160008dac807b000c166403380023632017c00118c900ae0008d1c802b0004592401380022c0a008c00310b5003e0008a90801b1f5c089400b802601e482681d8800b009c06e81868007060c0028195000600fc01e400380220114000800b002a000c1c3802f091a007c01b8081002200140ca88c506a6003446182c9001e21740a9810101ea228c1f289eb0831003631280f3117e02cc8998bf9003a09641c78dcc80171234002800b0a1e)) (q (ReplayFast.packedGroup 1 0x15c400880030032001c08a8131000a0d3c00040058006006c00c8125000e04dc09880e31a0634344e480d91a1d0006000800f006e006403f8185004e) (ReplayFast.packedGroup 0 0x12500fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29003 : (runProg 6 (evenMask 217) (s29003,get4 s29003 0) p29003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4153 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h46 h72 h85 h98 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u36 Z1818 36)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u104 (R u101 (R u99 Z1985 99) 101) 104)
  have u42 := (R u46 (R u44 (R u34 Z2128 34) 44) 46)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s29003 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z973 91),(R Z5816 u42 42),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1592 91),(R Z6875 u4 4),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2863,(R Z7727 u52 52),Z2863,Z2863⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z4783 u8 8) u72 72),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1133,Z6084,Z1133,Z1133⟩,⟨(R u121 Z2100 121),Z7029,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3052⟩,⟨⟨Z647,Z5071,Z647,Z647⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6346,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 (R u44 Z2436 44) 46),Z7187,(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,Z3267⟩,⟨⟨Z765,(R Z5473 u42 42),Z765,Z765⟩,⟨(R u85 Z1488 85),(R Z6719 u4 4),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R Z2699 u100 100),Z7399,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3495⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3854,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1025,(R Z5966 u4 4),Z1025,Z1025⟩,⟨Z1636,Z6898,Z1636,Z1636⟩,Z2900⟩,⟨⟨(R Z482 u42 42),(R (R Z4838 u8 8) u72 72),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u85 Z1177 85),Z6165,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u44 (R u36 Z2231 36) 44),Z7051,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u46 Z678 46),Z5146,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1356,Z6394,Z1356,Z1356⟩,⟨(R u57 Z2493 57),Z7233,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3291⟩,⟨⟨Z800,(R Z5555 u42 42),Z800,Z800⟩,⟨Z1513,(R Z6746 u4 4),Z1513,Z1513⟩,⟨Z2764,Z7442,Z2764,Z2764⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1072 85),(R Z5988 u4 4),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1657,(R Z6928 u52 52),Z1657,Z1657⟩,(R u121 Z2938 121)⟩,⟨⟨Z511,(R (R (R Z4871 u8 8) u42 42) u72 72),Z511,Z511⟩,⟨Z1205,Z6248,Z1205,Z1205⟩,⟨(R u101 Z2320 101),Z7081,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3193⟩,⟨⟨Z700,Z5190,Z700,Z700⟩,⟨(R u91 Z1392 91),(R Z6520 u52 52),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2574,Z7292,Z2574,Z2574⟩,Z3315⟩,⟨⟨(R Z829 u72 72),(R Z5717 u42 42),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1535,(R Z6774 u4 4),Z1535,Z1535⟩,⟨Z2800,Z7517,Z2800,Z2800⟩,Z3637⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4761 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1111,(R Z6025 u4 4),Z1111,Z1111⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z6956,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,(R u121 Z2974 121)⟩,⟨⟨Z602,(R (R Z4902 u8 8) u72 72),Z602,Z602⟩,⟨Z1238,Z6296,Z1238,Z1238⟩,⟨Z2403,Z7126,Z2403,Z2403⟩,Z3237⟩,⟨⟨Z728,Z5420,Z728,Z728⟩,⟨(R u91 Z1426 91),(R Z6691 u52 52),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u99 Z2630 99),Z7340,(R u99 Z2630 99),(R u99 Z2630 99)⟩,Z3413⟩,⟨⟨Z924,(R Z5792 u42 42),Z924,Z924⟩,⟨Z1552,(R (R Z6802 u4 4) u52 52),Z1552,Z1552⟩,⟨Z2832,Z7641,Z2832,Z2832⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3822,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z982 91),Z5852,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1606,(R (R Z6879 u4 4) u52 52),Z1606,Z1606⟩,⟨Z2886,Z7731,Z2886,Z2886⟩⟩,⟨⟨Z406,(R (R Z4802 u8 8) u72 72),Z406,Z406⟩,⟨Z1137,Z6092,Z1137,Z1137⟩,⟨(R Z2112 u97 97),(R Z7033 u52 52),(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3096⟩,⟨⟨Z660,Z5089,Z660,Z660⟩,⟨Z1330,Z6358,Z1330,Z1330⟩,⟨(R u44 Z2442 44),Z7197,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3271⟩,⟨⟨Z771,(R Z5479 u42 42),Z771,Z771⟩,⟨Z1501,(R Z6728 u4 4),Z1501,Z1501⟩,⟨(R u37 Z2714 37),Z7408,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,(R Z5970 u4 4),Z1029,Z1029⟩,⟨Z1643,Z6903,Z1643,Z1643⟩,(R u104 Z2904 104)⟩,⟨⟨Z488,(R (R Z4846 u8 8) u72 72),Z488,Z488⟩,⟨Z1182,Z6179,Z1182,Z1182⟩,⟨(R u44 (R u36 Z2241 36) 44),Z7057,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,(R u121 Z3144 121)⟩,⟨⟨Z682,(R Z5159 u42 42),Z682,Z682⟩,⟨(R u91 Z1379 91),(R Z6478 u52 52),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2525 121),Z7237,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3298⟩,⟨⟨Z807,Z5592,Z807,Z807⟩,⟨Z1518,(R Z6750 u4 4),Z1518,Z1518⟩,⟨(R Z2776 u38 38),(R Z7483 u52 52),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3596⟩⟩,⟨⟨⟨Z175,(R Z4593 u42 42),Z175,Z175⟩,⟨(R u85 Z1083 85),(R (R Z6013 u4 4) u52 52),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103),Z6932,(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4875 u8 8) u42 42) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1216,Z6276,Z1216,Z1216⟩,⟨(R u46 Z2339 46),(R Z7091 u52 52),(R u46 Z2339 46),(R u46 Z2339 46)⟩,Z3202⟩,⟨⟨Z708,(R Z5281 u42 42),Z708,Z708⟩,⟨(R u27 Z1396 27),Z6526,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2585,(R Z7303 u52 52),Z2585,Z2585⟩,Z3341⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5723 u42 42),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1539,(R Z6778 u4 4),Z1539,Z1539⟩,⟨Z2804,Z7521,Z2804,Z2804⟩,Z3663⟩⟩,⟨⟨⟨Z290,(R (R Z4767 u8 8) u72 72),Z290,Z290⟩,⟨Z1115,Z6030,Z1115,Z1115⟩,⟨(R u37 Z1972 37),Z6977,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z612,Z4914,Z612,Z612⟩,⟨(R Z1250 u72 72),Z6307,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2411,Z7165,Z2411,Z2411⟩,Z3246⟩,⟨⟨Z739,Z5428,Z739,Z739⟩,⟨(R u91 Z1430 91),(R Z6696 u52 52),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2677,(R Z7349 u52 52),Z2677,Z2677⟩,Z3441⟩,⟨⟨Z930,(R Z5800 u42 42),Z930,Z930⟩,⟨(R u27 Z1560 27),(R Z6818 u4 4),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2839,Z7680,Z2839,Z2839⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1012 u4 4) u52 52),Z5872,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨Z1620,(R Z6883 u4 4),Z1620,Z1620⟩,⟨Z2892,(R Z7845 u52 52),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4810 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1141,Z6100,Z1141,Z1141⟩,⟨(R (R Z2167 u98 98) u108 108),Z7037,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R Z3102 u108 108)⟩,⟨⟨(R Z669 u69 69),Z5100,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1347,Z6383,Z1347,Z1347⟩,⟨(R u46 Z2451 46),Z7203,(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3276⟩,⟨⟨Z775,Z5492,Z775,Z775⟩,⟨Z1505,(R Z6732 u4 4),Z1505,Z1505⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7429,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3551⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z1033,(R Z5974 u4 4),Z1033,Z1033⟩,⟨Z1648,Z6914,Z1648,Z1648⟩,(R u121 Z2930 121)⟩,⟨⟨Z498,(R (R Z4853 u8 8) u72 72),Z498,Z498⟩,⟨(R u85 Z1188 85),Z6222,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z7067,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,(R u46 Z3172 46)⟩,⟨⟨(R u46 Z686 46),(R Z5164 u42 42),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1383 91),Z6486,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u34 Z2547 34),(R Z7283 u52 52),(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3304⟩,⟨⟨Z815,Z5641,Z815,Z815⟩,⟨Z1526,(R (R Z6760 u4 4) u52 52),Z1526,Z1526⟩,⟨Z2780,Z7487,Z2780,Z2780⟩,Z3604⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R (R Z4742 u8 8) u42 42) u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z6017 u4 4),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),(R Z6942 u52 52),(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,Z2946⟩,⟨⟨(R u91 Z557 91),(R (R Z4887 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1225 u8 8),Z6283,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z7113,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,(R Z3208 u110 110)⟩,⟨⟨Z718,(R Z5331 u42 42),Z718,Z718⟩,⟨(R u27 Z1400 27),Z6678,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2591 u98 98),Z7309,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3376⟩,⟨⟨Z898,Z5737,Z898,Z898⟩,⟨Z1543,(R Z6788 u4 4),Z1543,Z1543⟩,⟨Z2811,Z7560,Z2811,Z2811⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4772 u8 8) u72 72),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1125 85),Z6042,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u104 (R (R Z2058 u100 100) u103 103) 104),Z6981,(R u104 (R (R Z2058 u100 100) u103 103) 104),(R u104 (R (R Z2058 u100 100) u103 103) 104)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z616 u108 108),Z5001,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1254,(R Z6334 u52 52),Z1254,Z1254⟩,⟨Z2421,(R Z7169 u52 52),Z2421,Z2421⟩,Z3258⟩,⟨⟨Z753,Z5437,Z753,Z753⟩,⟨Z1470,Z6704,Z1470,Z1470⟩,⟨Z2686,(R Z7388 u52 52),Z2686,Z2686⟩,Z3449⟩,⟨⟨Z934,(R Z5807 u42 42),Z934,Z934⟩,⟨(R u27 Z1571 27),(R Z6827 u4 4),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2850,(R Z7684 u52 52),Z2850,Z2850⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3837,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1018,(R Z5958 u4 4),Z1018,Z1018⟩,⟨Z1628,Z6889,Z1628,Z1628⟩,⟨Z2896,(R Z7850 u52 52),Z2896,Z2896⟩⟩,⟨⟨Z455,(R (R Z4819 u8 8) u72 72),Z455,Z455⟩,⟨Z1157,Z6128,Z1157,Z1157⟩,⟨(R u99 Z2207 99),Z7042,(R u99 Z2207 99),(R u99 Z2207 99)⟩,(R u57 Z3112 57)⟩,⟨⟨Z673,(R Z5118 u42 42),Z673,Z673⟩,⟨Z1352,(R Z6387 u52 52),Z1352,Z1352⟩,⟨Z2471,Z7212,Z2471,Z2471⟩,Z3282⟩,⟨⟨Z784,Z5504,Z784,Z784⟩,⟨Z1509,(R Z6737 u4 4),Z1509,Z1509⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7433,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1037,(R Z5984 u4 4),Z1037,Z1037⟩,⟨Z1653,Z6918,Z1653,Z1653⟩,(R u121 Z2934 121)⟩,⟨⟨Z507,(R (R Z4858 u8 8) u72 72),Z507,Z507⟩,⟨Z1194,Z6226,Z1194,Z1194⟩,⟨(R u37 Z2291 37),Z7077,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u46 Z3178 46)⟩,⟨⟨(R u46 Z690 46),Z5177,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u91 Z1388 91),Z6492,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u34 Z2561 34),(R Z7287 u52 52),(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3310⟩,⟨⟨(R Z824 u72 72),(R Z5676 u42 42),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1530,(R Z6764 u4 4),Z1530,Z1530⟩,⟨Z2788,(R Z7508 u52 52),Z2788,Z2788⟩,Z3616⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4755 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1107,(R Z6021 u4 4),Z1107,Z1107⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6947,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u44 Z578 44),(R (R Z4898 u8 8) u72 72),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1231,Z6288,Z1231,Z1231⟩,⟨Z2388,Z7117,Z2388,Z2388⟩,Z3219⟩,⟨⟨(R Z722 u110 110),(R Z5385 u42 42),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u91 Z1422 91),Z6686,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2618 u35 35) u52 52),Z7318,(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,Z3384⟩,⟨⟨Z911,Z5749,Z911,Z911⟩,⟨Z1548,(R Z6792 u4 4),Z1548,Z1548⟩,⟨Z2827,Z7564,Z2827,Z2827⟩,Z3727⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R Z4777 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1129 85),Z6054,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104),Z6990,(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z640,(R Z5025 u42 42),Z640,Z640⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6340,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2432 u103 103),Z7176,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3263⟩,⟨⟨Z759,Z5458,Z759,Z759⟩,⟨(R u85 Z1481 85),(R Z6714 u4 4),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2695,(R Z7393 u52 52),Z2695,Z2695⟩,Z3470⟩,⟨⟨(R u91 Z964 91),(R Z5812 u42 42),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1585 91),(R Z6836 u4 4),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2857 u103 103),(R Z7723 u52 52),(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3818,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z977 91),Z5849,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1596 91),(R Z6876 u4 4),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2868,(R Z7728 u52 52),Z2868,Z2868⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R Z4784 u8 8) u72 72),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1134,(R Z6086 u52 52),Z1134,Z1134⟩,⟨(R u121 Z2102 121),Z7030,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z3074 u52 52)⟩,⟨⟨Z648,Z5072,Z648,Z648⟩,⟨Z1307,Z6348,Z1307,Z1307⟩,⟨(R u46 Z2438 46),Z7188,(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3268⟩,⟨⟨Z766,(R Z5474 u42 42),Z766,Z766⟩,⟨(R u85 Z1493 85),(R Z6720 u4 4),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2700,Z7400,Z2700,Z2700⟩,Z3508⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3858,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1026,(R Z5967 u4 4),Z1026,Z1026⟩,⟨Z1640,Z6899,Z1640,Z1640⟩,(R u104 Z2901 104)⟩,⟨⟨(R Z484 u42 42),(R (R (R Z4840 u8 8) u42 42) u72 72),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u85 Z1178 85),Z6166,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u44 (R u36 Z2232 36) 44),Z7052,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,(R u121 Z3138 121)⟩,⟨⟨Z679,Z5147,Z679,Z679⟩,⟨Z1357,Z6398,Z1357,Z1357⟩,⟨(R u121 Z2516 121),(R Z7234 u52 52),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3292⟩,⟨⟨(R Z801 u8 8),(R Z5556 u42 42),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1514,(R Z6747 u4 4),Z1514,Z1514⟩,⟨Z2768,Z7443,Z2768,Z2768⟩,Z3589⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3888,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u85 Z1073 85),(R Z6009 u4 4),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1658,Z6929,Z1658,Z1658⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4872 u8 8) u42 42) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1206,Z6249,Z1206,Z1206⟩,⟨(R u101 Z2322 101),Z7083,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3195⟩,⟨⟨Z702,Z5191,Z702,Z702⟩,⟨(R u91 Z1393 91),Z6522,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2578,Z7293,Z2578,Z2578⟩,Z3316⟩,⟨⟨(R u65 Z859 65),(R Z5718 u42 42),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1536,(R (R Z6775 u4 4) u52 52),Z1536,Z1536⟩,⟨Z2801,(R Z7518 u52 52),Z2801,Z2801⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4762 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1112,(R Z6026 u4 4),Z1112,Z1112⟩,⟨(R u104 (R u101 Z1934 101) 104),Z6957,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,(R u121 Z2975 121)⟩,⟨⟨Z603,(R (R Z4903 u8 8) u72 72),Z603,Z603⟩,⟨Z1242,Z6304,Z1242,Z1242⟩,⟨Z2404,Z7127,Z2404,Z2404⟩,Z3239⟩,⟨⟨Z732,(R Z5422 u42 42),Z732,Z732⟩,⟨(R u91 Z1427 91),(R Z6692 u52 52),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u99 Z2639 99),Z7341,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3415⟩,⟨⟨Z926,(R Z5796 u42 42),Z926,Z926⟩,⟨Z1553,(R Z6803 u4 4),Z1553,Z1553⟩,⟨Z2833,Z7642,Z2833,Z2833⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,Z5869,Z985,Z985⟩,⟨Z1608,(R (R Z6880 u4 4) u52 52),Z1608,Z1608⟩,⟨(R u104 Z2888 104),Z7732,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4804 u8 8) u42 42) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1138,Z6093,Z1138,Z1138⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z7034,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,(R Z3099 u108 108)⟩,⟨⟨(R Z665 u69 69),Z5090,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1331,Z6359,Z1331,Z1331⟩,⟨Z2445,(R Z7198 u52 52),Z2445,Z2445⟩,Z3273⟩,⟨⟨Z772,(R Z5480 u42 42),Z772,Z772⟩,⟨Z1502,(R Z6729 u4 4),Z1502,Z1502⟩,⟨(R u101 Z2729 101),Z7409,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1030,(R Z5971 u4 4),Z1030,Z1030⟩,⟨Z1644,Z6905,Z1644,Z1644⟩,(R u104 Z2905 104)⟩,⟨⟨Z489,(R (R Z4847 u8 8) u72 72),Z489,Z489⟩,⟨Z1183,Z6186,Z1183,Z1183⟩,⟨(R u44 (R u36 Z2243 36) 44),(R Z7064 u52 52),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,(R u121 Z3150 121)⟩,⟨⟨Z683,(R Z5161 u42 42),Z683,Z683⟩,⟨(R u91 Z1380 91),Z6482,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2529 121),Z7245,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3300⟩,⟨⟨Z809,Z5601,Z809,Z809⟩,⟨Z1521,(R Z6752 u4 4),Z1521,Z1521⟩,⟨(R Z2777 u38 38),(R Z7484 u52 52),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3599⟩⟩,⟨⟨⟨Z181,(R Z4605 u42 42),Z181,Z181⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z6014 u4 4) u52 52),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103),Z6934,(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z4876 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1219,(R Z6280 u52 52),Z1219,Z1219⟩,⟨(R u46 Z2345 46),Z7092,(R u46 Z2345 46),(R u46 Z2345 46)⟩,(R Z3205 u110 110)⟩,⟨⟨Z709,(R Z5283 u42 42),Z709,Z709⟩,⟨(R u27 Z1397 27),Z6530,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2588 u98 98),Z7304,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3372⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5724 u42 42),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1540,(R Z6779 u4 4),Z1540,Z1540⟩,⟨Z2805,(R Z7557 u52 52),Z2805,Z2805⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4769 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1122 85),Z6032,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1973 37),(R Z6978 u52 52),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z613 u108 108),Z4952,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1251 u72 72),Z6308,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2412,Z7166,Z2412,Z2412⟩,Z3247⟩,⟨⟨Z747,Z5431,Z747,Z747⟩,⟨Z1447,(R Z6698 u52 52),Z1447,Z1447⟩,⟨Z2678,Z7350,Z2678,Z2678⟩,Z3443⟩,⟨⟨Z931,(R Z5804 u42 42),Z931,Z931⟩,⟨(R u27 Z1564 27),(R Z6824 u4 4),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2841,Z7681,Z2841,Z2841⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1013 u4 4) u52 52),Z5946,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1621,Z6884,Z1621,Z1621⟩,⟨(R u104 Z2893 104),Z7846,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4811 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1147,Z6112,Z1147,Z1147⟩,⟨(R (R Z2168 u98 98) u110 110),Z7038,(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,(R Z3103 u108 108)⟩,⟨⟨(R Z670 u69 69),(R Z5106 u42 42),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1348,Z6384,Z1348,Z1348⟩,⟨(R u44 Z2454 44),Z7204,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3277⟩,⟨⟨Z776,Z5494,Z776,Z776⟩,⟨Z1506,(R Z6733 u4 4),Z1506,Z1506⟩,⟨(R u101 Z2738 101),(R Z7430 u52 52),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1034,(R Z5975 u4 4),Z1034,Z1034⟩,⟨Z1649,Z6915,Z1649,Z1649⟩,(R u121 Z2931 121)⟩,⟨⟨Z499,(R (R Z4855 u8 8) u72 72),Z499,Z499⟩,⟨(R u85 Z1189 85),Z6223,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z7068,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,Z3173⟩,⟨⟨(R u46 Z687 46),Z5165,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1384 91),Z6489,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u34 Z2551 34),Z7284,(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3306⟩,⟨⟨Z816,Z5660,Z816,Z816⟩,⟨Z1527,(R Z6761 u4 4),Z1527,Z1527⟩,⟨Z2781,Z7488,Z2781,Z2781⟩,Z3613⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4751 u8 8) u72 72),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z6018 u4 4),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1879 37),Z6943,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z558 91),(R (R Z4888 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1227 u8 8),Z6284,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u46 (R (R Z2354 u38 38) u42 42) 46),(R Z7114 u52 52),(R u46 (R (R Z2354 u38 38) u42 42) 46),(R u46 (R (R Z2354 u38 38) u42 42) 46)⟩,(R Z3209 u110 110)⟩,⟨⟨(R Z719 u110 110),Z5341,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u27 Z1401 27),Z6680,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2592 u98 98),Z7315,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3378⟩,⟨⟨Z901,Z5741,Z901,Z901⟩,⟨Z1545,(R (R Z6789 u4 4) u52 52),Z1545,Z1545⟩,⟨Z2815,(R Z7561 u52 52),Z2815,Z2815⟩,Z3697⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4773 u8 8) u72 72),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1126 85),Z6044,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104),Z6987,(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z617 u108 108),(R Z5003 u42 42),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6335 u52 52),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2424,Z7171,Z2424,Z2424⟩,Z3259⟩,⟨⟨Z754,Z5443,Z754,Z754⟩,⟨(R Z1472 u21 21),Z6706,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2688,Z7389,Z2688,Z2688⟩,Z3463⟩,⟨⟨Z935,(R Z5808 u42 42),Z935,Z935⟩,⟨(R u27 Z1572 27),(R Z6828 u4 4),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2853 u103 103),Z7685,(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3839,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1019,(R Z5960 u4 4),Z1019,Z1019⟩,⟨Z1629,Z6890,Z1629,Z1629⟩,⟨(R u104 Z2897 104),(R Z7851 u52 52),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z459,(R (R Z4827 u8 8) u72 72),Z459,Z459⟩,⟨Z1158,Z6158,Z1158,Z1158⟩,⟨(R u99 Z2211 99),Z7048,(R u99 Z2211 99),(R u99 Z2211 99)⟩,(R u57 Z3118 57)⟩,⟨⟨Z674,Z5127,Z674,Z674⟩,⟨Z1353,(R Z6388 u52 52),Z1353,Z1353⟩,⟨(R u104 Z2481 104),Z7213,(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3283⟩,⟨⟨Z789,Z5505,Z789,Z789⟩,⟨Z1510,(R Z6743 u4 4),Z1510,Z1510⟩,⟨Z2753,Z7439,Z2753,Z2753⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1040,(R Z5985 u4 4),Z1040,Z1040⟩,⟨Z1654,Z6920,Z1654,Z1654⟩,(R u121 Z2935 121)⟩,⟨⟨Z508,(R (R (R Z4868 u8 8) u42 42) u72 72),Z508,Z508⟩,⟨Z1199,Z6228,Z1199,Z1199⟩,⟨(R u101 Z2313 101),(R Z7078 u52 52),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3180⟩,⟨⟨(R u46 Z691 46),Z5187,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1389 91),Z6513,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2563 u52 52),(R Z7288 u52 52),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3311⟩,⟨⟨Z826,(R Z5677 u42 42),Z826,Z826⟩,⟨Z1531,(R Z6765 u4 4),Z1531,Z1531⟩,⟨Z2790,Z7509,Z2790,Z2790⟩,Z3620⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4757 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1108,(R Z6022 u4 4),Z1108,Z1108⟩,⟨(R u101 Z1891 101),Z6948,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z592,(R (R Z4899 u8 8) u72 72),Z592,Z592⟩,⟨Z1232,Z6293,Z1232,Z1232⟩,⟨Z2389,Z7123,Z2389,Z2389⟩,Z3232⟩,⟨⟨(R Z723 u110 110),(R Z5386 u42 42),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u91 Z1423 91),Z6688,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2621,Z7319,Z2621,Z2621⟩,Z3386⟩,⟨⟨Z918,Z5750,Z918,Z918⟩,⟨Z1549,(R Z6794 u4 4),Z1549,Z1549⟩,⟨Z2829,Z7638,Z2829,Z2829⟩,Z3742⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z4780 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1130 85),Z6058,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R Z2086 u33 33) u42 42),Z6991,(R (R Z2086 u33 33) u42 42),(R (R Z2086 u33 33) u42 42)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z642,(R Z5027 u42 42),Z642,Z642⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6341,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2433 u103 103),Z7177,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3264⟩,⟨⟨Z760,Z5460,Z760,Z760⟩,⟨(R u85 Z1482 85),(R Z6715 u4 4),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2696 u100 100),(R Z7394 u52 52),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3472⟩,⟨⟨(R u91 Z967 91),(R Z5813 u42 42),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1586 91),(R Z6837 u4 4),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2858 u103 103),Z7724,(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3820,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z979 91),Z5850,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1597 91),(R Z6877 u4 4),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2874,(R Z7729 u52 52),Z2874,Z2874⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z4790 u8 8) u42 42) u72 72),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1135,(R Z6088 u52 52),Z1135,Z1135⟩,⟨(R u121 Z2106 121),(R Z7031 u52 52),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3089⟩,⟨⟨Z654,(R Z5079 u42 42),Z654,Z654⟩,⟨Z1324,Z6354,Z1324,Z1324⟩,⟨(R u46 Z2439 46),Z7190,(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3269⟩,⟨⟨Z768,(R Z5476 u42 42),Z768,Z768⟩,⟨Z1496,(R Z6726 u4 4),Z1496,Z1496⟩,⟨(R u37 Z2703 37),Z7406,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1027,(R Z5968 u4 4),Z1027,Z1027⟩,⟨Z1641,Z6901,Z1641,Z1641⟩,(R u104 Z2902 104)⟩,⟨⟨(R Z485 u42 42),(R (R Z4842 u8 8) u72 72),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1180,Z6167,Z1180,Z1180⟩,⟨(R u44 Z2233 44),Z7054,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u46 Z680 46),(R Z5157 u42 42),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u27 Z1377 27),Z6400,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2519 121),Z7235,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3295⟩,⟨⟨(R Z803 u8 8),Z5587,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1515,(R Z6748 u4 4),Z1515,Z1515⟩,⟨Z2771,(R Z7479 u52 52),Z2771,Z2771⟩,Z3591⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3891,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u85 Z1077 85),(R Z6011 u4 4),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),Z6930,(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4873 u8 8) u42 42) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1210,Z6251,Z1210,Z1210⟩,⟨(R Z2325 u110 110),Z7084,(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3197⟩,⟨⟨Z703,Z5192,Z703,Z703⟩,⟨Z1394,Z6524,Z1394,Z1394⟩,⟨Z2580,Z7295,Z2580,Z2580⟩,Z3317⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z5721 u42 42),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1537,(R Z6776 u4 4),Z1537,Z1537⟩,⟨Z2802,Z7519,Z2802,Z2802⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4765 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1113,(R Z6027 u4 4),Z1113,Z1113⟩,⟨(R u104 (R u101 Z1935 101) 104),Z6958,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,(R u121 Z2976 121)⟩,⟨⟨Z605,Z4910,Z605,Z605⟩,⟨Z1245,Z6305,Z1245,Z1245⟩,⟨Z2406,(R Z7163 u52 52),Z2406,Z2406⟩,Z3240⟩,⟨⟨Z733,Z5424,Z733,Z733⟩,⟨(R u91 Z1428 91),(R Z6693 u52 52),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2642,Z7342,Z2642,Z2642⟩,Z3417⟩,⟨⟨Z927,(R Z5798 u42 42),Z927,Z927⟩,⟨(R u27 Z1554 27),(R Z6804 u4 4),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2834,(R Z7678 u52 52),Z2834,Z2834⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,Z5870,Z989,Z989⟩,⟨Z1614,(R Z6881 u4 4),Z1614,Z1614⟩,⟨Z2890,(R Z7843 u52 52),Z2890,Z2890⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4806 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1139,Z6094,Z1139,Z1139⟩,⟨(R (R (R Z2165 u98 98) u108 108) u110 110),Z7035,(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110)⟩,Z3100⟩,⟨⟨(R Z666 u69 69),Z5091,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1344,Z6381,Z1344,Z1344⟩,⟨(R u46 (R u44 Z2447 44) 46),Z7199,(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,Z3274⟩,⟨⟨Z773,Z5488,Z773,Z773⟩,⟨Z1503,(R Z6730 u4 4),Z1503,Z1503⟩,⟨(R u101 Z2732 101),Z7410,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1031,(R Z5972 u4 4),Z1031,Z1031⟩,⟨Z1646,Z6906,Z1646,Z1646⟩,Z2907⟩,⟨⟨Z496,(R (R (R Z4850 u8 8) u42 42) u72 72),Z496,Z496⟩,⟨(R u85 Z1186 85),Z6188,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 (R Z2246 u42 42) 44),Z7065,(R u44 (R Z2246 u42 42) 44),(R u44 (R Z2246 u42 42) 44)⟩,Z3158⟩,⟨⟨(R u46 Z684 46),(R Z5162 u42 42),(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u91 Z1381 91),Z6484,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2537 u97 97),Z7246,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3301⟩,⟨⟨Z810,Z5606,Z810,Z810⟩,⟨Z1524,(R Z6753 u4 4),Z1524,Z1524⟩,⟨(R Z2778 u38 38),(R Z7485 u52 52),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3602⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4733 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z6015 u4 4) u52 52),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103),Z6935,(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4882 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1222 u8 8),Z6281,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u46 (R (R Z2350 u38 38) u42 42) 46),Z7093,(R u46 (R (R Z2350 u38 38) u42 42) 46),(R u46 (R (R Z2350 u38 38) u42 42) 46)⟩,Z3206⟩,⟨⟨Z711,(R Z5318 u42 42),Z711,Z711⟩,⟨(R u27 Z1398 27),Z6532,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2589,Z7305,Z2589,Z2589⟩,Z3373⟩,⟨⟨Z883,Z5735,Z883,Z883⟩,⟨Z1541,(R Z6781 u4 4),Z1541,Z1541⟩,⟨Z2806,Z7558,Z2806,Z2806⟩,Z3666⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4770 u8 8) u72 72),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u85 Z1123 85),Z6038,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1974 37),Z6979,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z614 u108 108),(R Z4957 u42 42),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1252 u72 72),Z6332,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2414,(R Z7167 u52 52),Z2414,Z2414⟩,Z3251⟩,⟨⟨Z751,Z5432,Z751,Z751⟩,⟨(R Z1468 u21 21),Z6701,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2680,Z7351,Z2680,Z2680⟩,Z3445⟩,⟨⟨Z932,(R Z5805 u42 42),Z932,Z932⟩,⟨(R u27 Z1565 27),(R (R Z6825 u4 4) u52 52),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2843,(R Z7682 u52 52),Z2843,Z2843⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3833,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R (R Z1014 u4 4) u52 52),(R Z5954 u4 4),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1622,Z6886,Z1622,Z1622⟩,⟨Z2894,Z7847,Z2894,Z2894⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4812 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1148,Z6114,Z1148,Z1148⟩,⟨(R (R (R Z2169 u98 98) u108 108) u110 110),Z7039,(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110)⟩,(R u57 Z3106 57)⟩,⟨⟨Z671,Z5115,Z671,Z671⟩,⟨Z1350,(R Z6385 u52 52),Z1350,Z1350⟩,⟨(R u104 Z2469 104),Z7210,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3279⟩,⟨⟨Z777,Z5496,Z777,Z777⟩,⟨Z1507,(R Z6734 u4 4),Z1507,Z1507⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7431,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1035,(R Z5976 u4 4),Z1035,Z1035⟩,⟨Z1651,Z6916,Z1651,Z1651⟩,(R u121 Z2932 121)⟩,⟨⟨Z501,(R (R Z4856 u8 8) u72 72),Z501,Z501⟩,⟨(R u85 Z1190 85),Z6224,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z7070,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,(R u46 Z3174 46)⟩,⟨⟨Z688,Z5171,Z688,Z688⟩,⟨(R u91 Z1385 91),Z6490,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u34 Z2558 34),Z7285,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3307⟩,⟨⟨Z819,Z5661,Z819,Z819⟩,⟨Z1528,(R Z6762 u4 4),Z1528,Z1528⟩,⟨Z2783,Z7501,Z2783,Z2783⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z4752 u8 8) u72 72),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1095,(R Z6019 u4 4),Z1095,Z1095⟩,⟨(R u37 Z1880 37),Z6944,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2948 57)⟩,⟨⟨Z560,(R (R Z4890 u8 8) u72 72),Z560,Z560⟩,⟨Z1228,Z6285,Z1228,Z1228⟩,⟨(R u46 (R (R Z2355 u38 38) u42 42) 46),Z7115,(R u46 (R (R Z2355 u38 38) u42 42) 46),(R u46 (R (R Z2355 u38 38) u42 42) 46)⟩,(R Z3210 u110 110)⟩,⟨⟨(R Z720 u110 110),(R Z5354 u42 42),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u27 Z1403 27),Z6681,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2593 u98 98),(R Z7316 u52 52),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3380⟩,⟨⟨Z908,Z5747,Z908,Z908⟩,⟨Z1546,(R Z6790 u4 4),Z1546,Z1546⟩,⟨Z2821,(R Z7562 u52 52),Z2821,Z2821⟩,Z3701⟩⟩,⟨⟨⟨Z300,(R (R (R Z4775 u8 8) u42 42) u72 72),Z300,Z300⟩,⟨(R u85 Z1127 85),Z6046,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104),(R Z6988 u52 52),(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z618,(R Z5022 u42 42),Z618,Z618⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6336 u52 52),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2429 u103 103),Z7172,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3260⟩,⟨⟨Z755,(R Z5445 u42 42),Z755,Z755⟩,⟨(R u85 Z1475 85),Z6710,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2691,Z7390,Z2691,Z2691⟩,Z3465⟩,⟨⟨Z936,(R Z5809 u42 42),Z936,Z936⟩,⟨(R u91 Z1580 91),(R Z6834 u4 4),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2855 u103 103),Z7686,(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3840,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1021,(R Z5962 u4 4),Z1021,Z1021⟩,⟨Z1634,Z6896,Z1634,Z1634⟩,⟨Z2898,Z7852,Z2898,Z2898⟩⟩,⟨⟨Z480,(R (R (R Z4829 u8 8) u42 42) u72 72),Z480,Z480⟩,⟨(R u85 Z1175 85),Z6160,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u99 Z2214 99),(R Z7049 u52 52),(R u99 Z2214 99),(R u99 Z2214 99)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u46 Z675 46),(R Z5129 u42 42),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1354,Z6390,Z1354,Z1354⟩,⟨(R (R Z2484 u108 108) u110 110),Z7214,(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,Z3288⟩,⟨⟨Z796,Z5540,Z796,Z796⟩,⟨Z1511,(R (R Z6744 u4 4) u52 52),Z1511,Z1511⟩,⟨Z2758,(R Z7440 u52 52),Z2758,Z2758⟩,Z3575⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3882,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u85 Z1069 85),(R Z5986 u4 4),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1655,Z6921,Z1655,Z1655⟩,(R u121 Z2936 121)⟩,⟨⟨Z509,(R (R (R Z4869 u8 8) u42 42) u72 72),Z509,Z509⟩,⟨Z1201,Z6237,Z1201,Z1201⟩,⟨(R u101 Z2316 101),Z7079,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3186⟩,⟨⟨Z698,Z5188,Z698,Z698⟩,⟨(R u91 Z1390 91),Z6515,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2568,(R Z7289 u52 52),Z2568,Z2568⟩,Z3312⟩,⟨⟨(R Z827 u72 72),(R Z5678 u42 42),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1533,(R Z6767 u4 4),Z1533,Z1533⟩,⟨Z2794,Z7510,Z2794,Z2794⟩,Z3632⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R (R Z4759 u8 8) u42 42) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1109,(R Z6023 u4 4),Z1109,Z1109⟩,⟨(R u101 Z1892 101),Z6954,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2955 57)⟩,⟨⟨Z593,(R (R Z4900 u8 8) u72 72),Z593,Z593⟩,⟨Z1234,Z6294,Z1234,Z1234⟩,⟨Z2392,(R Z7124 u52 52),Z2392,Z2392⟩,Z3233⟩,⟨⟨Z724,(R Z5388 u42 42),Z724,Z724⟩,⟨(R u91 Z1424 91),(R Z6689 u52 52),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u99 Z2623 99),Z7338,(R u99 Z2623 99),(R u99 Z2623 99)⟩,Z3388⟩,⟨⟨Z920,Z5751,Z920,Z920⟩,⟨Z1550,(R Z6795 u4 4),Z1550,Z1550⟩,⟨Z2830,(R Z7639 u52 52),Z2830,Z2830⟩,Z3743⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (R Z4781 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1131 85),Z6060,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u121 Z2093 121),(R Z7027 u52 52),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z643,Z5065,Z643,Z643⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6342,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2434 u103 103),Z7185,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3265⟩,⟨⟨Z761,Z5461,Z761,Z761⟩,⟨Z1483,(R Z6716 u4 4),Z1483,Z1483⟩,⟨(R Z2697 u100 100),Z7395,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3475⟩,⟨⟨(R u91 Z970 91),(R Z5814 u42 42),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1590 91),(R Z6838 u4 4),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2859,Z7725,Z2859,Z2859⟩,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3821,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u91 Z980 91),Z5851,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1598 91),(R (R Z6878 u4 4) u52 52),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2882 u40 40) u52 52),Z7730,(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z4800 u8 8) u72 72),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1136,Z6090,Z1136,Z1136⟩,⟨(R u121 Z2109 121),(R Z7032 u52 52),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3093⟩,⟨⟨Z656,Z5088,Z656,Z656⟩,⟨Z1329,Z6357,Z1329,Z1329⟩,⟨(R u44 Z2441 44),Z7191,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3270⟩,⟨⟨Z770,(R Z5478 u42 42),Z770,Z770⟩,⟨Z1500,(R (R Z6727 u4 4) u52 52),Z1500,Z1500⟩,⟨(R u37 Z2712 37),(R Z7407 u52 52),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1028,(R Z5969 u4 4),Z1028,Z1028⟩,⟨Z1642,Z6902,Z1642,Z1642⟩,Z2903⟩,⟨⟨Z486,(R (R Z4843 u8 8) u72 72),Z486,Z486⟩,⟨Z1181,Z6177,Z1181,Z1181⟩,⟨(R u44 (R u36 Z2240 36) 44),Z7056,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u46 Z681 46),(R Z5158 u42 42),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1378 91),Z6450,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2523 121),Z7236,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3296⟩,⟨⟨Z804,(R Z5589 u42 42),Z804,Z804⟩,⟨Z1517,(R Z6749 u4 4),Z1517,Z1517⟩,⟨(R Z2774 u38 38),Z7480,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3593⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z4153 u42 42),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u85 Z1079 85),(R Z6012 u4 4),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u99 Z1811 99),Z6931,(R u99 Z1811 99),(R u99 Z1811 99)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z546 91),(R (R (R Z4874 u8 8) u42 42) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1214,Z6252,Z1214,Z1214⟩,⟨(R u46 Z2332 46),Z7090,(R u46 Z2332 46),(R u46 Z2332 46)⟩,Z3199⟩,⟨⟨Z705,(R Z5213 u42 42),Z705,Z705⟩,⟨(R u27 Z1395 27),Z6525,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2582,Z7296,Z2582,Z2582⟩,Z3339⟩,⟨⟨(R u65 Z866 65),(R Z5722 u42 42),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1538,(R Z6777 u4 4),Z1538,Z1538⟩,⟨Z2803,Z7520,Z2803,Z2803⟩,Z3661⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z4766 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1114,(R Z6028 u4 4),Z1114,Z1114⟩,⟨(R u101 Z1941 101),Z6971,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z608,(R Z4912 u42 42),Z608,Z608⟩,⟨(R Z1248 u72 72),Z6306,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2409,Z7164,Z2409,Z2409⟩,Z3245⟩,⟨⟨Z738,Z5425,Z738,Z738⟩,⟨(R u91 Z1429 91),(R Z6694 u52 52),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2674,Z7348,Z2674,Z2674⟩,Z3420⟩,⟨⟨Z929,(R Z5799 u42 42),Z929,Z929⟩,⟨(R u27 Z1559 27),(R Z6805 u4 4),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2837,Z7679,Z2837,Z2837⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1000,Z5871,Z1000,Z1000⟩,⟨Z1617,(R Z6882 u4 4),Z1617,Z1617⟩,⟨(R u104 Z2891 104),(R Z7844 u52 52),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4809 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1140,Z6098,Z1140,Z1140⟩,⟨(R (R Z2166 u108 108) u110 110),Z7036,(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,(R Z3101 u108 108)⟩,⟨⟨(R Z668 u69 69),(R Z5093 u42 42),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1345,Z6382,Z1345,Z1345⟩,⟨(R u46 (R u44 Z2448 44) 46),Z7200,(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,Z3275⟩,⟨⟨Z774,Z5490,Z774,Z774⟩,⟨Z1504,(R Z6731 u4 4),Z1504,Z1504⟩,⟨(R u101 Z2734 101),Z7423,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,(R Z5973 u4 4),Z1032,Z1032⟩,⟨Z1647,(R Z6913 u52 52),Z1647,Z1647⟩,(R u57 Z2929 57)⟩,⟨⟨Z497,(R (R Z4852 u8 8) u72 72),Z497,Z497⟩,⟨(R u85 Z1187 85),Z6221,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2276,Z7066,Z2276,Z2276⟩,(R u46 Z3166 46)⟩,⟨⟨Z685,(R Z5163 u42 42),Z685,Z685⟩,⟨(R u91 Z1382 91),Z6485,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2541,Z7247,Z2541,Z2541⟩,Z3302⟩,⟨⟨Z813,Z5636,Z813,Z813⟩,⟨Z1525,(R Z6759 u4 4),Z1525,Z1525⟩,⟨(R Z2779 u38 38),Z7486,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3603⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4736 u8 8) u72 72),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z6016 u4 4) u52 52),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),Z6941,(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z555 91),(R (R Z4886 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1224 u8 8),Z6282,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u46 (R (R Z2351 u38 38) u42 42) 46),Z7094,(R u46 (R (R Z2351 u38 38) u42 42) 46),(R u46 (R (R Z2351 u38 38) u42 42) 46)⟩,(R Z3207 u110 110)⟩,⟨⟨Z714,Z5320,Z714,Z714⟩,⟨(R u27 Z1399 27),(R Z6676 u52 52),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2590 u98 98),Z7308,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3375⟩,⟨⟨Z896,Z5736,Z896,Z896⟩,⟨Z1542,(R Z6782 u4 4),Z1542,Z1542⟩,⟨Z2810,Z7559,Z2810,Z2810⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4771 u8 8) u72 72),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u85 Z1124 85),Z6040,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u104 Z2051 104),Z6980,(R u104 Z2051 104),(R u104 Z2051 104)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z615 u108 108),Z4988,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1253 u72 72),(R Z6333 u52 52),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2415,(R Z7168 u52 52),Z2415,Z2415⟩,Z3257⟩,⟨⟨Z752,Z5436,Z752,Z752⟩,⟨(R Z1469 u21 21),Z6702,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2682,Z7352,Z2682,Z2682⟩,Z3446⟩,⟨⟨Z933,(R Z5806 u42 42),Z933,Z933⟩,⟨(R u27 Z1566 27),(R Z6826 u4 4),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2845,(R Z7683 u52 52),Z2845,Z2845⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨Z35,Z3835,Z35,Z35⟩,⟨Z1016,(R Z5956 u4 4),Z1016,Z1016⟩,⟨Z1626,Z6887,Z1626,Z1626⟩,⟨(R u104 Z2895 104),(R Z7849 u52 52),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4817 u8 8) u42 42) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1156,Z6126,Z1156,Z1156⟩,⟨Z2170,Z7041,Z2170,Z2170⟩,(R u57 Z3110 57)⟩,⟨⟨Z672,Z5116,Z672,Z672⟩,⟨Z1351,(R Z6386 u52 52),Z1351,Z1351⟩,⟨(R u104 Z2470 104),(R Z7211 u52 52),(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3280⟩,⟨⟨Z780,Z5498,Z780,Z780⟩,⟨Z1508,(R Z6736 u4 4),Z1508,Z1508⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7432,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1036,(R Z5982 u4 4),Z1036,Z1036⟩,⟨Z1652,Z6917,Z1652,Z1652⟩,(R u121 Z2933 121)⟩,⟨⟨Z506,(R (R Z4857 u8 8) u72 72),Z506,Z506⟩,⟨Z1193,Z6225,Z1193,Z1193⟩,⟨(R u46 (R u37 Z2285 37) 46),Z7071,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,(R u46 Z3175 46)⟩,⟨⟨(R u46 Z689 46),Z5174,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u91 Z1387 91),Z6491,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u34 Z2560 34),Z7286,(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3309⟩,⟨⟨Z822,(R Z5672 u42 42),Z822,Z822⟩,⟨Z1529,(R Z6763 u4 4),Z1529,Z1529⟩,⟨Z2784,Z7507,Z2784,Z2784⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z4753 u8 8) u72 72),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1106,(R Z6020 u4 4),Z1106,Z1106⟩,⟨(R u37 Z1885 37),Z6945,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2950 57)⟩,⟨⟨Z565,(R (R Z4892 u8 8) u72 72),Z565,Z565⟩,⟨Z1229,Z6286,Z1229,Z1229⟩,⟨Z2382,Z7116,Z2382,Z2382⟩,Z3211⟩,⟨⟨(R Z721 u110 110),(R Z5383 u42 42),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1421 91),Z6682,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2594,Z7317,Z2594,Z2594⟩,Z3382⟩,⟨⟨Z910,Z5748,Z910,Z910⟩,⟨Z1547,(R Z6791 u4 4),Z1547,Z1547⟩,⟨Z2824,(R Z7563 u52 52),Z2824,Z2824⟩,Z3706⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z4776 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1128 85),Z6048,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u104 (R (R Z2061 u72 72) u103 103) 104),Z6989,(R u104 (R (R Z2061 u72 72) u103 103) 104),(R u104 (R (R Z2061 u72 72) u103 103) 104)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z621,(R Z5023 u42 42),Z621,Z621⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6338,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2430 u103 103),Z7173,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3262⟩,⟨⟨Z758,Z5457,Z758,Z758⟩,⟨Z1476,(R Z6713 u4 4),Z1476,Z1476⟩,⟨(R Z2694 u100 100),(R Z7392 u52 52),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3469⟩,⟨⟨(R u27 Z945 27),(R Z5811 u42 42),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1584 91),(R (R Z6835 u4 4) u52 52),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2856 u103 103),Z7687,(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3841,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1022,(R Z5965 u4 4),Z1022,Z1022⟩,⟨Z1635,(R Z6897 u52 52),Z1635,Z1635⟩,(R u104 Z2899 104)⟩,⟨⟨(R Z481 u42 42),(R (R Z4832 u8 8) u72 72),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u85 Z1176 85),Z6162,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2219 u108 108),Z7050,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z676,(R Z5139 u42 42),Z676,Z676⟩,⟨Z1355,Z6393,Z1355,Z1355⟩,⟨(R u57 Z2490 57),Z7227,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3290⟩,⟨⟨(R Z799 u8 8),(R Z5552 u42 42),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1512,(R Z6745 u4 4),Z1512,Z1512⟩,⟨Z2760,Z7441,Z2760,Z2760⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1070 85),(R Z5987 u4 4),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1656,Z6927,Z1656,Z1656⟩,(R u121 Z2937 121)⟩,⟨⟨Z510,(R (R (R Z4870 u8 8) u42 42) u72 72),Z510,Z510⟩,⟨Z1203,Z6239,Z1203,Z1203⟩,⟨(R u101 Z2317 101),Z7080,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3188⟩,⟨⟨Z699,Z5189,Z699,Z699⟩,⟨(R u91 Z1391 91),(R Z6518 u52 52),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2571,Z7290,Z2571,Z2571⟩,Z3314⟩,⟨⟨(R Z828 u72 72),Z5696,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1534,(R Z6768 u4 4),Z1534,Z1534⟩,⟨Z2796,Z7511,Z2796,Z2796⟩,Z3635⟩⟩,⟨⟨⟨Z247,(R (R Z4760 u8 8) u72 72),Z247,Z247⟩,⟨Z1110,(R Z6024 u4 4),Z1110,Z1110⟩,⟨(R u101 Z1901 101),(R Z6955 u52 52),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2973 121)⟩,⟨⟨Z596,(R (R Z4901 u8 8) u72 72),Z596,Z596⟩,⟨Z1236,Z6295,Z1236,Z1236⟩,⟨Z2401,Z7125,Z2401,Z2401⟩,Z3234⟩,⟨⟨Z726,(R Z5389 u42 42),Z726,Z726⟩,⟨(R u91 Z1425 91),(R Z6690 u52 52),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u99 Z2626 99),(R Z7339 u52 52),(R u99 Z2626 99),(R u99 Z2626 99)⟩,Z3390⟩,⟨⟨Z921,Z5752,Z921,Z921⟩,⟨Z1551,(R Z6801 u4 4),Z1551,Z1551⟩,⟨Z2831,Z7640,Z2831,Z2831⟩,Z3745⟩⟩,⟨⟨⟨Z326,(R (R Z4782 u8 8) u72 72),Z326,Z326⟩,⟨Z1132,Z6082,Z1132,Z1132⟩,⟨(R u121 Z2096 121),Z7028,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z645,Z5066,Z645,Z645⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6344,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2435,Z7186,Z2435,Z2435⟩,Z3266⟩,⟨⟨Z764,Z5463,Z764,Z764⟩,⟨(R u85 Z1487 85),(R Z6717 u4 4),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2698 u100 100),Z7397,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3493⟩,⟨⟨(R u91 Z971 91),(R Z5815 u42 42),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1591 91),(R (R Z6874 u4 4) u52 52),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2861,Z7726,Z2861,Z2861⟩,Z3816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29003 ok29003)
