import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s38314 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506746634698944) (lf 990888681219424304) (lf 57349)) (node (lf 29140078370853) (lf 1008913530995081268) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821735768159698950) (lf 8855473100950141190230) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584129097) (lf 990868890010025996) (lf 7584129097) (lf 7584129097))) (node (node (lf 927837191354310790) (lf 3506491) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11611185293) (lf 1080989267981631588) (lf 11611185293) (lf 11611185293)) (node (lf 1071978770998018190) (lf 12013649934) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 110621361578709332299202606) (lf 9530114062) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10805780629) (lf 3260783) (lf 10805780629) (lf 10805780629)) (node (lf 1466419) (lf 9298185919634883772444) (lf 1466419) (lf 1466419)) (node (lf 6241869851) (lf 1112497971423395888) (lf 6241869851) (lf 6241869851)) (node (lf 8389566565) (lf 891794095449096212) (lf 8389566565) (lf 8389566565))) (node (node (lf 86441664369572614550765582) (lf 1135014318951071772) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325083) (lf 8486529189186280128556) (lf 12819325083) (lf 12819325083)) (node (lf 53332555735073) (lf 8190993956846249820172) (lf 53332555735073) (lf 53332555735073)) (node (lf 1153060609606910172) (lf 999887084515262496) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 106663500726406) (lf 3162383) (lf 13288210502) (lf 106663500726406)) (node (lf 810742502202319010) (lf 1135014320964337722) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 745551) (lf 9298240002412830916708) (lf 745551) (lf 745551)) (node (lf 8255283307) (lf 8191345237617185357836) (lf 8255283307) (lf 8255283307))) (node (node (lf 10134659219) (lf 3211591) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 7379400274593406222360) (lf 12819243183) (lf 12819243183)) (node (lf 12544308438262509879364) (lf 806241100255068180) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8657969263) (lf 8781541969884674048014) (lf 8657969263) (lf 8657969263))) (node (node (lf 85232590957989897410068490) (lf 3187075) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1098979476296319140) (lf 9150593953745941037086) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725987057693) (lf 16577691740) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298276040562678857908) (lf 738675006653104154) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122608365592719) (lf 1135014319085289502) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575583) (lf 8855464071760653877294) (lf 12953575583) (lf 12953575583)) (node (lf 17248821409) (lf 6051225687487578062860) (lf 17248821409) (lf 17248821409)) (node (lf 9445881521099734106334) (lf 9445804910420125663264) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11208351879) (lf 3277083) (lf 130856782774366) (lf 11208351879)) (node (lf 15503515783) (lf 1026930679290298440) (lf 15503515783) (lf 15503515783)) (node (lf 1679437) (lf 1112477078286237708) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 84671925010446) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 99516339658901) (lf 3375445) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 8412426952121298173980) (lf 1450033) (lf 1450033)) (node (lf 14967038151) (lf 891800691847618592) (lf 14967038151) (lf 14967038151)) (node (lf 132507192107185) (lf 6051252713483388846100) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 51129237069845) (lf 878294296514854936) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564823) (lf 8855337967672552390696) (lf 1564823) (lf 1564823)) (node (lf 8265136760400524181660) (lf 130853897093188) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8523849851) (lf 8117459189826991996954) (lf 8523849851) (lf 8523849851))) (node (node (lf 2214830105) (lf 1144021519011135528) (lf 2214830105) (lf 2214830105)) (node (lf 11806492703664302850080) (lf 8855464081656258527296) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 7852564517) (lf 8191075021639542636556) (lf 7852564517) (lf 7852564517)) (node (lf 70926889590897) (lf 999889283538518052) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1155085) (lf 3457327) (lf 1062958370958999622) (lf 1155085)) (node (lf 12550774947) (lf 1008923977362178134) (lf 12550774947) (lf 12550774947)) (node (lf 5436465223) (lf 135799081926668) (lf 5436465223) (lf 5436465223)) (node (lf 132507057627309) (lf 738668409583337486) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671546515) (lf 3318163) (lf 10671546515) (lf 10671546515)) (node (lf 97318524526761) (lf 9150368772665060474908) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101239449) (lf 98417297096740) (lf 15101239449) (lf 15101239449)) (node (lf 2007251) (lf 7305703368091958116372) (lf 2007251) (lf 2007251))) (node (node (lf 121506840682645) (lf 878294296783290396) (lf 121506840682645) (lf 121506840682645)) (node (lf 8120639513) (lf 9150666016837537234984) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862815) (lf 1112518865231642718) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889492573) (lf 8117360113933724549152) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123708011454621) (lf 878307492130979886) (lf 123708011454621) (lf 123708011454621)) (node (lf 680003) (lf 8855464086054305038408) (lf 680003) (lf 680003)) (node (lf 1108016365720846534) (lf 7305703363693911605260) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 141304358904033) (lf 122057602613296) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 155655) (lf 3195139) (lf 8707854091473201627184) (lf 155655)) (node (lf 88253503491431971867082756) (lf 1116999922052169780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 9298185957018279116896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778593321) (lf 1152998479011282956) (lf 6778593321) (lf 6778593321))) (node (node (lf 3288604687) (lf 3408193) (lf 3288604687) (lf 3288604687)) (node (lf 130304007577765) (lf 1080990367493259366) (lf 130304007577765) (lf 130304007577765)) (node (lf 7584096337) (lf 891811142040076302) (lf 7584096337) (lf 7584096337)) (node (lf 140203773452463) (lf 130851414065166) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1253525) (lf 3359091) (lf 1253525) (lf 1253525)) (node (lf 1532083) (lf 9298275991627431346204) (lf 1532083) (lf 1532083)) (node (lf 14832853203) (lf 999897535378866224) (lf 14832853203) (lf 14832853203)) (node (lf 7852564533) (lf 8191345242015231868948) (lf 7852564533) (lf 7852564533))) (node (node (lf 122606352326811) (lf 878297595452440606) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592315) (lf 9150620983040286703660) (lf 4362592315) (lf 4362592315)) (node (lf 12987084341976450695200) (lf 5903624713299868942348) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70927023726687) (lf 8117459193125526880288) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 2483200005) (lf 3326223) (lf 130855172161606) (lf 2483200005)) (node (lf 1026919682631073957) (lf 963877535526600768) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 99740291233317385855844362) (lf 9298276037806919712880) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 15906726115) (lf 8781650055176219508748) (lf 15906726115) (lf 15906726115))) (node (node (lf 7748434236364146507923) (lf 3162443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403519221927) (lf 9150395792063801491480) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443482325) (lf 990890334245060628) (lf 16443482325) (lf 16443482325)) (node (lf 62129856716849) (lf 1152999578523009038) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 102815008776339) (lf 3416479) (lf 102815008776339) (lf 102815008776339)) (node (lf 516153) (lf 8855473070163815612446) (lf 516153) (lf 516153)) (node (lf 105180088500219139439820828) (lf 16577839214) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 974935) (lf 792718201376342042) (lf 974935) (lf 974935))) (node (node (lf 8191210140627843072142) (lf 878300894658461736) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325179) (lf 9371846808334429126708) (lf 17114325179) (lf 17114325179)) (node (lf 15504023779) (lf 693631313797922828) (lf 15504023779) (lf 15504023779)) (node (lf 9408965512754617893054) (lf 8117360116132747804708) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11342651527) (lf 3440927) (lf 108857020432452) (lf 11342651527)) (node (lf 3825541157) (lf 1135017070347386952) (lf 3825541157) (lf 3825541157)) (node (lf 5436448781) (lf 1112485874379390988) (lf 5436448781) (lf 5436448781)) (node (lf 68726792429613) (lf 6493974567954688507918) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 810733705035423890) (lf 3359063) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 35737416622121) (lf 7822176177757792567324) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101255893) (lf 135800424103968) (lf 15101255893) (lf 15101255893)) (node (lf 132507124990128) (lf 7305631310497920057364) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 51129505521677) (lf 878307490654584856) (lf 51129505521677) (lf 51129505521677)) (node (lf 2023575) (lf 8412670153098246389800) (lf 2023575) (lf 2023575)) (node (lf 9298167940976408625308) (lf 1112511167039520838) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17114833147) (lf 90170691190816) (lf 17114833147) (lf 17114833147))) (node (node (lf 4362346521) (lf 900827139401121836) (lf 4362346521) (lf 4362346521)) (node (lf 106115288670369) (lf 9372026958916594040896) (lf 106115288670369) (lf 106115288670369)) (node (lf 134706081079461) (lf 6493992581253686394892) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889525313) (lf 8781541981979301953572) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 11544002701) (lf 3424565) (lf 8781641079862801956934) (lf 11544002701)) (node (lf 128655344107682) (lf 1117010368419266646) (lf 128655344107682) (lf 128655344107682)) (node (lf 6375989319) (lf 1112518859728715788) (lf 6375989319) (lf 6375989319)) (node (lf 8855504637150434525356) (lf 8781388847497343172622) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7895918115861830975622) (lf 3539297) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849705) (lf 8412616103305648078876) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711950537) (lf 98417297195044) (lf 16711950537) (lf 16711950537)) (node (lf 2023635) (lf 8781442893991406600212) (lf 2023635) (lf 2023635))) (node (node (lf 990879889489084564) (lf 878300893853155356) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 16711622837) (lf 9150449846254446313516) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194654) (lf 1153057310131617900) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 14020102025499227619420) (lf 9445525687243228184608) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8265006124671624773784) (lf 1008913530592428078) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1859779) (lf 9150620998433449492552) (lf 1859779) (lf 1859779)) (node (lf 9076870067985174806694) (lf 8707655913298387664908) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304224751841) (lf 891809487940780080) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 8781713125362212110384) (lf 548883)) (node (lf 95119098552483) (lf 900827140340645946) (lf 95119098552483) (lf 95119098552483)) (node (lf 44535120453701) (lf 9150666047623862812768) (lf 44535120453701) (lf 44535120453701)) (node (lf 8120770601) (lf 8707754992490189996044) (lf 8120770601) (lf 8120770601))) (node (node (lf 5436088333) (lf 3547567) (lf 5436088333) (lf 5436088333)) (node (lf 1433647) (lf 1117024662070427760) (lf 1433647) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 990869989521514510) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9372026984762365821102) (lf 990869989521653774) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12416458905) (lf 3252619) (lf 12416458905) (lf 12416458905)) (node (lf 31339638464533) (lf 9150341752166807830558) (lf 31339638464533) (lf 31339638464533)) (node (lf 16846151899) (lf 1112519961656279088) (lf 16846151899) (lf 16846151899)) (node (lf 16712114389) (lf 87971265249306) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606352326799) (lf 900827138461597726) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228341807) (lf 9372026947921477763116) (lf 4228341807) (lf 4228341807)) (node (lf 141302345490653) (lf 666609715228344332) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457138711704186634616894) (lf 999887084515360800) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764852231) (lf 3375385) (lf 15838576720) (lf 4764852231)) (node (lf 6912598055) (lf 1080969471201927232) (lf 6912598055) (lf 6912598055)) (node (lf 1925325) (lf 135805658841139) (lf 1925325) (lf 1925325)) (node (lf 16846282987) (lf 9445804899425009385484) (lf 16846282987) (lf 16846282987))) (node (node (lf 46731190542357) (lf 3293515) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745419407) (lf 8855337958876459368472) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 738678303241830432) (lf 1761367) (lf 1761367)) (node (lf 70926084186193) (lf 8707863079980758712334) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 981886983952629915) (lf 3383707) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515699) (lf 8486276985408123666472) (lf 1515699) (lf 1515699)) (node (lf 123709890977949) (lf 17181892736) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023639) (lf 108861986488346) (lf 2023639) (lf 2023639))) (node (node (lf 2214846493) (lf 954870334661230632) (lf 2214846493) (lf 2214846493)) (node (lf 1581121) (lf 9298122885732774887482) (lf 1581121) (lf 1581121)) (node (lf 8634112179769926238370) (lf 8781343810401557757964) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841377) (lf 11006509092) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11275534470) (lf 3195173) (lf 130849266335812) (lf 11275534470)) (node (lf 11879653543) (lf 963886881576763476) (lf 11879653543) (lf 11879653543)) (node (lf 7315628109) (lf 98415686483980) (lf 7315628109) (lf 7315628109)) (node (lf 110016824881924623630434348) (lf 8117288046444081840142) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 954862087519273109) (lf 3539287) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 35737416605737) (lf 8855193845887406506012) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101255881) (lf 1062947929088426016) (lf 15101255881) (lf 15101255881)) (node (lf 1007733) (lf 8781370836397368541204) (lf 1007733) (lf 1007733))) (node (node (lf 10478164982626875817996) (lf 1008913529116033048) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 3825639465) (lf 9150593959243499175976) (lf 3825639465) (lf 3825639465)) (node (lf 53332690001951) (lf 135804584968272) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816747) (lf 8191093047033168429088) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357631641) (lf 1026927928967725100) (lf 88521357631641) (lf 88521357631641)) (node (lf 869299194036617376) (lf 8412670170690432434248) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 134155788370084) (lf 738667310071709708) (lf 134155788370084) (lf 134155788370084)) (node (lf 70926620958785) (lf 8707854084876131860516) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 112161730035853) (lf 3359031) (lf 1071978764487606352) (lf 112161730035853)) (node (lf 59926672416805) (lf 1035951072684589152) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989263) (lf 806225706689396750) (lf 6375989263) (lf 6375989263)) (node (lf 1957999) (lf 7305703364793423233038) (lf 1957999) (lf 1957999))) (node (node (lf 1261038683667218452) (lf 3342697) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 132504104607917) (lf 9371846795140289593372) (lf 132504104607917) (lf 132504104607917)) (node (lf 1117015867253227720) (lf 1153057305299779620) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1859763) (lf 122055723565076) (lf 1859763) (lf 1859763))) (node (node (lf 1302559) (lf 954870333855924252) (lf 1302559) (lf 1302559)) (node (lf 12416524441) (lf 8486403088396713525292) (lf 12416524441) (lf 12416524441)) (node (lf 1843297) (lf 5903597691702104670220) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 120957017227296) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1335331) (lf 1116999921649516590) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 9372062992111659581512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040425) (lf 9395896332) (lf 6913040425) (lf 6913040425)) (node (lf 141304224555201) (lf 1062946276330995760) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 14898937924) (lf 1597575)) (node (lf 99517413531813) (lf 1026927929907249210) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646791) (lf 9372081019704308629600) (lf 1646791) (lf 1646791)) (node (lf 13282196226605524254760) (lf 999876089399083020) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 1204243) (lf 3260741) (lf 1204243) (lf 1204243)) (node (lf 11142112670088899641358) (lf 1135043458626453624) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 46734814781461) (lf 1062947927880466446) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584211053) (lf 1152999578522910734) (lf 7584211053) (lf 7584211053))) (node (node (lf 85231410240267290920763402) (lf 3449251) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 93091568007182266614972436) (lf 9371846796239801221150) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1810525) (lf 1466448) (lf 1810525) (lf 1810525)) (node (lf 16980549813) (lf 6493992588950267789338) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014032031887) (lf 1035935127282958366) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341871) (lf 9150422825756193669166) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490593) (lf 8191020978444014092300) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358985919) (lf 8707854082677108604960) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1237127) (lf 3522841) (lf 129757136912476) (lf 1237127)) (node (lf 11745419427) (lf 1144021520621748288) (lf 11745419427) (lf 11745419427)) (node (lf 1794243) (lf 666609714087493644) (lf 1794243) (lf 1794243)) (node (lf 1941613) (lf 666610814739972110) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840616371454885892) (lf 3244369) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040452239) (lf 8855464059666025971736) (lf 16040452239) (lf 16040452239)) (node (lf 12618104419007622332438) (lf 12013797408) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8657969201) (lf 6493947549655459119124) (lf 8657969201) (lf 8657969201))) (node (node (lf 18143888236565) (lf 3506559) (lf 18143888236565) (lf 18143888236565)) (node (lf 2023609) (lf 8412499016312405999656) (lf 2023609) (lf 2023609)) (node (lf 123709890928797) (lf 16576544836) (lf 123709890928797) (lf 123709890928797)) (node (lf 16712114361) (lf 129752707727386) (lf 16712114361) (lf 16712114361))) (node (node (lf 53328528793625) (lf 1035935127954047016) (lf 53328528793625) (lf 53328528793625)) (node (lf 11806492703664705568816) (lf 9371846814931498893376) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7852630117) (lf 720652910756888588) (lf 7852630117) (lf 7852630117)) (node (lf 70927023808577) (lf 130852890460196) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13423149208) (lf 3391789) (lf 1062971565098647620) (lf 13423149208)) (node (lf 12416589993) (lf 1080980471888609364) (lf 12416589993) (lf 12416589993)) (node (lf 14832738445) (lf 891811141905858572) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091621) (lf 6493992582353198022670) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5838725143) (lf 3277149) (lf 5838725143) (lf 5838725143)) (node (lf 4362477609) (lf 7379472334386467536924) (lf 4362477609) (lf 4362477609)) (node (lf 14430052505) (lf 1153009474127421472) (lf 14430052505) (lf 14430052505)) (node (lf 111830139851395718072385586) (lf 8117306064141126238228) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 86322065875085) (lf 1116999920173121560) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362543129) (lf 8855464068462118993960) (lf 4362543129) (lf 4362543129)) (node (lf 105784551419033653416149022) (lf 135805658841168) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2072701) (lf 96767761055776) (lf 2072701) (lf 2072701))) (node (node (lf 123705863954585) (lf 1135014320024813612) (lf 123705863954585) (lf 123705863954585)) (node (lf 9445602264933327044768) (lf 8412724213885960978504) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6913024071) (lf 8781388846397831544844) (lf 6913024071) (lf 6913024071)) (node (lf 141304359002337) (lf 11811717168) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 95668115988614) (lf 3522871) (lf 8781713149551467921500) (lf 95668115988614)) (node (lf 1351139265060642852) (lf 1135030264486920288) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 13893165199) (lf 1112479277443743758) (lf 13893165199) (lf 13893165199)) (node (lf 69826438291503) (lf 8707655914397899292686) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893333) (lf 3309933) (lf 10268893333) (lf 10268893333)) (node (lf 1080961229026328744) (lf 9150593952646429409308) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1117015867253129368) (lf 16577331248) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389599349) (lf 81369229721620) (lf 8389599349) (lf 8389599349))) (node (node (lf 52228882915343) (lf 1035935127148740636) (lf 52228882915343) (lf 52228882915343)) (node (lf 1531963) (lf 8855446056262632734764) (lf 1531963) (lf 1531963)) (node (lf 70925010329681) (lf 639588117464072204) (lf 70925010329681) (lf 70925010329681)) (node (lf 139104664527069) (lf 140748226822176) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1368227) (lf 878307492533633076) (lf 1368227) (lf 1368227)) (node (lf 56630687899719) (lf 9371972926716181774420) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121016393) (lf 130851279847436) (lf 8121016393) (lf 8121016393)) (node (lf 141303419248833) (lf 8117459201921619902512) (lf 141303419248833) (lf 141303419248833)))))) (node (node (node (node (node (lf 155653) (lf 9482770504547611443392) (lf 1062946276331094064) (lf 155653)) (node (lf 55528357437477) (lf 1026927929504596020) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023060679) (lf 9150621006130030886998) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584129065) (lf 999876089398984716) (lf 7584129065) (lf 7584129065))) (node (node (lf 2214715405) (lf 3522875) (lf 2214715405) (lf 2214715405)) (node (lf 15906218149) (lf 1117018065000661092) (lf 15906218149) (lf 15906218149)) (node (lf 6510223439) (lf 16577052686) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735783) (lf 120955809267726) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 101715631349909) (lf 3285391) (lf 101715631349909) (lf 101715631349909)) (node (lf 434227) (lf 8855473069064303984668) (lf 434227) (lf 434227)) (node (lf 8255168603) (lf 98418102501424) (lf 8255168603) (lf 8255168603)) (node (lf 8389566549) (lf 990873288056635412) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357615255) (lf 1144021518205829148) (lf 88521357615255) (lf 88521357615255)) (node (lf 16845856923) (lf 8855464070661142249516) (lf 16845856923) (lf 16845856923)) (node (lf 70925010313249) (lf 8707502790911056789516) (lf 70925010313249) (lf 70925010313249)) (node (lf 1139548161054703836) (lf 1062937480237973536) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1409392645) (lf 3211535) (lf 120959567364166) (lf 1409392645)) (node (lf 1026915284316102818) (lf 1144021520219095098) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 876623) (lf 9372026978707803340900) (lf 876623) (lf 876623)) (node (lf 7449960547) (lf 8707854071681992327180) (lf 7449960547) (lf 7449960547))) (node (node (lf 10403094675) (lf 3227975) (lf 10403094675) (lf 10403094675)) (node (lf 11879702671) (lf 8412490000317058220056) (lf 11879702671) (lf 11879702671)) (node (lf 12544308438262509879316) (lf 98416223354900) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7584211025) (lf 9445624756539425865742) (lf 7584211025) (lf 7584211025))) (node (node (lf 87421711769747) (lf 3219847) (lf 87421711769747) (lf 87421711769747)) (node (lf 1098979476296319124) (lf 8855464062964560855070) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725718556749) (lf 15839158380) (lf 68725718556749) (lf 68725718556749)) (node (lf 991351) (lf 8117306067439661121562) (lf 991351) (lf 991351))) (node (node (lf 8191075032088930599054) (lf 1144021518340046878) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114341567) (lf 8855473078959908634670) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564941984) (lf 84671790792716) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445881521099734106302) (lf 96768029491236) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13355835527) (lf 3326235) (lf 140752387571806) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 1035937878545055816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436448837) (lf 806234502648332300) (lf 5436448837) (lf 5436448837)) (node (lf 68727060930661) (lf 693632412504244238) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117108525703317) (lf 3391829) (lf 117108525703317) (lf 117108525703317)) (node (lf 26941189365801) (lf 9150296715071022415900) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967038103) (lf 891811143248035872) (lf 14967038103) (lf 14967038103)) (node (lf 141303419363505) (lf 6493974571253223391252) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 51129237069837) (lf 878297595049787416) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023615) (lf 9150485872852442087464) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811344028) (lf 135805658841156) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8389615723) (lf 8191246166121964421146) (lf 8389615723) (lf 8389615723))) (node (node (lf 35736342732825) (lf 878300894926897196) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691323553) (lf 8855473088855513284672) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778560549) (lf 8707583855704349605900) (lf 6778560549) (lf 6778560549)) (node (lf 70926889590881) (lf 891802891542118436) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 3020136461) (lf 3309873) (lf 1071965570347958342) (lf 3020136461)) (node (lf 102266259734690) (lf 1026938375871692886) (lf 102266259734690) (lf 102266259734690)) (node (lf 6376005711) (lf 1112510063635562508) (lf 6376005711) (lf 6376005711)) (node (lf 139104127590573) (lf 8117306060842591354894) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429642899) (lf 3375457) (lf 14429642899) (lf 14429642899)) (node (lf 106114751783085) (lf 7084360458003596869660) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711852233) (lf 135800692441124) (lf 16711852233) (lf 16711852233)) (node (lf 2007219) (lf 8117360107336654782484) (lf 2007219) (lf 2007219))) (node (node (lf 121506840682637) (lf 774704900767711243) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526453) (lf 9372026945722454507560) (lf 12953526453) (lf 12953526453)) (node (lf 140202699579551) (lf 1153057309192093790) (lf 140202699579551) (lf 140202699579551)) (node (lf 68727329366109) (lf 8191147090228696973344) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 123708011454617) (lf 900827139535339566) (lf 123708011454617) (lf 123708011454617)) (node (lf 811075) (lf 9150611991234194735176) (lf 811075) (lf 811075)) (node (lf 1108016365720846502) (lf 792710505600253964) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141304358904001) (lf 129754184122416) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 286727) (lf 3318163) (lf 8781641067768174051376) (lf 286727)) (node (lf 88255274378863047984037892) (lf 1135014320561684532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 9371972933313251541088) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121098313) (lf 891789697402585100) (lf 8121098313) (lf 8121098313))) (node (node (lf 5436088335) (lf 3440961) (lf 5436088335) (lf 5436088335)) (node (lf 130304007577741) (lf 1117019164512288870) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298487368) (lf 1112497969141694478) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9372026984762366017742) (lf 140747018862606) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12416393365) (lf 3391859) (lf 12416393365) (lf 12416393365)) (node (lf 1466531) (lf 8264898036627138740254) (lf 1466531) (lf 1466531)) (node (lf 16846135515) (lf 1112511165563125808) (lf 16846135515) (lf 16846135515)) (node (lf 7852433461) (lf 9445723839029763080212) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521357582479) (lf 878300893987373086) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592303) (lf 9371981911925203976236) (lf 4362592303) (lf 4362592303)) (node (lf 12987084341976450596896) (lf 6051198665889813790732) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 69826438225983) (lf 8707755003485306273824) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 4630683653) (lf 3440913) (lf 140750776959046) (lf 4630683653)) (node (lf 1368103) (lf 1008913531800387648) (lf 1368103) (lf 1368103)) (node (lf 1695949) (lf 9372063014101892137072) (lf 1695949) (lf 1695949)) (node (lf 16846266603) (lf 9445732841830971326476) (lf 16846266603) (lf 16846266603))) (node (node (lf 1220629) (lf 3195211) (lf 1220629) (lf 1220629)) (node (lf 105015240155279) (lf 7822284261949826400280) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832803989) (lf 1112510064172433428) (lf 14832803989) (lf 14832803989)) (node (lf 8657969261) (lf 8191345238716696985614) (lf 8657969261) (lf 8657969261))) (node (node (lf 120409073901723) (lf 3441021) (lf 120409073901723) (lf 120409073901723)) (node (lf 466967) (lf 9150620975343705309214) (lf 466967) (lf 466967)) (node (lf 105181121531399715726917660) (lf 17180917811) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2040055) (lf 8191147086930162090010) (lf 2040055) (lf 2040055))) (node (node (lf 8191210140077751713934) (lf 878304193193394216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 9372026952319524274228) (lf 12819226783) (lf 12819226783)) (node (lf 15772459235) (lf 8117261023746805940236) (lf 15772459235) (lf 15772459235)) (node (lf 2105473) (lf 8707655926492527198244) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13490135175) (lf 3473695) (lf 120952453726276) (lf 13490135175)) (node (lf 10920724719606218145828) (lf 1144024264971190283) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 6241755205) (lf 12013633548) (lf 6241755205) (lf 6241755205)) (node (lf 110016824881924623630630988) (lf 87970459942926) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 954848893111279762) (lf 3408215) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3288719401) (lf 8264898035527627112476) (lf 3288719401) (lf 3288719401)) (node (lf 14430150857) (lf 990879885126164512) (lf 14430150857) (lf 14430150857)) (node (lf 1153054011731837104) (lf 720657309608706068) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 51129237020685) (lf 900827138058944536) (lf 51129237020685) (lf 51129237020685)) (node (lf 9076653869361316282518) (lf 8265105207707556298792) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1826911) (lf 1112518863621029958) (lf 1826911) (lf 1826911)) (node (lf 16980599019) (lf 738678304382681120) (lf 16980599019) (lf 16980599019))) (node (node (lf 6509830169) (lf 954870334929666092) (lf 6509830169) (lf 6509830169)) (node (lf 141300197695665) (lf 9298276011418640646208) (lf 141300197695665) (lf 141300197695665)) (node (lf 134156258156770) (lf 90169349013516) (lf 134156258156770) (lf 134156258156770)) (node (lf 70926889394241) (lf 999889283538616356) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13691486349) (lf 3473717) (lf 8707863110767084290118) (lf 13691486349)) (node (lf 128655344124066) (lf 1135024766928781398) (lf 128655344124066) (lf 128655344124066)) (node (lf 7449731143) (lf 1071955127001006092) (lf 7449731143) (lf 7449731143)) (node (lf 9298240007368015970476) (lf 9445471634152094990350) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1253401) (lf 3178857) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 8486403079600620503068) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101141145) (lf 135800692539428) (lf 15101141145) (lf 15101141145)) (node (lf 2056419) (lf 9932668948) (lf 2056419) (lf 2056419))) (node (node (lf 990879889489084556) (lf 878304192388087836) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953526441) (lf 9298023798844391161900) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161129118) (lf 1153052358504087662) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 14020088513050675347548) (lf 10737975328) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1008911880453079196) (lf 1026927929101942830) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 55531042054213) (lf 9371981927318366765128) (lf 55531042054213) (lf 55531042054213)) (node (lf 7584145509) (lf 8781442889593360089100) (lf 7584145509) (lf 7584145509)) (node (lf 141304224751809) (lf 96762392510512) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 13288128580) (lf 77978150488493595035746308)) (node (lf 99517145063587) (lf 954870335869190202) (lf 99517145063587) (lf 99517145063587)) (node (lf 4899528773) (lf 9298240000213807661152) (lf 4899528773) (lf 4899528773)) (node (lf 13282196226605658701896) (lf 8781541968785162420236) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 5436219405) (lf 3178821) (lf 5436219405) (lf 5436219405)) (node (lf 61026184060967) (lf 1135039060579942512) (lf 61026184060967) (lf 61026184060967)) (node (lf 8043744303020015894674) (lf 990890333842407438) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372026984762097385646) (lf 999877188910612494) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1515673) (lf 3375481) (lf 1515673) (lf 1515673)) (node (lf 64324987297813) (lf 9371702681051725103134) (lf 64324987297813) (lf 64324987297813)) (node (lf 14967070875) (lf 1466436) (lf 14967070875) (lf 14967070875)) (node (lf 16712114357) (lf 7305631313796454940698) (lf 16712114357) (lf 16712114357))) (node (node (lf 122608365609119) (lf 954870333990141982) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341791) (lf 9298276000423524368428) (lf 4228341791) (lf 4228341791)) (node (lf 123710025212065) (lf 7305577262904345001996) (lf 123710025212065) (lf 123710025212065)) (node (lf 115457138711701987074490430) (lf 1062937480238071840) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4764917767) (lf 3408153) (lf 15972810832) (lf 4764917767)) (node (lf 11342766243) (lf 1080971125838446656) (lf 11342766243) (lf 11342766243)) (node (lf 1695939) (lf 639588116323221516) (lf 1695939) (lf 1695939)) (node (lf 1958123) (lf 5903624714399380570126) (lf 1958123) (lf 1958123))) (node (node (lf 46732801155093) (lf 3342667) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452263) (lf 9371846792941266337816) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470535) (lf 1112479278651703328) (lf 52232641470535) (lf 52232641470535)) (node (lf 70926084186161) (lf 8781650056275731136526) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 981886983818403986) (lf 3408255) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564857) (lf 8855211866882985787432) (lf 1564857) (lf 1564857)) (node (lf 139103053766869) (lf 108863664209988) (lf 139103053766869) (lf 139103053766869)) (node (lf 2039929) (lf 10335420442) (lf 2039929) (lf 2039929))) (node (node (lf 35736342749213) (lf 963877533915988008) (lf 35736342749213) (lf 35736342749213)) (node (lf 70922862534705) (lf 8855446063959214129210) (lf 70922862534705) (lf 70922862534705)) (node (lf 1876069) (lf 6051252709085342334988) (lf 1876069) (lf 1876069)) (node (lf 70927023841345) (lf 120957285662756) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13423018118) (lf 3309861) (lf 140746078945348) (lf 13423018118)) (node (lf 101716705222821) (lf 1008922877850550356) (lf 101716705222821) (lf 101716705222821)) (node (lf 6241755149) (lf 76973800456204) (lf 6241755149) (lf 6241755149)) (node (lf 110016824868412175078228012) (lf 8191075022739054264334) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1237015) (lf 3178845) (lf 1237015) (lf 1237015)) (node (lf 3288703017) (lf 9150341751067296202780) (lf 3288703017) (lf 3288703017)) (node (lf 16711950551) (lf 1112518861070893088) (lf 16711950551) (lf 16711950551)) (node (lf 958547) (lf 6493992585651732906004) (lf 958547) (lf 958547))) (node (node (lf 88521223397525) (lf 1026927927625547800) (lf 88521223397525) (lf 88521223397525)) (node (lf 3825639449) (lf 9298167911833444024360) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701855) (lf 129754385449040) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816699) (lf 8707601881097975398432) (lf 17114816699) (lf 17114816699))) (node (node (lf 106113677910173) (lf 1035935128222482476) (lf 106113677910173) (lf 106113677910173)) (node (lf 1153027620231119024) (lf 8855392028460266979400) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1099008066820260004) (lf 8117306059743079727116) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926084087873) (lf 8781641061171104284708) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1171471) (lf 3408183) (lf 1071986461069115472) (lf 1171471)) (node (lf 59926672416781) (lf 1080987063388209163) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731087) (lf 806232303759261710) (lf 7449731087) (lf 7449731087)) (node (lf 69826572574823) (lf 792711605111881742) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1261038684137005078) (lf 3178861) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 132504104607913) (lf 8412670146501176623132) (lf 132504104607913) (lf 132504104607913)) (node (lf 1008923978503880856) (lf 11811577904) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1728691) (lf 129752305074196) (lf 1728691) (lf 1728691))) (node (node (lf 18144022454287) (lf 963877533110681628) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622825) (lf 9150485875051465343020) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051153) (lf 6051171644292049518604) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224719085) (lf 122056528871456) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11208532131) (lf 1135014320159031342) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115941660810297348) (lf 9372081006510169096264) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121098343) (lf 120955675049996) (lf 8121098343) (lf 8121098343)) (node (lf 141303956250849) (lf 1071953475719954480) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 1335443) (lf 3260685) (lf 15838576708) (lf 1335443)) (node (lf 125905692598437) (lf 1035935129162006586) (lf 125905692598437) (lf 125905692598437)) (node (lf 647245) (lf 8855473108646722584676) (lf 647245) (lf 647245)) (node (lf 1925227) (lf 1062926485121794060) (lf 1925227) (lf 1925227))) (node (node (lf 1812111379) (lf 3293509) (lf 1812111379) (lf 1812111379)) (node (lf 11142328850567662002214) (lf 1144050657881211000) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 64327672045637) (lf 1071955127135223822) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926084202605) (lf 891790796914212878) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 85232590831888008332066826) (lf 3473785) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101716973625493) (lf 8412724190796216795166) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057755) (lf 974928) (lf 68725987057755) (lf 68725987057755)) (node (lf 16443547861) (lf 90170288537626) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606218076303) (lf 1080950779504255006) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341855) (lf 8265006131814288850990) (lf 8523341855) (lf 8523341855)) (node (lf 17248821469) (lf 8707529812508821061644) (lf 17248821469) (lf 17248821469)) (node (lf 141304358887647) (lf 8707863089876363362336) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1368199) (lf 3162395) (lf 130856648556636) (lf 1368199)) (node (lf 15503515811) (lf 954873085252239432) (lf 15503515811) (lf 15503515811)) (node (lf 1925315) (lf 806225706555179020) (lf 1925315) (lf 1925315)) (node (lf 68727060930667) (lf 7305577264003856629774) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 86321931657363) (lf 3260753) (lf 86321931657363) (lf 86321931657363)) (node (lf 131403384938639) (lf 8855473066865280729112) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248573974) (lf 16577200160) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7583965233) (lf 84672327663636) (lf 7583965233) (lf 7583965233))) (node (node (lf 18143888236557) (lf 3539327) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564851) (lf 8265006128515753967656) (lf 1564851) (lf 1564851)) (node (lf 139103322218653) (lf 135804584968260) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249018041) (lf 140747824168986) (lf 17249018041) (lf 17249018041))) (node (node (lf 4362346527) (lf 1080971124227833896) (lf 4362346527) (lf 4362346527)) (node (lf 11806492703664705568800) (lf 8855446067257749012544) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315693637) (lf 7305631306099873546252) (lf 7315693637) (lf 7315693637)) (node (lf 70927023743073) (lf 140748495257636) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 106507) (lf 3440941) (lf 1071978764487606340) (lf 106507)) (node (lf 828759099802173604) (lf 1117009268907638868) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15906480269) (lf 891789700019830796) (lf 15906480269) (lf 15906480269)) (node (lf 132507057823949) (lf 90169483231246) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671562903) (lf 3162463) (lf 10671562903) (lf 10671562903)) (node (lf 7583703081) (lf 8486276978811053899804) (lf 7583703081) (lf 7583703081)) (node (lf 16711868569) (lf 1112485875990003748) (lf 16711868569) (lf 16711868569)) (node (lf 2023669) (lf 8707601874500905631764) (lf 2023669) (lf 2023669))) (node (node (lf 121506572230805) (lf 1135014318682636312) (lf 121506572230805) (lf 121506572230805)) (node (lf 8120705081) (lf 9150611973642008690728) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424664121374) (lf 140754065293392) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889607277) (lf 792721499911225376) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 123708011454623) (lf 1144021519279570988) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027619828400288) (lf 8855446071655795523656) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6913024039) (lf 9445471633052583362572) (lf 6913024039) (lf 6913024039)) (node (lf 141304359002305) (lf 108863462883376) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 113260302033030) (lf 3359035) (lf 8781713150650979549278) (lf 113260302033030)) (node (lf 11879686309) (lf 1144037463741677664) (lf 11879686309) (lf 11879686309)) (node (lf 16040845519) (lf 806241099852414990) (lf 16040845519) (lf 16040845519)) (node (lf 110621361578709332567834702) (lf 8781442890692871716878) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10268893333) (lf 3342701) (lf 10268893333) (lf 10268893333)) (node (lf 1080969475564880044) (lf 8486529180390187106332) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1117015867118911640) (lf 98418102403120) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8121131109) (lf 990873288056537108) (lf 8121131109) (lf 8121131109))) (node (node (lf 86440483642843358226989070) (lf 1080949679992307723) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1414164371814629402) (lf 9150593961442522431532) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332689952801) (lf 7305550241306580729868) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445872513900345131228) (lf 891800691847757856) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1859747) (lf 900827139937992756) (lf 1859747) (lf 1859747)) (node (lf 98531217821735768226848834) (lf 9372026969911710318676) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121016361) (lf 140746884644876) (lf 8121016361) (lf 8121016361)) (node (lf 9482770506747171700960) (lf 8191246178216592326704) (lf 9482770506747171700960) (lf 9482770506747171700960)))))) (node (node (node (node (node (lf 548869) (lf 9482761497348356702400) (lf 1071953475720052784) (lf 548869)) (node (lf 55528894308389) (lf 1035935128759353396) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044231) (lf 9372026971011221946454) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121000009) (lf 1062926485121695756) (lf 8121000009) (lf 8121000009))) (node (node (lf 3288457229) (lf 3350935) (lf 3288457229) (lf 3288457229)) (node (lf 15906218125) (lf 1135032463510175844) (lf 15906218125) (lf 15906218125)) (node (lf 6510223433) (lf 98415820701710) (lf 6510223433) (lf 6510223433)) (node (lf 132507192058031) (lf 122055320911886) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10805780629) (lf 3309935) (lf 10805780629) (lf 10805780629)) (node (lf 483379) (lf 9150620974244193681436) (lf 483379) (lf 483379)) (node (lf 6376087579) (lf 135801497845808) (lf 6376087579) (lf 6376087579)) (node (lf 8389566517) (lf 999880487445594132) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521357615247) (lf 878294296917508126) (lf 88521357615247) (lf 88521357615247)) (node (lf 1126004372998078618) (lf 9298185928430976794668) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010214945) (lf 8781289767206029213708) (lf 70925010214945) (lf 70925010214945)) (node (lf 1153060609204256988) (lf 1071944679626932256) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 2483134469) (lf 3244303) (lf 122059079008326) (lf 2483134469)) (node (lf 1026919682362613922) (lf 900827140743299136) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 647179) (lf 9150666050922397696102) (lf 647179) (lf 647179)) (node (lf 8255299691) (lf 8781641047976964751372) (lf 8255299691) (lf 8255299691))) (node (node (lf 10403111059) (lf 3293511) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 8486276976612030644248) (lf 16040468655) (lf 16040468655)) (node (lf 12544308434414017740820) (lf 98416223453204) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7584210993) (lf 1062927584633421838) (lf 7584210993) (lf 7584210993))) (node (node (lf 102815008792731) (lf 3375485) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002839869819446395028) (lf 9150611968144450551838) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725718556701) (lf 16577822828) (lf 68725718556701) (lf 68725718556701)) (node (lf 1040503) (lf 8191093043734633545754) (lf 1040503) (lf 1040503))) (node (node (lf 8191210140627843104918) (lf 878296496611885096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325103) (lf 7822284277342989189172) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 693631312992616460) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099733975230) (lf 792723698934480932) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13355901063) (lf 3490077) (lf 140753327095916) (lf 13355901063)) (node (lf 1384489) (lf 1080973874818842696) (lf 1384489) (lf 1384489)) (node (lf 6241787981) (lf 1112479277309526028) (lf 6241787981) (lf 6241787981)) (node (lf 62129722662957) (lf 7305604285601620901902) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 117110136316053) (lf 3490133) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416622125) (lf 6420223628153316507676) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430036119) (lf 1112497970349654048) (lf 14430036119) (lf 14430036119)) (node (lf 141303419347121) (lf 87970862596116) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 18143888187405) (lf 878300893584719896) (lf 18143888187405) (lf 18143888187405)) (node (lf 1368215) (lf 9371846801737359360040) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811278492) (lf 108863664291910) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8389615675) (lf 8781641055673546145818) (lf 8389615675) (lf 8389615675))) (node (node (lf 4362346525) (lf 878304193461829676) (lf 4362346525) (lf 4362346525)) (node (lf 141300197744817) (lf 9150666030031676768320) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930162274341) (lf 8781370831999322030092) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926889590849) (lf 8117459195324550135844) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 81000834017453136196747268) (lf 3375413) (lf 8191345269503022563398) (lf 81000834017453136196747268)) (node (lf 128654538801314) (lf 1035945575126450262) (lf 128654538801314) (lf 128654538801314)) (node (lf 7449747535) (lf 1112511163147206668) (lf 7449747535) (lf 7449747535)) (node (lf 9298240007368016167116) (lf 8191093037137563779086) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671546503) (lf 3490145) (lf 10671546503) (lf 10671546503)) (node (lf 132503030849709) (lf 7379508363183486566428) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295834777) (lf 891811143516471332) (lf 14295834777) (lf 14295834777)) (node (lf 2056439) (lf 8191147083631627206676) (lf 2056439) (lf 2056439))) (node (node (lf 121506572181645) (lf 878296495806578716) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416622761) (lf 8265006130714777223212) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194702) (lf 1071986465699643500) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852675792889672658419804) (lf 8707655924293503942688) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 864779649745649816) (lf 954870335063883822) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1630403) (lf 9371972920119112007752) (lf 1630403) (lf 1630403)) (node (lf 1108012517094375590) (lf 8117360102938608271372) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 141304358772929) (lf 130853695766576) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 548871) (lf 3416479) (lf 8707863098672456384560) (lf 548871)) (node (lf 88255274414891845003001860) (lf 1144021519816441908) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489704943750) (lf 8855473106447699329120) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121098281) (lf 8117459182130410602508) (lf 8121098281) (lf 8121098281))) (node (node (lf 5436219407) (lf 3506497) (lf 5436219407) (lf 5436219407)) (node (lf 130303739076749) (lf 1135033563021803622) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 98415820800014) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 891790796243107854) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12416458905) (lf 3424627) (lf 12416458905) (lf 12416458905)) (node (lf 1466515) (lf 8412471989217083588638) (lf 1466515) (lf 1466515)) (node (lf 14832853147) (lf 1062947930162167856) (lf 14832853147) (lf 14832853147)) (node (lf 16980582645) (lf 9445804903823055896596) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606352326807) (lf 878304192522305566) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592287) (lf 9150666019036560490540) (lf 4362592287) (lf 4362592287)) (node (lf 12987084341976316379168) (lf 6493920523659648335884) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 115457138711704186634747998) (lf 8781541979780278698016) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 4630814725) (lf 3277077) (lf 14764703824) (lf 4630814725)) (node (lf 3154452519) (lf 1026927930309902400) (lf 3154452519) (lf 3154452519)) (node (lf 1679555) (lf 9372081028500401651824) (lf 1679555) (lf 1679555)) (node (lf 1941739) (lf 8781713105571002810380) (lf 1941739) (lf 1941739))) (node (node (lf 29138736029715) (lf 3244363) (lf 29138736029715) (lf 29138736029715)) (node (lf 131404458762415) (lf 8412580072309605793816) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443416725) (lf 806241100657721370) (lf 16443416725) (lf 16443416725)) (node (lf 7584194641) (lf 8781641049076476379150) (lf 7584194641) (lf 7584194641))) (node (node (lf 837756402579759250) (lf 3539325) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 516119) (lf 9371981904228622581790) (lf 516119) (lf 516119)) (node (lf 105181121517887267174711324) (lf 17181335680) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2089207) (lf 8707655920994969059354) (lf 2089207) (lf 2089207))) (node (node (lf 1318945) (lf 878307491728326696) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 9371846811632964010042) (lf 17114325167) (lf 17114325167)) (node (lf 15369789603) (lf 8191048000041778364428) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841401) (lf 8781442902787499622436) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13490266247) (lf 3490079) (lf 122052099571780) (lf 13490266247)) (node (lf 97318121824421) (lf 1144024264971190339) (lf 97318121824421) (lf 97318121824421)) (node (lf 7315497029) (lf 16577036300) (lf 7315497029) (lf 7315497029)) (node (lf 110016824881924623630630956) (lf 720654010268516366) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 954862087250813074) (lf 3424599) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362477615) (lf 8412471988117571960860) (lf 4362477615) (lf 4362477615)) (node (lf 16711868629) (lf 999887084515123232) (lf 16711868629) (lf 16711868629)) (node (lf 140753663541424) (lf 8117288049742616723476) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10477894764999764770828) (lf 954870333587488792) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1515577) (lf 8412724196293774934056) (lf 1515577) (lf 1515577)) (node (lf 53332690034775) (lf 1112519963132674118) (lf 53332690034775) (lf 53332690034775)) (node (lf 16980599003) (lf 7305649331493499338784) (lf 16980599003) (lf 16980599003))) (node (node (lf 53330676293657) (lf 963877534184423468) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197695649) (lf 9372062987713613070400) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099008066820260004) (lf 738667309266403340) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926621089889) (lf 1062939679261327396) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 13691617421) (lf 3506485) (lf 8781650087062056714310) (lf 13691617421)) (node (lf 1417261) (lf 1144031966183538774) (lf 1417261) (lf 1417261)) (node (lf 5302181903) (lf 1112519959240359948) (lf 5302181903) (lf 5302181903)) (node (lf 9298226494919463764140) (lf 96766553096206) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1261025489527685140) (lf 3228009) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106114751766697) (lf 8855337961075482624028) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711950489) (lf 1112518861339328548) (lf 16711950489) (lf 16711950489)) (node (lf 2056403) (lf 9932767252) (lf 2056403) (lf 2056403))) (node (node (lf 990878240020267148) (lf 878307490923020316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526425) (lf 9371810775139363586092) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918370892693662) (lf 1153057310265835630) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224768237) (lf 108862389141536) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1008911880453079192) (lf 1035935128356700206) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 97926681115943860034904130) (lf 9150666034429723279432) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8121016421) (lf 9395798028) (lf 8121016421) (lf 8121016421)) (node (lf 141304224686305) (lf 990888681219326000) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 655428) (lf 1204359)) (node (lf 99517413499043) (lf 963877535123947578) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416071) (lf 9372026976508780085344) (lf 5436416071) (lf 5436416071)) (node (lf 13282160192310947151912) (lf 9445624755439914237964) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 5436219425) (lf 3195205) (lf 5436219425) (lf 5436219425)) (node (lf 61027123601455) (lf 1144046255204073483) (lf 61027123601455) (lf 61027123601455)) (node (lf 1744981) (lf 990869991333789710) (lf 1744981) (lf 1744981)) (node (lf 9372022478413690945710) (lf 1062927584633323534) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1269787) (lf 3408249) (lf 1269787) (lf 1269787)) (node (lf 11363716797751741530148) (lf 8486276979910565527582) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14698569883) (lf 2023492) (lf 14698569883) (lf 14698569883)) (node (lf 16980549861) (lf 8707583863400931000346) (lf 16980549861) (lf 16980549861))) (node (node (lf 87421577519247) (lf 1008913529518686238) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341883) (lf 9372062976718496792620) (lf 8523341883) (lf 8523341883)) (node (lf 17248821471) (lf 666609716033650700) (lf 17248821471) (lf 17248821471)) (node (lf 141304358985967) (lf 1071944679627030560) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4765048839) (lf 3424537) (lf 17180917840) (lf 4765048839)) (node (lf 11745435815) (lf 1116999922857476160) (lf 11745435815) (lf 11745435815)) (node (lf 1794255) (lf 806222408020246540) (lf 1794255) (lf 1794255)) (node (lf 1925347) (lf 6051198666989325418510) (lf 1925347) (lf 1925347))) (node (node (lf 46732801187861) (lf 3178833) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226767) (lf 8486511163792654336024) (lf 12819226767) (lf 12819226767)) (node (lf 52232641372183) (lf 806241101060374560) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129722499121) (lf 9445732842930482954254) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 981886983952621714) (lf 3441023) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515687) (lf 9150359772062875484200) (lf 1515687) (lf 1515687)) (node (lf 139103053766813) (lf 135802974158916) (lf 139103053766813) (lf 139103053766813)) (node (lf 13872528070710259515448) (lf 120956614574106) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 2214846489) (lf 1008913530189774888) (lf 2214846489) (lf 2214846489)) (node (lf 70922862469153) (lf 9298167921729048674362) (lf 70922862469153) (lf 70922862469153)) (node (lf 6778806341) (lf 6493974566855176880140) (lf 6778806341) (lf 6778806341)) (node (lf 70927023808625) (lf 122056797306916) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 13423149190) (lf 3424553) (lf 999920069864292420) (lf 13423149190)) (node (lf 11879653541) (lf 1026937276360065108) (lf 11879653541) (lf 11879653541)) (node (lf 7315496973) (lf 135799081828364) (lf 7315496973) (lf 7315496973)) (node (lf 110016824881924623227781164) (lf 8781370833098833657870) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 2080579607) (lf 3195229) (lf 2080579607) (lf 2080579607)) (node (lf 4362477613) (lf 9297915703657241051164) (lf 4362477613) (lf 4362477613)) (node (lf 15101255833) (lf 1071944679626792992) (lf 15101255833) (lf 15101255833)) (node (lf 958515) (lf 738671707312914452) (lf 958515) (lf 958515))) (node (node (lf 88521223397517) (lf 1035935126880305176) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120639541) (lf 9371954888128416448552) (lf 8120639541) (lf 8120639541)) (node (lf 69825364418591) (lf 135805524607056) (lf 69825364418591) (lf 69825364418591)) (node (lf 16846119099) (lf 8781388857392947822624) (lf 16846119099) (lf 16846119099))) (node (node (lf 123705863954589) (lf 1080971124496269356) (lf 123705863954589) (lf 123705863954589)) (node (lf 1153027620231119008) (lf 9371900862525073948744) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 134156258156708) (lf 8191093036038052151308) (lf 134156258156708) (lf 134156258156708)) (node (lf 141304359002361) (lf 8707863092075386617892) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 3154370575) (lf 3424567) (lf 1153052355081388112) (lf 3154370575)) (node (lf 59926403915789) (lf 1080987068958376032) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972615) (lf 806234502782550030) (lf 14966972615) (lf 14966972615)) (node (lf 62129856897071) (lf 8117360104038119899150) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1261038684137005076) (lf 3195245) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 864788446912544936) (lf 9150539909450900865052) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1117015867253227672) (lf 12013928496) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9224480056518695862450) (lf 130851816718356) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52229017165851) (lf 1008913529384468508) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622809) (lf 9371846803936382615596) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329693) (lf 6493893502061884063756) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719069) (lf 129753110380576) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1351843) (lf 1144021519413788718) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 9150593983432754987092) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584145481) (lf 122055186694156) (lf 7584145481) (lf 7584145481)) (node (lf 141303956250817) (lf 1153018270220582960) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 1597587) (lf 3293453) (lf 15972810820) (lf 1597587)) (node (lf 125906229469349) (lf 1080971125435793466) (lf 125906229469349) (lf 125906229469349)) (node (lf 745549) (lf 9150621013826612281444) (lf 745549) (lf 745549)) (node (lf 7449976939) (lf 1071933684510752780) (lf 7449976939) (lf 7449976939))) (node (node (lf 1812127763) (lf 3342661) (lf 1812127763) (lf 1812127763)) (node (lf 91277957943850287122137102) (lf 1144052856904466556) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132995510293) (lf 1112519959374577678) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856946257) (lf 8117459183229922230286) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 85232590957989897477251082) (lf 3506553) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 134702322458773) (lf 8486511167091189219358) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725987057749) (lf 2023504) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443547829) (lf 738675005847797786) (lf 16443547829) (lf 16443547829))) (node (node (lf 122608365592731) (lf 1080971123556745246) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575611) (lf 9371846805035894243374) (lf 12953575611) (lf 12953575611)) (node (lf 15101304993) (lf 8781316788803793485836) (lf 15101304993) (lf 15101304993)) (node (lf 141304358887615) (lf 8781650066171335786528) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1630343) (lf 3195163) (lf 140752253354076) (lf 1630343)) (node (lf 11745419399) (lf 963880284506996808) (lf 11745419399) (lf 11745419399)) (node (lf 1925339) (lf 1112470481216372748) (lf 1925339) (lf 1925339)) (node (lf 68726792478821) (lf 666610815545278478) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 99516071190675) (lf 3293521) (lf 99516071190675) (lf 99516071190675)) (node (lf 131404458745999) (lf 9372026936926361485336) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134471) (lf 98417028661280) (lf 14430134471) (lf 14430134471)) (node (lf 70926083956785) (lf 693635711039127572) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 51129505521691) (lf 878287699444989976) (lf 51129505521691) (lf 51129505521691)) (node (lf 1466535) (lf 8412616109902717845544) (lf 1466535) (lf 1466535)) (node (lf 139103053717661) (lf 129754385449028) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315284664) (lf 84667764604954) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6509830175) (lf 1116999921246863400) (lf 6509830175) (lf 6509830175)) (node (lf 11806492703664705503264) (lf 9298167925027583557696) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7315693605) (lf 720652911562194956) (lf 7315693605) (lf 7315693605)) (node (lf 70927023743041) (lf 90165322743844) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 122891) (lf 3408175) (lf 1153051255569743940) (lf 122891)) (node (lf 12550791341) (lf 1135023667417153620) (lf 12550791341) (lf 12550791341)) (node (lf 129757137707148) (lf 1112497969007476748) (lf 129757137707148) (lf 129757137707148)) (node (lf 132507057823917) (lf 738668408778031118) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268893319) (lf 3211615) (lf 10268893319) (lf 10268893319)) (node (lf 7583834161) (lf 7379481341585722294300) (lf 7583834161) (lf 7583834161)) (node (lf 15101239497) (lf 12013830180) (lf 15101239497) (lf 15101239497)) (node (lf 2056437) (lf 96766955749396) (lf 2056437) (lf 2056437))) (node (node (lf 121506572230797) (lf 1144021517937393688) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825541145) (lf 8855473075661373751336) (lf 3825541145) (lf 3825541145)) (node (lf 105785658228184424395685918) (lf 1112511168515915868) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 68727732019293) (lf 7305703374689027883040) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 106113677893785) (lf 878300895061114926) (lf 106113677893785) (lf 106113677893785)) (node (lf 565315) (lf 9371954905720602493000) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 96766418878476) (lf 7449927751) (lf 7449927751)) (node (lf 141304358969585) (lf 11811815472) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 113261375774854) (lf 3391803) (lf 9445804944504986124382) (lf 113261375774854)) (node (lf 11879686285) (lf 1035953271707844708) (lf 11879686285) (lf 11879686285)) (node (lf 14966972559) (lf 1112485874513608718) (lf 14966972559) (lf 14966972559)) (node (lf 110620845065368920025317422) (lf 9530015758) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805780631) (lf 3211631) (lf 10805780631) (lf 10805780631)) (node (lf 1080969475564880040) (lf 8855464061865049227292) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1794139) (lf 135801497747504) (lf 1794139) (lf 1794139)) (node (lf 8121131093) (lf 1062930883168206868) (lf 8121131093) (lf 8121131093))) (node (node (lf 86441664369572614550798358) (lf 1080971123422527516) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1414197357364863026) (lf 9298167914032467279916) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 70925010329633) (lf 639588118269378572) (lf 70925010329633) (lf 70925010329633)) (node (lf 1153060609606975724) (lf 87966299488288) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1351717) (lf 954870335466537012) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 8855446079352376918102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912811049) (lf 891789696731480076) (lf 6912811049) (lf 6912811049)) (node (lf 9482770506747171700928) (lf 8707755012281399296048) (lf 9482770506747171700928) (lf 9482770506747171700928)))))) (node (node (node (node (node (lf 90119) (lf 3162371) (lf 8191345257408394657840) (lf 90119)) (node (lf 55528894341157) (lf 1080971125033140276) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 8855464099248444571744) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8120999977) (lf 1071933684510654476) (lf 8120999977) (lf 8120999977))) (node (node (lf 5435940877) (lf 3375425) (lf 5435940877) (lf 5435940877)) (node (lf 97318390243469) (lf 1144039662764933220) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965257) (lf 135799216046094) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735727) (lf 129751902421006) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12416393365) (lf 3482023) (lf 12416393365) (lf 12416393365)) (node (lf 1482931) (lf 9150666010240467468316) (lf 1482931) (lf 1482931)) (node (lf 14967087323) (lf 990890336124108848) (lf 14967087323) (lf 14967087323)) (node (lf 7852564565) (lf 1062930883168305172) (lf 7852564565) (lf 7852564565))) (node (node (lf 105014166282395) (lf 878296495940796446) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564735) (lf 8855473077860397006892) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600452128) (lf 9445372553860781031436) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2089087) (lf 891800692518862880) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630618117) (lf 3260687) (lf 129755660517446) (lf 4630618117)) (node (lf 1026919682631049378) (lf 954870336271843392) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 876635) (lf 9372026979807314968678) (lf 876635) (lf 876635)) (node (lf 16040960235) (lf 8707863078881247084556) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 3342663) (lf 14161207443) (lf 14161207443)) (node (lf 97318524477583) (lf 7084360455804573614104) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832804051) (lf 135799618797588) (lf 14832804051) (lf 14832804051)) (node (lf 70926084202577) (lf 1071934784022380558) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 102814874558611) (lf 3391869) (lf 102814874558611) (lf 102814874558611)) (node (lf 1098977826827436180) (lf 9371972897029367824414) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 105181121531399715726983244) (lf 15973376110) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 974951) (lf 96767358402586) (lf 974951) (lf 974951))) (node (node (lf 8191210140627843104910) (lf 878297596123529256) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 8412616116499787612212) (lf 12819325087) (lf 12819325087)) (node (lf 7181475939) (lf 7305604284502109274124) (lf 7181475939) (lf 7181475939)) (node (lf 9445881518900173848766) (lf 7305703376888051138596) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13356032135) (lf 3408159) (lf 140753461313646) (lf 13356032135)) (node (lf 3288670245) (lf 1117002671837872200) (lf 3288670245) (lf 3288670245)) (node (lf 7315529805) (lf 806241099718197260) (lf 7315529805) (lf 7315529805)) (node (lf 68727060930605) (lf 6051252710184853962766) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136348821) (lf 3539285) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719405) (lf 7379454319987958022172) (lf 3288719405) (lf 3288719405)) (node (lf 9076798001593970114710) (lf 98417028759584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753663541484) (lf 720657308803399700) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 51129505521685) (lf 878304192119652376) (lf 51129505521685) (lf 51129505521685)) (node (lf 2023591) (lf 8265096200508301541416) (lf 2023591) (lf 2023591)) (node (lf 9298154428528259072156) (lf 135802974240838) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8523833403) (lf 9445804907121590779930) (lf 8523833403) (lf 8523833403))) (node (node (lf 6509830173) (lf 878307491996762156) (lf 6509830173) (lf 6509830173)) (node (lf 141300197744801) (lf 9298239982621621616704) (lf 141300197744801) (lf 141300197744801)) (node (lf 130307497681061) (lf 9445453618654073847820) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889525345) (lf 8707755005684329529380) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 112711552966797) (lf 3391797) (lf 8707854103567829532742) (lf 112711552966797)) (node (lf 128655344124076) (lf 1080981571400237142) (lf 128655344124076) (lf 128655344124076)) (node (lf 5436465167) (lf 1062947927746248716) (lf 5436465167) (lf 5436465167)) (node (lf 9298240007368016167084) (lf 8707601871202370748430) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14429708439) (lf 3514795) (lf 14429708439) (lf 14429708439)) (node (lf 106114751783081) (lf 7822284264148849655836) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711852185) (lf 1112497970618089508) (lf 16711852185) (lf 16711852185)) (node (lf 2023651) (lf 8707655917696434176020) (lf 2023651) (lf 2023651))) (node (node (lf 720662262378037388) (lf 878297595318222876) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12416622745) (lf 8412580083304722071596) (lf 12416622745) (lf 12416622745)) (node (lf 8265145767599913156766) (lf 1112519965682810988) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 14020102025499227619436) (lf 8781442900588476366880) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1008894837821505688) (lf 963877534318641198) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1728707) (lf 8855473093253559795784) (lf 1728707) (lf 1728707)) (node (lf 1108016365720617126) (lf 8191147079233580695564) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 141304224751857) (lf 140749300564016) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 8781650074967428808752) (lf 286739)) (node (lf 88255274414894044227608580) (lf 878307492936286266) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1646665) (lf 9298194964217533874272) (lf 1646665) (lf 1646665)) (node (lf 7583899689) (lf 8191246158425383026700) (lf 7583899689) (lf 7583899689))) (node (node (lf 3288604685) (lf 3522881) (lf 3288604685) (lf 3288604685)) (node (lf 1062946280693858444) (lf 1144040762276560998) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107603027) (lf 135799216144398) (lf 6107603027) (lf 6107603027)) (node (lf 8855513644349823500462) (lf 78070694838286) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1319065) (lf 3539315) (lf 1319065) (lf 1319065)) (node (lf 1482805) (lf 8486258965512056012830) (lf 1482805) (lf 1482805)) (node (lf 14967070931) (lf 1112518862144634928) (lf 14967070931) (lf 14967070931)) (node (lf 16712114405) (lf 6051252716781923729434) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014166282383) (lf 878307491057238046) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523358271) (lf 9298239971626505338924) (lf 8523358271) (lf 8523358271)) (node (lf 15101321437) (lf 81373255860236) (lf 15101321437) (lf 15101321437)) (node (lf 115457138711704186634747966) (lf 990879885126402080) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1105927) (lf 3326229) (lf 14898937936) (lf 1105927)) (node (lf 6912548903) (lf 1035935129564659776) (lf 6912548903) (lf 6912548903)) (node (lf 1794253) (lf 9372081032898448162936) (lf 1794253) (lf 1794253)) (node (lf 16040943843) (lf 9445795892225754628108) (lf 16040943843) (lf 16040943843))) (node (node (lf 29139004497941) (lf 3260747) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403519221903) (lf 8412616101106624823320) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098999269653364884) (lf 135800021352474) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7584194609) (lf 9445723835731228196878) (lf 7584194609) (lf 7584194609))) (node (node (lf 981871590655615122) (lf 3359103) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93696104730989123072213014) (lf 9372026940224896368670) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105181121531399715324264476) (lf 17180917879) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2023655) (lf 10335322138) (lf 2023655) (lf 2023655))) (node (node (lf 18144022470681) (lf 900827139132686376) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325151) (lf 8412670162993851039802) (lf 17114325151) (lf 17114325151)) (node (lf 15504007331) (lf 8707556834106585333772) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841393) (lf 11006410788) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13490266265) (lf 3178789) (lf 129749620490308) (lf 13490266265)) (node (lf 11342766245) (lf 1144024269602144328) (lf 11342766245) (lf 11342766245)) (node (lf 5167947789) (lf 76970377764876) (lf 5167947789) (lf 5167947789)) (node (lf 110016382146554406048989228) (lf 720654011073822734) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 954862087519248530) (lf 3490135) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7583703087) (lf 8486258964412544385052) (lf 7583703087) (lf 7583703087)) (node (lf 14430150809) (lf 1112511164489383968) (lf 14430150809) (lf 14430150809)) (node (lf 140753663525040) (lf 8707583860102396117012) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10478164982626875818004) (lf 963877532842246168) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 4362543157) (lf 8855446054063609479208) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701911) (lf 120958292295760) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980598971) (lf 738678305187987488) (lf 16980598971) (lf 16980598971))) (node (node (lf 6510092321) (lf 1008913530458210348) (lf 6510092321) (lf 6510092321)) (node (lf 141300197630113) (lf 9372081002112122585152) (lf 141300197630113) (lf 141300197630113)) (node (lf 129757741858980) (lf 7305649320498383061004) (lf 129757741858980) (lf 129757741858980)) (node (lf 70926621089857) (lf 1071946878650286116) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 112161730035853) (lf 3522869) (lf 999920069864292432) (lf 112161730035853)) (node (lf 26941055082509) (lf 1026943873429831776) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 1153057303689166860) (lf 7449862223) (lf 7449862223)) (node (lf 9298240007367613317292) (lf 792711604306575374) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10330428900450345598996) (lf 3309929) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132503030833321) (lf 9150485866255372320796) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711753881) (lf 1112519960850972708) (lf 16711753881) (lf 16711753881)) (node (lf 2056371) (lf 120956211920916) (lf 2056371) (lf 2056371))) (node (node (lf 990879889489035404) (lf 900827138327379996) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 16711688377) (lf 8412616112101741101100) (lf 16711688377) (lf 16711688377)) (node (lf 9371950412022486253726) (lf 5460875833932270125068) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224768221) (lf 10738073632) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1008911880453062808) (lf 1080971124630487086) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 97926090784102505085681668) (lf 9372026963314640552008) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913040457) (lf 108861046964236) (lf 6913040457) (lf 6913040457)) (node (lf 141304224686273) (lf 999895880608284720) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 14764703812) (lf 1335431)) (node (lf 125906229436579) (lf 1008913531397734458) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416069) (lf 9372063005305799114848) (lf 5436416069) (lf 5436416069)) (node (lf 13282196226605658472488) (lf 990868890010124300) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 1225005489071439884) (lf 3227973) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 61026184060943) (lf 1144046259834699888) (lf 61026184060943) (lf 61026184060943)) (node (lf 51132995625029) (lf 1112510063769780238) (lf 51132995625029) (lf 51132995625029)) (node (lf 1974385) (lf 1071934784022282254) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 3424633) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363716797751741530132) (lf 9297996769550045495326) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16846119067) (lf 655411) (lf 16846119067) (lf 16846119067)) (node (lf 16980549845) (lf 8781370839695903424538) (lf 16980549845) (lf 16980549845))) (node (node (lf 122606218076311) (lf 1026927928028200990) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228243487) (lf 9372080991117006307372) (lf 4228243487) (lf 4228243487)) (node (lf 15101321377) (lf 8117234002149041668108) (lf 15101321377) (lf 15101321377)) (node (lf 141304358985951) (lf 8191345248612301635616) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1171591) (lf 3490073) (lf 122060555403356) (lf 1171591)) (node (lf 15503532199) (lf 1135014321366990912) (lf 15503532199) (lf 15503532199)) (node (lf 1925327) (lf 1112467182681440268) (lf 1925327) (lf 1925327)) (node (lf 2056427) (lf 81373390077966) (lf 2056427) (lf 2056427))) (node (node (lf 83418980732527781374738436) (lf 3211601) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 8855446045267516456984) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672278) (lf 1112485875721568288) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8657969233) (lf 8781713106670514438158) (lf 8657969233) (lf 8657969233))) (node (node (lf 1286173) (lf 3473791) (lf 1286173) (lf 1286173)) (node (lf 1515671) (lf 8264925063722461151272) (lf 1515671) (lf 1515671)) (node (lf 139103322218709) (lf 12013142084) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249018101) (lf 122056126218266) (lf 17249018101) (lf 17249018101))) (node (node (lf 35736342749209) (lf 1026927928699289640) (lf 35736342749209) (lf 35736342749209)) (node (lf 11806208975238511067168) (lf 8412616123096857378880) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 59930162520101) (lf 87970325725196) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023808609) (lf 129753378816036) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 109962438312070) (lf 3457321) (lf 1062970465587003460) (lf 109962438312070)) (node (lf 12416524453) (lf 1035944475614822484) (lf 12416524453) (lf 12416524453)) (node (lf 15906611405) (lf 891789696731340812) (lf 15906611405) (lf 15906611405)) (node (lf 132507057873125) (lf 9445453619753585475598) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 5838675991) (lf 3244381) (lf 5838675991) (lf 5838675991)) (node (lf 7583703085) (lf 9371702679952213475356) (lf 7583703085) (lf 7583703085)) (node (lf 16711868617) (lf 1112519960582537248) (lf 16711868617) (lf 16711868617)) (node (lf 1007699) (lf 738671708118220820) (lf 1007699) (lf 1007699))) (node (node (lf 121506840682651) (lf 1080971123154092056) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362543145) (lf 8486529186987256873000) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424664186958) (lf 130849266335795) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9372081034554964132026) (lf 9445471644047699640352) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 106113677910169) (lf 1116999921515298860) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620231053472) (lf 9371909869724328706120) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1892455) (lf 8707601870102859120652) (lf 1892455) (lf 1892455)) (node (lf 141304359002353) (lf 8781713118765142343716) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 81605370723245044522893318) (lf 3506487) (lf 8781650099156684619868) (lf 81605370723245044522893318)) (node (lf 1351106279510409228) (lf 1117015865977405536) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040714439) (lf 738668412200583182) (lf 16040714439) (lf 16040714439)) (node (lf 69826572574767) (lf 8191147080333092323342) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 88520954929301) (lf 3244397) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827497320616) (lf 8412724189696705167388) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1117010369560772760) (lf 11812134960) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2007157) (lf 140747421515796) (lf 2007157) (lf 2007157))) (node (node (lf 52229017165839) (lf 1026927927893983260) (lf 52229017165839) (lf 52229017165839)) (node (lf 9150449853405299277976) (lf 9298113870836938735660) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690051105) (lf 78074720927756) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224653533) (lf 130852622024736) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15235063971) (lf 878304193998700596) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 8855464092651374805076) (lf 1630279) (lf 1630279)) (node (lf 7584145449) (lf 129751768203276) (lf 7584145449) (lf 7584145449)) (node (lf 141303956119745) (lf 891809488611885104) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1597603) (lf 3326221) (lf 17180917828) (lf 1597603)) (node (lf 125906229502117) (lf 1116999922454822970) (lf 125906229502117) (lf 125906229502117)) (node (lf 876621) (lf 9150666049822886068324) (lf 876621) (lf 876621)) (node (lf 7315742819) (lf 1152998479011381260) (lf 7315742819) (lf 7315742819))) (node (node (lf 5570256915) (lf 3162439) (lf 5570256915) (lf 5570256915)) (node (lf 11879702695) (lf 7084252369413516525592) (lf 11879702695) (lf 11879702695)) (node (lf 64327135043605) (lf 1153057303823384590) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 8191246159524894654478) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 85232590957988797898440714) (lf 3539321) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 828761849185206420) (lf 8855446048566051340318) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332555767837) (lf 14765416540) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443416757) (lf 7305649328194964455450) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606218043535) (lf 1116999920575774750) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575599) (lf 8855446057362144362542) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474209) (lf 5903651734897633214476) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358756543) (lf 8781713116566119088160) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 10134610055) (lf 3244315) (lf 129757271130206) (lf 10134610055)) (node (lf 15503581351) (lf 1008916280780783688) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173398220994) (lf 806232303625043980) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 59930565189677) (lf 8117234003248553295886) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 99516339626131) (lf 3162451) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959783715618958) (lf 6198817663272125448220) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134423) (lf 135800424005664) (lf 14430134423) (lf 14430134423)) (node (lf 141303419363565) (lf 7305604288900155785236) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 15944730714125) (lf 878288798956634136) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564839) (lf 8486403086197690269736) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811344076) (lf 135805524607044) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2056315) (lf 990876586591420442) (lf 2056315) (lf 2056315))) (node (node (lf 53330676293663) (lf 1135014319756378152) (lf 53330676293663) (lf 53330676293663)) (node (lf 96718788228421268019740704) (lf 9371954901322555981888) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852564549) (lf 8117288045344570212364) (lf 7852564549) (lf 7852564549)) (node (lf 70927023611969) (lf 990882084149559332) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 221195) (lf 3440943) (lf 999907975236288582) (lf 221195)) (node (lf 15772016813) (lf 1144030866671910996) (lf 15772016813) (lf 15772016813)) (node (lf 1695823) (lf 98415686582284) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 7305649321597894688782) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14429659287) (lf 3277151) (lf 14429659287) (lf 14429659287)) (node (lf 91882494649641645491191848) (lf 8412499009715336232988) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 16711950549) (lf 16577232932) (lf 16711950549) (lf 16711950549)) (node (lf 2007267) (lf 792714902841458708) (lf 2007267) (lf 2007267))) (node (node (lf 88521223348365) (lf 878288799225069596) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120639529) (lf 9150620980841263448104) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862871) (lf 1112518865097424988) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889558125) (lf 792721500716531744) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 123705863938201) (lf 878304193596047406) (lf 123705863938201) (lf 123705863938201)) (node (lf 581699) (lf 8486529204579442917448) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 792710504794947596) (lf 6912794663) (lf 6912794663)) (node (lf 141304358969537) (lf 120958090969136) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 113261375897743) (lf 3440955) (lf 113261375897743) (lf 113261375897743)) (node (lf 15906250925) (lf 1080989262411497483) (lf 15906250925) (lf 15906250925)) (node (lf 16040714383) (lf 9529876494) (lf 16040714383) (lf 16040714383)) (node (lf 110621361578709332567638062) (lf 108861181181966) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1253527) (lf 3244399) (lf 1253527) (lf 1253527)) (node (lf 1080969475564863656) (lf 9150611967044938924060) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6376104027) (lf 891811144321777712) (lf 6376104027) (lf 6376104027)) (node (lf 8121131061) (lf 1071938082557165588) (lf 8121131061) (lf 8121131061))) (node (node (lf 86441664369572614550798350) (lf 1116999920441557020) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 11585104751532957909018) (lf 9371954890327439704108) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 70925010313297) (lf 8117206980551277395980) (lf 70925010313297) (lf 70925010313297)) (node (lf 1153060609606975708) (lf 990879885126303776) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 29140078338083) (lf 963877534721294388) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217785703672605851654) (lf 9150593984532266614870) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121098341) (lf 76971183210508) (lf 8121098341) (lf 8121098341)) (node (lf 9482770506747171569856) (lf 8781541988576371720240) (lf 9482770506747171569856) (lf 9482770506747171569856)))))))
set_option maxRecDepth 524288 in
private def p38314 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x135c2b251f58b0614aa8f9c309070947c631b86f4a3df043c0f651ed82be04140f351eb850247a60fa8268a3cf07ac0f391d786da0f4a812d02508c211b4740846b23ae40ca8f2c73b0ffd242e48586d8a3c718cc34842df80a20a4412282dea3c312548efc1090199477600b8222a3b7005403d506d857218cc83651d9857201fa426c8e71099460638c9180a3af117c8d94d7d9afa023c72751d58a52235445b51d39076248444948cd92322332318c03700a918be318862f0de941b613580170101417e484906308de417a484c46508c641b2461c909118540968129020a3a3382c0428e9aa39f07ec135518f8b32463a8e6c6df0dd61e0a8e5c70d0f0547261408070a38f0fa437a51c5850243b28e1c1f5044145960aa916500d5470601b807ca37f044c02851bd86da0f428ddc5750a5546e600b91a4a36f0c6c06651b5a31607b28b2c42f025d1096212842122c946be0808052a35707d48d7481f910a207a812c4671cfe46ac23191b5032240928dac46508be02547c691b3806e46c615c807c91ab248c46a51af850208822c8c5070f3616442b551ad857218cc87651ab88ce39fc22f91a2a3531c5c3be51a78956032a8d2c63304d5468e01b807aa343028c289812ea1cb1164872519f885e10ac8cec7310e5a15928cdc431056207e41325199885a10ac20c90da9faf16ec2e18fd6a1b343641f85197855e01f2420c903108146560fa828ea3271b0c348519183ea09aa8c7c79b0ad546360fa8222a3170f1c1e6834aa31310b48c3c30d061600828c2c24500ad218e4708862a307115c316843ea12b062c0c7834a91f311540118065212a193a2b6c8e111f115a62b684350ad1441e39683a9220d1e9639687a4a3031d3c3be517f860e03041b38322a2fb16840f7517b9b6a050c7b05179866e0ccc0d548b3916610a28bbc895116d45d61d183d2a2e713b4029517186d6014247ac92311e945be8848316a2db0e8c3f183d886ff0c1408b837e92630c141bf492f926224ba8b5cd75012239ca39ec72b06e61cf28b4c50502f2046a8b3c1e107ad459604d811a912b248c44a51638236425c40a5161903e221444e515f91b6248445a488f911e2244496515d8212014a434c91910d1456e059831690f724c443d5159810e3df275ec1431d79455e11b85e4a2ab22241db51539d8e364409d8ebca2a3036424684b8a29f1cb42af87a50682131a8a6c0af2223444418b514b8e561cf2882c72b220945262608566a28f129c37a514587420f628a1c10f00a5450639583732209449638a9124920f0dac1d182f307a52326062854090df241c4644811902221ba18bc303062d44fe39687490f4144f649488c2a27736ec6dc84111b7944e689580f0a26f0c1c1b187190645241e4988912901b203443e837c90af241c42b513586c60f4a899c65f0f0144c644589179232245a897c7150efd44b6079912b901e2472193c307064d44a63a4877c9237215c483891aa24f0c1c1b18322a24b19643be512390ce24520d3c4ab019d068e0d18341034d3aee75d81431ddd448638c877ea23f1d243bf511d9022223a88dc10f00a144662d485ca906b246441a5117815603ba88ac72b0e1e442c19a873ca2271cac38983690e79444688680ee921324a441948139026242436c510fa1ea20c2886c8671065442e2d485e48bab0cbc2ea83b6a2132224433c92910cd441e3a987a490e3204c438832e90ab246442a509d865e427441851058e1a1cf2881c6ef069544063a486f4a1ff221c1db4837821e015a407c80f106d43f6184872d0ea61bd2190c30706410c961838324a1f7042402b50f9872243de3a2837d860a0df287ac931119143ce3a487a2a1e318b487650ef8b3a04140b081eea1db07d413250eb816e2264416c90310591e16286812e863f0c1c18f47818f0a1b743c050e98e2e1e0a614c38b077e0cbc2ead09d110d173e397823b0b5e178a1edc5cf0dbe17521ebc3db06660f5a5e2cbc518521ecc61550e7814604ba872c16300d5438e38d85caa1c31f941d187a4a1bf057c03550dd818601aa1e5c3cb078a0d2a86dc4c1080d436644d86151017202c47750d7851a435622d806ca1a723dc868c911112d433e19f83d289771ca425d50cd88b20594035429d853a432e197885f123221d2204c3e508114326143806c90c3241c430508f861a038484750c7846e179a862c23f0b52178a861c07b00fa015402980e707560dc484750c18d5e42f285fc2a50d1d42f622685bb0c9d42ee1b183d4a173240c46c50b787ba11342e2802d07e142d608080c8a167226c429c8e110a5143e28786f4a16300b412390af8b86082a856c37104b542ae1b683d8a15312dc36c88cb214f24a448550a59242227a851c01700a9428634f864ea13f0cbc432909d926221c284dc25500a942461d78749212120864908820a13303f41a55097924220ea84ac8f911c22072472c8e711c9424e24684b6a1231cb42b087d90f4902ee05d8020a11f1cbc11b834aa11b0ea43a98384837f0e340df83be8d131cb4344908b847e17a2844c67504620a6a843d087184a180c5af50878bd617c45b050858bd617bc5f65083846e178a27dc4c701be13ea201c23708061792840c34f0606081c18a4c038e4e1ca46014b9987120e2c5cc507f869e0ee2108c21100412aa61a783591551) (ReplayFast.packedGroup 6 0x3ccc160883b084a05c48498e8108da4912849c45f00fe01ec1578043206611ac8105085a06209b413a82731f623f7441d81f508be4844819846b08de11cc810902f1d02064402182a3010141fe1ee90d8a0bf00dc86148f980b623e227dc73109f524a60119162924f09ec926492388f6463a490c72922a1246602f9168922311d486d43ef87ba0fba1f9c3dd07e50fd61ee83f487db0f741f643f187ba0fc21bdc30506f512de39484b6921f1ca484947358e461cd225cc72909711e4639287908f271c943c9478d8e4a1e323c7c7250f1d10061ef84008243017c090411980be046208fc05f023d047602f811c87f70f7c1fd43ff87be0ffa486c5ed2109046e02f811a862b0c0c18a431986060c6203bc05d00ed0ff61ef83fc92170e2483f406580b60192484c89120bd23b623f91ce91cf11f48ed48ad807a4662448c4611211164623d8590910722444414839912220e2442c919115921ce48c887290872214421482f910a20ba414c885105122a649188a88027248c009485192462142467c8e7119d231647388c4908b239c42248db9252242a45fc929124d21f6494887c90b324a442c48b1922223b2451c91111451246490849090eb248443a48079242201a457c92111b51b6648786d8915b243436c4491917e1242214c8af085122ae4568428915322ac2144877916210a243ac8a908510cbe43b832e90e721d4197480990e60cba009c8090025201e403801297b311345ec51578e5e455a879c72d21e5442e397910a920f1f8c48350e18e5a4382862c72f2189431e39790c6881b0f9420647a18e5a1e82554c35b15511ea639687a88f471cb43d1449387ce124a3d3c72d0f4d02a618680a886470c1c19145e58e5e1792845c72f211517a639785e88bc31cbc2f050818e124202841c72f2105178e39785e28bcf1cbc2f3440b87ca102a203c3e5080d16c61f485b088071cc420144c78e62131a15dc47f0575493e3f39140a1e30a0c8784c038e46300a926c2a3030a01fc21b90eca497010c23c9249854601f2481c55b1202237e48188dea2c7016c09f9162a48f016c09b81611dda008c8b1c09b22c6019241dc83b248b225c810426180360984099524384f643b2920cd1904da07d411182210e3a0c8a91fc03d247b040491dc41900a548e61a58103246f0c6c064523584421c7489352078a16481a919c1f5004148c60c1834aa43f103c8a14897807a10648a1483b9fba347468c921f1be2225c7408037107604dc9098eed027e3ccc0c2878500f2029415582a724570d2c086825900a120ee818921f1be2347468c923124263bb441d8d1d1a3248aa909c10123ee0964128909524260792918d031243e37c40ab81611dda20ee7998037243a3ec413a85bd08aa016c0118065102a248441d809b11f2109c151811b245f05c403c522d885610d42a0522b8b3a4882912c2750c6e3ec2910c1850f0a07ac00a80a507860f2403c8905854e0d2a470c8e1120918de1368636a43b09ec31bc2a303ea098c87684370c6e0e1403f521588fe465a909d09507860b9c1a5803f00f1225e44b859f1fba0f3c90a9213026e486608781eea42b48548185213a02a00c402e92192061225e0398fdd2062225c09b92131be2116490e521380e640c444b92131fb948562079214a34f04048d3521b87924232909c063202a40c42dd81371a3a34642ce810f03de0f0c1e4908d00a2095417682f307b62e0a846c039244923be90886c6913f0f0c15682fc912f23bc7368897243e35da44bce81112e39f42088e7d021e01642dd82551cb60f6c90948979cfa009c207805b1d02111c1ef85bb021e0fc444b88931222248440c889f00ca09b413a8e5b04aa07d40289211005e3a242ee83fe91df486c4779221010e43948468dfaa44b00ec1a5508da1ca37b4223840f021e16ec846802b005a363c6e58161095648928d3d22301954236087859d189600c402e83df07e2225c44989111242209445c8807113e122c1fe83ff0af212c42ee8df51bf2141c23d85670aca05c40c480771b46423491580990136363c0b091a6a4570a4400981f1234948864779221202a103c018805d243148a630e867ea433009c22683df0b760fc444b88931222248440c889f00ca48641ff52278bba184a912c0cb04aa488e00a805091df23bc90dcfdd010e43946ee48efa43623bc910d21f1be12f661f88bb7a1a6193a477d21b088e0f7c2ce8415021e0164122825507b643946f68dfb1b9616ec01683f117c22f6444d82f311c22edc47787d10c31487e22c8163243b09f4037521b810e485290cc26d04ea17747d89033242f07d49085215a02a043c02c85bb082609541ed8fb124272f8413a82ef16dd484631982a504c9429e19786d9214e21ca15dc041057601f2907c7150f0548361b1836d0191482e1b280c8a41306541a552078a121bd2838d08d239d417e82f846908d641c243cc32f112221e28e5c8012396200a41ec9231079473e15c91e2a35b0a048d646358c6a473a8edc5130336476a902d2051b6e368c09e8df2a40b481409d81491e6948167b881431e21205e49188169a3f347c690834aa4070f9c21f5201a02e1d8480f51ff861242328feca2b14721edc51a48d991b2240c44c51dba3b604ba8fdc379234947e615a834aa3ef00dc028438586120e9c1c245118a22)) (q (ReplayFast.packedGroup 6 0x54c836479d8a26248a2e6c49d07e90f8640e856d08021094816903108aa016c08183e10c360a949218fb10f3a04dc0a1814b1e663bb487384350b7a19543b092650c3640c415292430eb21d8431e8521206a0f3c3618805180e1a3c38785a90b99266e3ac8761206a0f3c361879b10011e7602d8455205a040c1f0861b054a490c7d88427103642e440e856d07c61e7432a85c520291e7668c8d1d0eb21d8481a83cf0d8620040f682fd0f3a1d7607e925087c715c4933852a87c30b0440e856d103e06b468b8d1b0c9e194438087610eba40d41e786c324be22cc1f183e1133628c436c838d223a0ef292fc4fd09fe248c8174401884a40b481890330802454430e845500b6346468e925f026e050c0a58f331dda061c0c180a300c649ac080925111e60144327803b247216f47d8525fa4ea187422a805b24ee23cc92f864f00ca16cc01180251dda3ec4080825500a2005c93dc27b044549e6470867ca4ef05c4008926b1e6549d60b8861d08aa016c40a926b1e66050c008526b831249d2008d0970a02004408d525f8c3a115468c8d1d04da09d47d8825503ea088c2d9864b0ec240d41e7926b05ea036c08683ab24a70a7c1a54401a2a240c48198425205a346468e840124be49dc93c814302963ccc77680a30202079406580c907860f2438f925304aa0c8293cc4551a32347493c8065004600947768fb10202095493d52799a32347413a8fb104aa49e4080927b83ca0f0c929527984ea3ec40fa826d0446088438e9241224e04340f252778c3a49da008c01110e949de40a845500b6165c93ad02f09fe49ce43a83dd202949c6280926f8136047a92fd03120661874212902d08aa016c09b81e103be497c93580650002001401180251dda3ec40a982551e66014402c8501007a103c4549021114249b62ee83fea4d7187413682751f62095402882f500b200bc01e8291081e40842ee926987fe19f4452c8e11149497e81890330c3a10948168455103a15b492f865124cf1d84932c5a12069497e40a81df206209d47d8925f204200f4930525fa06209d47d8826d03c240cc30e8425205a115402d83df10ea13fc81785990d8e486e12a82fe880346548198401204240c422a8137243600f492f8065004600947768fb124c70404930c25500a1486e81990310c3a10948168455103a15b490d86510ec240d41e791eea437497c8184401a06210948168401232946860a1814b1e664684776440188aa346468e81370802497c0328023004a3bb47d8810104aa486a92fcd191a3a09b413a8fb104aa07d411082230e3a45fc90dc1ed00a242161e1921a880300c41ef861d08aa016c40e881511c2429443a84ff205e177433d84010f0e12c42b44425a062421421291998d5e3f72212d199084a117c92f8e81032240bc2378469206640840219196a4bf46640b88425084240c422a8d191a3a11cc23684712066408481781030312064c0c68f3312523bb401e925124bb04040285085884a117c8cc90851d02496e0c8902f08de11a48199247a042010c8d85085a10a40c422a8425084246640b88471205e062479989291dda11b491f90209077468c74044258b3a466441d84252062346468e92471fba1acc34f903520660214740818b057642548c59259821a07ba923d1991076109481892471076430c81852478d2e11540819247079e4932923cd191a3a07bc06d8101021a3bb492b9251248d495e0b88193030e40bc79992558a0a24a2929c1e5242f486c028410384da09d490b8fb081ef03dc081834aa48f0d2c15482fca48b3a04838c47f23450abe157847f00fd20ee818845500c2346468e9085107641c47409199030a3ccc86d8eed020247dc912909506d643ba912c037058208d4127823300fa0a3c8e7c43704c946662ce8425232b043c0f3518f88f2010c0405071810a20ea836c0a30195164631991a5232a099a212d03108aa055c799842520da108422f90710d6609cc34f9035248e40cc0b88591205e11c42348e81239e4082838c4210d2e055c79981611dda115468c8d1d1fba41c4740847308e240cc817925302e2064c0e9818d1252494413682fea0e33ccc22a9093244a436a836c4250d2e058477681572062458c8cc869f2066463c79984551a32436c23f907120d9466609b903108aa05847768023084a458c0328815212e055c799809b1fba49148cc52538b2249363559034a48b04dc0ab8f33206211540b08eed004610948b18065102a425c04d8919205e141c2c98fdd0d2e346468e924d248a064c0e9818d24a20bf415290c2a4a3094412c834aa48b49142b3524d826e055c799903108aa05847768023084a458c0328815212e026c48c902f214a12c492684c12041493601883fd0bea1002922d03108f6430a8ccce8121b646628edc479239f010c03d5199854601fc03c843708fa005c135902f06f2141408f516384da09d41398fb11fba07d490890c38d3240ca212c1611dda055c7998023026e40c422a908500ca205484b90c31fba458c22f842502e2468c8c7c0851d01458e09b903108aa05847768023210a019440a81571e66016c8b18e8121b6468c23e847f08f240bc81990210a0a18748b4c3df10e9458e8619151810a3f7286dc171032224a486cc505205d430e09b903108aa05847768023210a019440a909702ae) (q (ReplayFast.packedGroup 6 0xf7c33f902d206240cc30e91630ec640548cc896313361b244bd51bb821e01624cdd0312066187433f902d0b223a040028df123b640841ef91630ec640548cc8451133546862aa902e92c740c422880051be24684479887504fa258a8d0d0bd2061466628084ff1e66239c8174763a2c6164474080051be2476c81083df206219fc8168451206618740d6815502be3ccc776805f0a02026c4598875105e210c479811b0ca2193c3b19015005612742e280b7017203541a9831510da465e40780f2a2c719fc81680051be240c4819861d04da405403482af800a37c40aa815f1e663bb402f802b055d19fe00290e51be116468189033000a37c42c8869f1fba18dc818869f1fba1a6c81a83cf0cfe206e2d081ea8cff40c407b845100ba18740028df102aa057c7998eed0a0240541ee802b093a21d444988d30b9a190c2964591a06240cc07b845100ba18740028df10b223f7440d867f026e100480a806b085e465c79990e71dda00ac1409162a32f0f74228850110ea23cc8605149a11a014233fc67f103640cc81880f708a218740028df1202a4524799916501463bb4015883b22c73ec42e290d38c9e434c2e65149a02a0f74819845100ba1874280899b90ea23cc32785c51f6220ee14080688cff40c481980f70b223f7440d80051be20554799815f1dda0a5c80a83dd01361404228805d0c3a22a4459887511fa210c479867f24e224643288747072a1d841be88830f21206e81980f720621874212463784fa10022c8d0310c3a03dc0028df1084a16442dcc27d00d116460028df12062114402e861d02aa3ccc280901507ba21d447990bc89fb17147d8442580ba00146f8826d202a1004034815f055e00ac7764401826e01a2157c3dd206211440028df102aa057c7998eed0a02127443a889311a61734324852c820740541ee88b30a023ccc0aa806881ef00146f890e5205900168188425205a03dc22f8005055e40cc0818e81032240bc234924682070abc819810308461154238902f03123ccc0a1926708024542157c46f08e640bc0c88e80800b03dc22f8005084a40b4818845509fa40cc08182af107611c4933899b205d0abe818800501ee13f48198425205a164474082af2331164627e9033084611c481786af1fba100640e856d0206115420086530b76405227ec69f08e63f748498e8081ef1094816903108aa346468e84fd0c6e040c2c892651dda16e4740818f030a3ccc0a18065004a0aec7d8909501ee095c8fb45b9a0621154212902d0c6e040c2c892651dda13f400286971a32347493381431e66061c0c1915102024944028908d07920a9417e45918c6e13f40b88425205a20542dc8e81032206148178f3309fe164227ec63720e240c4212902d000a458c22a8e8109fa4994776810124ce04dc0428fdd249a0f3c0f244fd8c6e40c4212902d000a115468c8d1d103642e427e84270c76452409b8143029646847998eed205e439c05184390a2a145c09683810202032c06484950e3e149c37a85710aea07ec0f4903500420f3484651498c76109c22a852b229240bc23d861b0d2e1aac35790351fba1e6c1528690a29315c42ba9035021e4664493c3cf03d913f640a863720621094816845500b6249c8cb902124e613f427f902f0b2e45228cbc05b20621154212902d0c6e205400283df10ea497c92650c382a6439a493c47b08ee249a31bd031218600160028e810c6e117c92d863708be001441d50db877623ee43e88888c6f40c40028e810c6e1094816845500c2346468e91bb02e206440c2902f1e6613fc0a18591102a436c0328eed004a23ec7d88fdd006e0404028922504ae425231bc2730c6e3f722c8c425205a050c818845500c2016c84b8011023a18741bc90330572469423f8591002e465a8ddc0051d021094816903108aa016c8d1803708fa11fc23c8079205e40cc810829109fe18741ef887711c2177433e5169a4be40d2493d02f204213fc8b448fb804a3ec401b92628c6f09d47d889270c6d0016212902d20620014211847308da11c48199021205e23ec8a8499b826e468247dc10308aa100432888fb103e499491f8eec88031d844cd859920690016002915087c307cc0104005a0621004081845507c216e4212902d24ca3bb40808d191a3a495c22a92651dda04040b8805b1a3234740328001000600140128fb104aa014400a80e5007646ec799818702a648e28ddc50102362104413842900ee186c14892428b731094818881d102a206c42990b923763bb48a88101205a346468e85b924af04dc0a18f33030e060c05192510196014402c908d079213740f745b982e2208408090970206115402d8d191a3a49dc213861b0c3e188415292431f6200942dc8f33030e060c0a980a324a2032c9358495206a1d8429645b9854a345c68d811d02360de40078009013e469403b8017072201441be824510fe082c2dc8884a377205440d90b920621094816915108aa040c92b814b02e2016c68c8d1d24ee109c4948f33054a06240c1902f24a249ac81a8761237549ae1e786c305f90f868188401084a0f848a88455020640b49328eed0202346468e926b026e050c0f281e71e660f0c1e480a3211a032c26e8052a4d71154933c065004e4052441c883127549960a5802300c9040e13981031fb90f861f091509463) (ReplayFast.packedGroup 6 0x41fc8f985b30e9e19b28cac03721a7095488d50c187c63a046f8826d000a3ec41378fdd0c5a0a8c1338265002e07ec03c807d030a0e1421586dd21a5100e15190f087c737c413680051a3234741f18627218209bc7ee92110d820a9400d801703f607e413382f905f609641e181d3079e07741a5805301d2100c347868d08f6441a860c00504da346468e8fb122a2227e360825505f2227c17f82a92132485a1f1cdf121823ec41378fdd04da0f8c7d8517d89fe14a284cc10d213107fe05c81ff100d434e3a785d10cd90f8e80a8df1004e113c8199169204200f468c8d1d22fa094412c83e305420d2c07e923a87c740546f88027089e40cc8b490210b8600f490f83f11126425c1f18d1d1a3245f412c8251000a18b41338265003648f401e8d191a3a05b40928381069603f486943e387ca04dc002816102ae3bb4799809b12320f8a8bec05103ba043407e82f5053e0a841a5516988e600c45c2c5c308262e125bbcb7707e143ae8528892a1a7131407450c1a06611cc80a844f004e01cc13680050c5a43c40fa8269074a424c12a824f057d424e11182210b6617248bf805100b200bc01e840f20422e161f885dd16ef224c85283fe924743ac1f74763874a47ca33fc3cf0b320bec17f82a124a203f40c6892688eb1c5c3bf441b85ce09921f1d02f0a0e11d48c14313a47218fa007c28700d1001600780051be20c4c80a867f205a108c20d90310b723f7435783e310763ec401685c50c9e23dc868922487c709b40344313801e117c1898e8124b61d8c0074313800a37c40af8eed0cfe40b40078421083640c41f18171062620fc868892320290f8e0078473206600146f8815f1dda055479981370cfe40b4211841b206240541f18b771fba1abc2dd802b21a52dde319827d24890f8e80a800f08e640cc3198471205e00146f881551e66057c776809b026e19fc816845f0842106c818826d248a3f741388fb123d601b41bc91ff085e047c2b5909711a60f8a491c02b0b761732431c03d00a51d8e84991db204a3f72081c79b0ac9003e818800f1d02040c30e90330b2311fc8d94103a06200146f8800f1d02164480a844d07ba040c0c8902f030a3ccc282805f10ee15b4034826d04fa43047ee463f8136050408d45918206003c7408191205e0614799850500be00146f88171206204dc0b1815f062640b4776884308a21642157c755070903de1a580e581c20394010400f81ee40c422880051be218fc80a806904da09f41408fdd1f6200b42e292251136003c429800b2161003e0028df10c7e4054818810302e203dc157806905023ec42e2802d04fa3f74136806b085a0f74228805d1a32347444d88930ada214c410909710ea109403b861d206a0b2c14890330416003c0f891a506f20e9c0908f33030604a4010803b211a462c086917c8c7f040c07b82af2062114402e8171000a37c409b815f06263bb44218591a02a0f7431f88b2862704dc0aa815f1e663bb416fc09b02350abe28084ff1e66062481741038b220c4c215810323b23a02081c313086210bc215901507ba40c407b84510b2200146f88d191a3a017408185b91fba0abc77690e71e661404491826d05023ec401685c50ec621d408081e503ce0ec42b88b7707ea226c44c856d10c642e42128527206a18ec1e687e5078e1fe484682df0d212dde080849501a2032c1b180150b420f4c028833f04b51d8e4798425206a04143b14923820600140348df0855f00146f881030b723f7480a903101ee114401582af080209b41408fb10b8a173444d856d084a40d408787638b42079a320c71b095d109622887610d661952157c0f7202a00ac0028df1020640c422882af084e01a41408fb10b8a173444c90b907c64652157d0150056040c02e83dd206203dc2288591000a37c4034842504fa0a047ee8fb10b8a173444d88930ada45a443a4103862610c4217901501ee14642c880051be240c409b815502be019c7998eed0a02026c24e8103055e18fc938891906f240bc13491eb124607ec7d890350f0217143b08b8516ee1c6c2e9463f893a00ac228883f212e434446985cd0c7a14b2157c49d00561144320863f0a5a23642e64103a062164407b9015062610c409b80051be2019c0aa8f3302be3bb49228fdd0136140402e842f07ba1144157810310ea210c47989190ec640bc4919034a48b00ac04d850108a20a9492182671f620de42e2811f2473474c2e651698ec645a2912c5cd07ea0fc47768495081e04040659163802a014a248c76120690c4e2c89245202a0f7481880f708a216440028df11a2e346c02e90df00d601b4776813702aa0a04015849d1e663ec4280809b0b8a17344498899212e21d441690b924e2246408d861f0c4202e41f1852d072640bc189876106fa40d443f879b110a15a42588490933709f4908497b9126140443a482f8d2a1a442eb86970b7a185240dc03d00411d8e22887610d6619422c8d03120661d8c34d869f206a3f741e78591026e206a2c8d03320621d8c34f8fdd0d3640d41e7881b206640c43b1869f1fba1a6c81a83cf0b223a040028df123b640841ef867f205a114430e815502be3ccc776805f0a02026c4598875105e234c80a83e3005612740f680eb016d1d8e2c88e81000a37c43b181372346258e215806a8ec7164474091db2042)))) (q (q (ReplayFast.packedGroup 6 0x171c2e4801b0ee2124c37a46538a1a37c480a844f1dda008c8368e81247a103c93d82551a3234742dd890509ca044c1f89241113615b432949239be200147b78eed028a008c8368e8124f603ac91e840f1e66026c80a844f243a40b424e8922a43b405400281671dda41b4740923d081e49ec12a8d191a3a139408984eb243a40c422b8289248a15241148779064548766f8844f000a3dbc0a28023243a16ec947d28f00c9194e8368e811be210ac23f8652920b00dc93d807b00fa03fc089819912094a7e23f843708ae19b493f877904aa49ec114929d82260c8a94dc1f50506088a93dc03724c147e615891f8a4db0eac482523d806e426a8bec57722f948768368e811be209cc90e8fdc842f085c01046538ca640ca904c1750d37141408d465388aa00147b781450c3a23e4329869b0eb240d48dbc59b0a7d042e08591b6a2a311ac93650af83324822836cdf1000a020c7b741ff82b641b2023c0470695079625581090195049e0fa927a80df09941348235074a0afa002c005024e079422d828500dd079608781ff006e07940294ae586d6096a0ffc10f03fd2a8614f826483ff37c474081ff22a1083e05180c9042600820ffc1e5024e016412a81ff041e014c00a886381921c7c06541ffa02a079402c82551f62170c12c8df1089e009c02d81271dda0c7c857902d0296173424e889311322274416881f24ca07fc431902083ff0f74209803115422b9405681fea1b31d3c1c250af83ca049c68c8d1d00b209642ce81e703de0f0c1e7925101ce13e427987112295083e02c805304b2005419080c883cb043c6f89015004e48f4816845321b23f74857840f024e346468e929b1dda47dc12281e51f6209bc2e183f111362274429881f041e019418781430192028c79941e5806e095c127909500f207940f3839f0b420f4a94dc027024e4664229814b093a0fbc4498899212e42e4294857103ce05c40c2863f1e654a660c8847d23454a5623f82bb212a468a91ec10f1be24054227802721b23f74857840f024e346468e923d1f6209bc12385c307e2226c44e8853103e083c032830f252a0614799813f1dda4a5e25580d0a52b16740f3523d806e48f402852938b3e151291ec037049e095c84a807903ca079c1cf859f07a543668578037081e37c40938d191a3a484c7768023232a3ec490a903321b240b4229901507ba170c20c83f12042224c235923ca1b342bc68e8d19024e484c8ca8fb11be23bb4011840f202a113c2e183f11126425c2ce810f024e346468e922103ce3ccc0b8819121b24682948c46b0bba0fea857cdf11d0242bc8a8528fa2c20fc2315c62b250f18a437a527f88ae49fa857c419215d489606480cb0e3e0c82857c40f202a37c4013844f250e48947d885c307e2227440f8893214a40b47408127000a40842368031170a0ffc08790330bae42bc93280651dda050c79980a30192032c26e84ad03de0f2419050af8d82189c857842b217d489681690151d02103c0028d191a3a0a2444f82552066489420c9020a44b11cc6f8844f004e049c01885dd07fe07d44508223112a16cc91252879be2405422780271d02106494350af8d82189c13690af0cd61c54908928d83f61742945c2210446172419152898d8a1ddc3355287a02a103c09380051a323474810846d0062043c2ce81e703de05c41e183cf0792423494392611f622e148b490331126189c3608821214a01dc1ff82910bae1a3a943c03108da001422b8127086a10dc2a285410ee212541f788931042429403b83ff0522175c2ee90330d8211ec3d2868ca50b1b143bf45338a6619b2941c60515a54a0615c826a91bb22a446e527f8cd219b43bb86cca4fb11ac5c244bd897a124a28bc517070604ca93bc50b0a1a47ca93ac62d04fe0992922c4570b92171c9225273857243c2901c7790ee2481c90186f4a48b481c2a285410ee2451a91ec1272332114c02d909710ea049c8cc80050c3609fc151826704ca0de400b807902e2061479981430239468609f82dea15f09b43168668824f0014093909388b60a14036505f8896491258ac40920be101a40ec47900f9049e44b81268d4b00f48a14127a04242bc74080372362408480a8df1004e113c093813700ca206486886a522d23ec2352d021206611ac8578e81006e40546f88027089e049c09b8065021e2054852881d11c2001468c8d1d050643c40fa840305220ac48498fdd00a6095c20790950bce468c2ee86a508fa0fec58a91a10d0142be6f890af22a145a62099246a15f049c09b8df1202a009c2278065103a214c0028d191a3a09fc8b4903324220a94360889f03e20be48578fb0a2d3001413f846d1be24054227802722d23ec40fa923ca36311fc8d85267806e07440c7925f8316496e9288050a4af2464799524d88ae1ddc33252478b860fc2922c49d07dd42be12290ae913f0a2444f523d84aa424a29ac365064514c629a85070a1614c43d48800a477201440187490f5148e61d487530f51487e46d8832a42f16a42f151d98faa1dfa86ac42b086e19a2860c07b007e0d2a093c00504da435409343e3908210a2093c26d000a346468e8df107c63a0480a8027089e430401b91951fba18b487881f505720ad41588269206642640298051081e091412b90950d4a468c8ed842b0866408401085dd024e) (ReplayFast.packedGroup 6 0x5ce30d861d21da0ae4819409f8ada21da033c1e5052e00147b78e810626110422c902d107e208c41e88d500ce027c817917d092a042406580990146495a04fc067107e208c44a81e50626116c8189015085e10b42208297013e3ccc05190e702660e9c0cb81091a32347406580c9092a04747d8831b211a0f841a5411d805a17141fa409f80ce20fc41188d5112a20f414b8e8102e60794189901507ba116c8188459205a110402e8501023602640018109115a032c810849508da14b41fa863d1151019e41f882711be2094451882311aa20f414b8e8102e60794189901507ba116c8188459205a110402e80051ede345c68d815900ce3ccc280811b023a000c004809d013e0de40848621205e11c42bb917d0ab622a4295849b072a1d1c30e861f0ec2236c499878e8c4322540f2901507ba116c8188459205a10c4220805d1a2e346c2a588ad204211b44548621104209a42078b85802e014a41fc297107e3ccc0f28159162920fe41f81e5162b3a040028f6f01124874034483f852e20fc81088d7807a10648ae483f800a3dbc740829711ae02247ee902f08e205cc0188077052220fa46bc3131d022c5423688d6962b00147b78e81062602247ee8b15052e05cc03b8291107e235a455c8a3115520fe0f2831300ce11648168501052e3a040b9901508621104133924306f23ec408e802d254220fa58ac3131d0200c446bc8ad204105de262840682e700147b781731e6607940ac80051ede05c40bb90e70a2640ba410c3ef07e20ff41ff849b0b4a42a2297c21f06410a5e68c9015052e103c2978821082640822e6d1a3075647020d0c47d0342468a297c0051ede3a0483690151dda07941898459205a127422d903108621104740805d052e00ac1ee80051ede14bc817847122fa13fc46988d710ea434430e85cd2066171415292431f6114be2098429204109861308020852f346414b90210a5e0c4c488c419104311e401e8b148a5f0a5c8108eed202a07940028f6f08b240b424888ad205d10a601e83e508322442189c4291d010a5e0f290151dda00147b78313052e3a04952902f092240b427ec45902ba01aa248c44b093a417c46c917c852f0c4c0f29015052e1104225806b02ba40b214bc46d0062405477681e5000a3dbc214842b085e10c422c845b205a40c424e905f1126226441090a521720ffc1fe85d709620a5c819849102e201dc14880890d1e3f7436190350ec2160c2974491800a3dbc8be902f0ace15bc2b8879b092214ba14bc0051ede07942148459205a4054776849d20be226485c917d205e00c42368893214a0ff4258882108b640c4218842f08560c4c5c2856702e201dc14b8fdd04fa13f40344b85800a3dbc80a8eed093a417c44c90b922fa40bc2b8852f0ec2165481a44fd82e2049403b829104cd10a60028f6f254641b2189c1e5202a0c4c74090b108b201b49568f3306263a040f290b108b210a48e082b91dda405479983131d02079485884590852468c8e083ab00da00dc015903309fa4a8c5c28337068a036c028828104b52e160058d191a3a2e148dfc11323f110a60f2806d00be40541ee8eed000a3dbc22f847d08fe40bc81992b10a0a21048df8429255b113495651bf83ca187495650b183ca3bb4799809b202a0014816816920be140403588930856425c8d18171023513f677690151e660c4c74091a3005611ac858819f09fa40ba858d1c11a3234748df8fdd04da4acc7d89169216642c2959c28103c94aae2dd8bd8a37f00dc17091bf12092e1623580371a323474028823506962e1412b8fb089fb00147b78eed2562210c282805f202a00ac1ee81e5255622cc7d8861d051a40c2189ceed1e66405401581e5000a3dbc0b980891fba4a8c220845908b640b40b490310a020c4c00784fca563026c90452af8ea60ea43d1505f8056417a956c28520614a9623e819b23450a2e145806ca54746640f2521d84fa3f728ccc27d00d941b60448fdc9be3171485041e59be200147b7906d1d02079423c92a28ca700dc4829251254907966f880051ede194c0a28eed02763ccc0518149205a04dc0f246538ca64872491c58f0a7d194e6f88653089e4052329d06d1d0210cc8cc8df1006e00147b78d191a3a248c6f88653204241b4740847f206611f48179015004a00147b78f33255745a493e88930012425c9044923814600840fc8923006e4aa61518079254f06540cc925106964a9608391f6a33337c40028f6f23324a8e9518922a143187485052a3a0da3a04936c0372491466680a8df1089e10dc8cc90210ca600949368819254343448b4529f822603fc1a5526d9be2194c012906d1d0200dc0028f6f1a323474032808f04da3f74151826700f209941c0819503f20d2c92891bea4831b1433551999dda3ccc90e9199204148766f8906d1d0200dc0028f6f011e01f41518fdca333026c6f88653004a41b474080051ede11f48179209107e434480a844f22d1248e0478fdc8ca73ec48368e811be200147b7808f1fba49ec0848652920b01ec936807c91cf210c9044653a0da3a046f880051ede023c7ee923d081e3bb40118145124640542278653205a05bc24e919911ce0fbc81788990aee42e42944653924641b4740927b247a095468c8d1d0a1a194c818845705122414272811309b213ac94f928b0a7e)) (q (ReplayFast.packedGroup 6 0x156c2ab81710962020420682910bae1a0282dc46508c6416a998c2a300fe10dc133532f88ca110c82f917711594cb61ae824aa6570c141c98878a3d30a0c8f4419780da10ac0cb53298a0204f408d5327806e4704992c5cd25894c8e2279321804e0fba966c4b125994c7e15582a7213242540f6531d83ea098a98cc5bb26314c6e03d81ed007e01048c55319913615b432550a7a13e40c27b7c5071157115c455426188ae0982195c3531edd03d606c890e81db03d419580ec974b1d043c6404786aa1cd2022c045008d2b8e00d80cc955712342514aa787464c5254fcae3153e02c40578ba4953f2a7c55380b5155516962d290a6a62f010c23c8406a62b0db41ea531384be10fa573d12306310ff623683fc95c72a7c57180b315cd4c4637e8734a61f14dc38b877a9ccf15841d787a69cbb4c3c72e85bb1ccd4c3e2e185bd1d294b5e391836101aa21ca5a1c6b50d623f9a59fd2d7168617cc59f530d85123462985c44d0886386a0d3c307061a069a984c0db03554c1e118829c8cab47fc34a464d8c9a107c32a5305a11a008215bc2b7186e023463042b7810a024c64742b385660adc1a553038b960a0c2e852f9a5ee4be2980c44d0b76105c1f852ff8d7e346297ec73710094bee6fb80871d0d40b681680f2a5f3340c63d8087188d4bde97b80850126323297bcc5f011a30d297acdff011a35e2979c73125e31cac27a52ef9e6642a40f650039ade02346ca4e799cf237a46c1808d1c3539e69779003010e39e2977c093010a3a92976c2751f454bae7f1826f1f6d4ba60708020a5cf12a490352e590221b62971c54f121d4b86018846d00ed4b7e0428e8ea5bb3a14968c08d1fc12cf69688b3ca5b709cc1388dcaa5b317ec58152d78c1a17dc5f452d58bea182c3078b5ea5a71cbc396868a99c316ec2de8ce0a5a34b44969860f0c022d6a969d2d116c2182460f52d18c1618443028b58967b2cf49688be10c0e2fb2968c6030c1a2f8a59ecb41168617fc59e52cf8c3a119443a51938f36464a966c1710acd4b2e27f8463115115261e7921887ff00c41ff45438a8610bc2a4438387020e0c3d152c98e9e3cca963c05300aa08d485652c580a6015411a929ea58711648cc52c183260634928478582ae1e121fec03107f94afe28981890acd4af617792bb85d2099231fc5010c7d4ae63168268a56f0a8c03c52b587de236429452b382020f0c1e49225211a028492d52ad830a468a951c05300aa036c928496392c6470216fc50505bd4a8623f807ca50f0f3c2d092188517116c145528188fe470292bc0372429488618c910d01e119be88982208ccf199c218866ea43b1a1411f85e2a2fb08d412d474d81aa06e4079474b8e961d3421f515f87321e3a873c45902c61502859c633248542c63a38930a1530e748f9506d83c20f5240ec043103940ce3a0878ea0631c0c1ac915aa05f1f5c1d6868721e540b68958734a0431c643a791f306660e948788320a02b0e3c1dd4fdd8d061e9a7d8c0d51edf02cc0774f33824a0e12776ceed16862cfc2f68b3c9ddb3bb430385fb17bd3bb65f485f117c53a06231848b22be155a68ec7c506b61cd468dd13107753466313866a97b31d243d24b678a0e11ec21f48f1908623c214bc3df052d2c562b9848a95471d3c1344071850e01c2473c3af0f5122b62bf86a7091522ae2cd82608a37122c28d864a907f055431e465190ea23cc328482f90ae21aa413c157244120960ab850d0a81208625384a90c5518f60c481e6820711ec081462182a60624873461f8cde19a43a59286832311f40c8807a8a5f0f3c17f452b90ea22d214bd1510c3a22aa130c7770a7d08e624581e5914622e2002c0050471004628981a8800b07940088137000a3dbc01b806b00d210b42178459205a051c09e8eed1e66028c130423983ca004409b8b1482cb1c7429740678c664a02008c1e51a32347414b8067002200dc0358069085610b422d901504da468c8e085cd20620f740b28fdd0472014c02881731f6200b42e282b92066187434f840f17b108e6084829682e7095c127821101420d2a0b2c65305c2036c8fb401180ce346448881e5002208e205dc74f23e500460338297006e0044207915c802340540f2817305023ec42e2802d04fa3f741368067006e0a5c0b2902d089602ec817902108d2056479980051ede05d42bb850100be0fc444d88930ada202c4578011021237c42ad861b00a240cc3c3824508fe0ae4417417383ca019c01b829702ca40b480a844b017640bc810846907be0564799850100be01b4295842d032e47040b98fdd05723ec4819809f84e2027a295c42b00da07920b9c1e5052e05948168451017640bc23483df02b23ccc280805f00ce00147b781f502e60084459809911cd02ee21481e5017608e68499030833f04248fb40bb83ca0a5c0b2902d202a112c81083df1a3a346403381a108fa468c0cf86531fba47040ac8f330a02017c81280bb04da0ae414090331f62027e30e809f1be102ee31c90151a3a3464033829703ca068423e91a3033e194c7ee91c1006e00147b7806d085a02ec1a5810700a2095c1b58fb107b617141388aa303922d9a05dc037047208d405d91f688e342cc10540bf804202fc11343f5848a0be20cbc27d032d0f864828313833e01ea0cbc2a300da01f4218801704c9) (q (ReplayFast.packedGroup 6 0x10ac2a384dd0a8948ae1d082fa9e9f170c7a7431382de48ac0b5403f807e0c4a9e7c42f087a19aa482c04112094f363978731008610329e5cf7102963b129e4c419278d4586032916107dd4f1e08793c2a78b0aac0c78078a7874e7c02c51d3a0be474c31f4d638ae615fc6b151f7820247da932c2e926793e8682f916124c93e76316827f0cd13e3623284611f1903ee05080fb01d1355e7d085791f39194e9cf881d05560a9c8ed847907ca00dc6ab91f7230e041c3298cb10e5e10329cfc259103a0aac15391db08f20f9492b8037230e32c4206872f0b9e4e7a9e0c4570cca10f429f5045885641129dfc4650d46122a9dec50510e94eee93d8113276d4ee608491f704b24ede23e803707c14ed631682a304cd4ece186830902650c069d78cf304fe0c049d7c09300094dfe12b805086030c04679528d806e46ba3b1c2690ec6099292fc01f044148ae0518134a18310ac21b866c9a2f0d2c666803f014210cc0104cd98e3a0c8266ac6dd0dd61742666d095218132c639880e706950bde1e582f698ff18b413490fb25190c0668b8c7f06020012618c5dd070b1e245c5430181224dfc36280370602009c316926d0546100c925847d04ce01e413283a703f230c4658818b030a0e14372922a998304fc08c4cb199b233346608cb10af2105c7454c31a4ae00dc1808c3119aa426492f53a9a62a0bfa9d3c5dd27431a843c48c26a73f00dc9749250a6ff18b493682a3080610ac13286690cd616b49b7c7150ba14bb6084927a9aaf03e48fb4cd59aae024466a4471805a11c2910c3532441223e3e2888ea59f111c9674fb186a63ec2456c465115949f6016927c8f3f16643cf52d584e64bb259fd2d5167d41b61b1906ca2d300b48b44df1889a37c2441c3a111054d861aa937e88db0e3c9b743ff88da0ffa985c39526c149c6227930a823b113408e50b1872a42c2932c45324c91e760c4879ca3d305049384bb7889a2edc1f850fb8c5a47a2841c71922fd411e387873ca08b10dc33550438826454281ed17707e140d60438004a05714340ab8544a03f0e7c15f4fe7852243c20c3c153030e4e6c1ce81e89f771c742e54d17810e345a518c10114613de62d490829e77164c2a04ef7883243ea6f8c2711be1248e28389229d17110c23286a322d237ee8bb848a8923051c248475d9bf6014c3ae80549bf700ec01c909924a2016264fcc6f010e327a698c09d206934b601b914282e7177483f409d813a37ec0438e8b01263f9c0b98f791a6234b4697c4831a570a8c99e4483806e446a0b9c09d012237ea04ed01f206a02740458095274102762218fbb1dee00ac9d38f3b01364ebc2078d2b1a5e3de49d48173207a2284280905f093a05044498899212e20b485c863f24e202e405b852907260d4c04e84830ae603cc821883108324a64438902b1d16177c1ff4fbba75e103c866903d0832407c002902b089611847dd8f7902e6437c0af939f116e116c7459045006e06443568b1520853eee9d784192056001480f8109011602547458fe7006e47dc145921524f6094482290470d8e179c1ed85bb0d5a177460d4173912a4ebc2078d311a5a3de49d4903d203e417c77b810121be057c215842d08b64e7c03490451d1642dc01b91f70b9a05cc7dd4963806e01ac4b1842b26494ebe81a8d311a5a4ebc745803700a6043c7bc9327012a10ac8cc8fe6a75f4ecc9d793a71e76017c233808b011a3de49d48fe7021e40f414580530a02411400b802f007a40ac14b899b208d4ece221901ea75f001420b901ea74f4ebc74593a702aa4ecc7bc53a7a75e4e9a9d9c08b00094ec620890b6a75f4d4c7bc8005032e02547f353ad817a0082492c813124a1da28e3c3e7238d4ac609c92b0a75718cc13353a9a1ca3de29d3d39f1d154e961ef84ff08d221d29d1c5610f494e8674581971fcd18862898620855f18b4132412b82560aba238c47107e14e7e002808d00d209f47f352ab87ba4aaa9cec41522a1220e0eb93148d270e543a3837d11061e3a346c693086e1a329cdc0a302594e662618566a1670a9485953979e2205e47b953958e8a1da29c9c709062d4e462a880f4818b1c7c062929ca71f0d84988538d89560c8a9aec39526b94e2e48b8734a7131be439a538789ce03229c2c87b10c94dae37f936aa7071c1418b488f86b61be43a283bb111e1d9a9c0c0871cd94dfe37f8314a6fb0d8c9bdc71906414de60608166a6ef1f44023c6ff008d4dd612a8222a6e71d144985371875a1e9a9b7c7b326db1d043c8536ba262011a9b4c80f0e994d9e443892f0f1d4d961ac893b223a0efa960d2c100a1347637c8d1ca6c7164c0f453618e8e1e42986c6c126194d7e1b2871d043a0c929aec7470aa61e429adc3a107a94d661b48322a6af0da43898320a6ab1c7c0639126a2eb0dbc3ef9174a6a706140aa916500d60054215807aa58b0eac962479f8f3e064c2b5409d813a035408d535188761a529a7c28100d94d361b3831ea69702547c15333808622f499988e1084e19ea965c44525954d260189150a68f10c41345345887600829a1c0911f0514ae295848a832f09f40cb5341802e173c204533f8b52178299ec03704b2094484a8078830702940c1812ea6770d9418f5339849e07cc1105337814203e406653358b92171c37a533388f222f445a88e1115e) (ReplayFast.packedGroup 6 0x2640904107820e48da0aec02b02b9046e08d800482bb17742dd869f0c3a11341f88bb720fe226c16192788237258c48888a3023605745d08f589e2b14049674ee582e2474a770d3011136224c86888e1214a22e433d83fb0a9e122a55dc051048a431c83f8abb005603b2668d3df09152f0630e81a097431ad4668811301fe2f042c88ee1006e01e49ec8ba09da717142384ba187b616ec3648ba0978333445e08037022603fc15a8ed299a3057435a803700a23b941ed85910d92431c2dd8cd118353ba66fd90b69dcb00dc0288257049e2f0415a8aad050207d4036842b085a4ba48d14bc1a38210dc8e24ba197420b345e04ee1806e0f6c36485bb1502461c8fc4ed385622ab2668cf6d0bba3dda5e1c23504ae2ab25a7c36723552c8e2e293e6955b0d2c1408bc284bf029401041a1805a17141388bb682bb02540d08b2304be1ab40848b2308863b841ed85bb02ba2ab445b8895216e0fc40158ed282bb042407f845900d601b40ae826d169e334421a847f0eb21b2475c8be09dc30424591844327c22ab445b88b5214a2254980800100563b8482191ad1dd13ae627584e50a7d3346221864d11ee15b486888bd07e24f8c0158ee4964711842318ffa84bf1ab404a81a10886097c1ed85bb16462ab445b88b5112a429485b83f11f4e000482185911f592c8e01b8051164632b62c886c896472ae40e581c9036a301c5e08b230b360dac8a2425f88864f8455688b7107a22542dd83f107da000c0158495195a097c215934e995b0c3418380cd19412ab624593e30b02401a12fd1a302e2173401b805104ae093c8578b3701c24fac0668ee326523ae20d0c47d2382097c08986ad034208d478a825a8343097c31884e509b213ac084811308fa468c0b891c1007e4a940d08aad237e32b468391d319412ab61ed847d238200fc01b84590a0e14fc2b291f9205e461c2dd8a80834311f48e081a1006e0ac4850425f88fa4704356825f08ca118415c8ffe84bf11f48e0803700a208d48d18171254a110c12f8f1507b6096c1b585bb155a122c45b883d112a42dc9808f1919a23ea2556c1cf03962ab278accf527ed097e23e91c108b2141c2c7806d0572097c364843f12ae072c53a4cd180064ca25e1d18900d92e8e10c933a969f17340d291a28237228c488896308862d3c44990d1212e429445c8ba31eca3e2c35d846109162f0c7cd85731f321164866806b1d9e04dc0ae8f150a0a026c08d81710aa241c49488f9e97873e2c668803708fa00fc8e08bc300a24fdc7a985c327ca177415c8f9e978733448df4ba3969e434445c84431746468c838847d012a403480886a327c52e8e5a790d11172110c5d18095201a15ec9df859120212e8e5a790d11172110c01b847d23822e8c5e186c9218e02547fe8d0d20224b1435185dd277e013c0e58aba978711f48d94ba388fa47040d080370562014494f80951a192d3e2218ba3234610ac0368b4f1f1645a41408f52969f468c83886c908fa2d3c86380951ffa404435185dd17ce2ca402781b515752d3e3648443033e0254808900d1dce1a8c2bd802b169e0fc25d1c443006e4fcc6688f651f161aec8b48f5327f23e7c36485dd27f6431c544923301c22cdc1d083ab17860b345d153fb9f1645a47a9819f1d9e417c9f08f98a7f3110c7c59169235a3d4a9f9d3f3012a3ff29fbc47d034200fc59b53f5805a491a9f9c591012a110c8b48fab202217743518d0d0d924fcc806857b27c622dc45a883d214a410c000800907e22d3c12b824f218e42bc5f38f2d009e48240e08aba969f00dc318805109d613bc5a7860718214fce686803708fa068401f91c1264e2cdc028819f214213bc773823f184a00ac5ae860707e14fae109821900424a86216806ca143014494f8cc3860e0c2c37186f10b960892451c8a319852cde12b824f069523fe16882c5166d23f606d834a9147428435689111bc211846da896325420a4415c8deb0c3a177433e88fd11fe225445193eaa54300dc9f992a11bd54fce356844300fa11f46f393e3116e22d444a90a527d74c040009042a143244422189630d6a42842dd93eb012a36ec6d993e5057217746e253f1a14a45429f5c9630b761ad42218037012a36ec6d993e50bba4faa9f7c021014247e2850c6b51222110c4b180951b7611842dd93ef05220ae46e2861d0bba19f447e88ff11ea22c485082d30c294fbe01b93ed83ea04a603e8433086e11f4010826b00f2038409453eba54237129f4d123008d4f9e30e8bb6a7cb00b4123907ea7c7118c2bd848aa7bb158c3ff53d584ae4f72488c3e527a624429e6c4792799258e4b1872f0e62103c01b840b27aa104c6a34df18ada37c42c88d58a7ab1cc4397840f006e102c2088cc5012a34028fdc41727a904868fd81209987370c04a8de892c7258c6618037230e0f946a2c4131a89330e20893e319fe025466153e3806e0f948c346518c3a1a7c328409f87ba027a9f0c459269d4f7e96788b4a7bb0c6c110455982ea14142ac43e380be14141f192b0a7b724c443e8808a7af143409853bd80be4ef24b1c40f27ae10ac219847908fa105c9ea863112c600dc029806d06e20a04963825b00f20d1419f81f9034a048c01053d987420f42094c3a7025206929ebc40f264d4f562098e0aa5cf15149738542a7a700dc8c353d1886a))))) (q (q (q (ReplayFast.packedGroup 6 0xbec1228291010e16ec1f882a511363f3c2b688e11016187423986992452192c30c87870eb21ccc3fe45498b42009c22785bb07e2227440f8065026e1522086cfab079e18e4013844f1cba0fc444d90d10ada202c45c810d04da09d417f82fb1cc209141528e69277e15c47b2410d9f560014013844f0c7239741f8889d103e019409b90d11172226c2b683db079e1ab4613864d17c2108c3ac848b0ae214840f781eb1ef22004027810d1eba0ebc7a182fc9f570f3c7c6c27b24353de67bc81ee9ebb3d742a14f7981b607aa7b2c61d0d32186432587330eb220127aec4e710093d1630e869d0c9d3d0e6498c9724a53cb625491469e571d848fa4f25804e14fc2a28495026e458231ac26b0c6a47c2791d177277d3c7e34e93e69dcf00dc5fb92949bd3187434c90bc812f025c0024d698b76113c0138699082605ca6aec15727ad07a62ce84ab0a850346082859d02c2150c0f4937d01a1345e23493bc83ef0fa40fb80209a1f104c83145038c4a140c43a45e7847e179a600c4c709e12f062868134812f105c04b46138e2a174a052c3630695025e01b8613021e029404b84790832102402c91b11ef21b242dd86ad17c12e8636d86e90e5612bc27b4b23851e2e0a04bc0a51646184c04b810f006e16443568051048a113c01385bb20fe3f6c2ee8fe4814b184c850861325322c8c04b844f004e02942c890111f563ff480684630d920f6c2e193f51d1617743518c1b1126179c2f090a5067e1bac1fd87a90a9e308a071c5c308e102965918ffd0c264a648068d0d1a1e043c01b8097089e2fdc02892950d92093c86390110bba1a8c84a8a8900f22ca40fa82b523f2008468b80a501c63b9c7968c010aa23034415859d2011184e01b80970c264f3420c8b230122476c40e8cb52589184e04b844f004e2c8c5e0859101223d747c68f670c3a1a7436485bb2602177444d90d10ada238440588b90c9619ec30993bf0eb21e1c3db87330ae22e82613c6ad25552f060488f649647024c04b4ab988de4ef204bc09700092ab60af80c8823700dc03c40978236025c475c40f1a59236634e8b2291231b743b1482ba0be23640aec501093a0504294409f8b4246d204bc11b02ba027c4488591088606b403980372532043c87293531a5a014436486ad083209148638de90b760f6c60d8ab9012e20ac41a80ed00560fc486888b9155a2c544754aad9ff2177480548eb9ff61ab41ee8f2b201e258c2dd85dd11d61852448c5910886343c808929921ca403469690090ae610649df8ffd116e22548b48aad1f55027e04f8591184e1ad422183dd253243949a98d2d083237a44488bc1162a22dc45a8895216e3f244b18f1e978341a45e08fc4912322448328d691e85309e221929921ca34b435d841920d6352c8338b15116e22549fa8aad1f8d027e04f8c2683431cc43968568813f1ad41fb844307ba00dc94c810f21ca4d4c02885910d92431c6f481a1013e2c5445b88b5112a42dc7dc89631e35027e35a809f1e8a2f04791409f88c2110c02f85052076027c7d941a18d6a11846ae90411ad218740d08f249bd32ab414081f50dca01b421887629ad3140402f84432082027c7da4d5da0ee35742dd85dd155a0f6c60d4c279faa164436483f7006e043c0288591218e1aec8728de90e5a359c6af85dd0ae6303461385a10f1235a26f4c3f7218e1aec87284431bd22c5445b889522d22ab47db4de9a0f2177455683db1bd23f427eac5910d761b241fb80372532043c83d8d6100a217748638aad07b63f546f4c5c31835057620b815c9577177430a415d82ba37a42c88deb0d3a046c221815d0b22043c01b81ad00e6025c41588351576428620c8d2c957737846f58de90d9216ec2ee8aba962b118c58a50718fb643ca803c1850f093ffe44a83ec9f5337ec82f4fa7818a0c8c38c854297ef04349bf415d82ba2fdc6fb92db051e3e9a5fbc11b021e37dc35a8d2d083240946258bf7189a00dc0288257049e425403c82b51a2f07d468b4bf78236043c6258d2d08322fdc01b805104ae093c1228443212a4a548d1807908663ea42b8848b116e22f444a880b0b764c0430a802b1b2617746ce4fad873e0f4a7d4c1e703da05b41cf834b014a48ca5fbc7310db61b9c374872b18c630f42e584af09ea12742dd85a10d9e2fda0aecdf702ba0a3c96d8df71f4f1ad401b83db0b762e0c8d886c89f3732c47b4c72b09f1057608d8df71a5a1064812815c9e2b2254980415d806e043c02882571a5a10646f78c4d18963c5494a81611bf205746c74f19a6f6034278ac0370b3a043c0f38051031e062c59b4df181420082685c61d08d621d2454c61d08d622a2680c7f907ad336e1d187a699af05640344ba18ff63da22d8c1f70b61258e02f8f1491470a048c6411b92c6046c4518c611aaa341478c8ceb216e37c444d48a382364f34396873112c6110c4518cd71a1e32dc68084611742344434e861d1e32336c85b802d0b8a43445db88b904da4f8c245806d1a1615c4215842f0ac93c663728f9a99af1b9478c86b51742025466b861d034232cc7cdc281107601b4215843123463ccc8f54f19812a334a5e1c7830ff92e8623f872d0e5e0ae43198694969f4a7c0284aad806e0a040fa806d233610ac21685cd2346470401080e1155a2f0c5a780508d3f2cdc85041218036) (ReplayFast.packedGroup 6 0x9b413383a71f920be417a805106da036c1a588830d8a349240cd26d086e0a8c921803700f211f4215924b16e62e84786844f24ae2064122825904a2013c863812903e207ec6528ae301c633ac68f827f276a3e7491c86c501223d547a68f5118623d5a68fc44f012241ea675c2a31f92490c7e68ceb04fe4ed433690af21b12b8e2e8871d0e362b8a652c2a3086e3f24921847d089e038c6528d1f01223b0268fc17108fa113c0488cb31ea242bc92a8f0e994b05c46758ed71f9642bc92a8f20903300dc0288b73033e0a8c93684371f92490c01b807917423c3403084e509d604a40fc881903320e8417a827f1e0e059c7d09079245a3e6240cc11301b6113c013929f194a347c032881921a24fd40488cb29a3f04dc9168d1e99d300dc03c81d705e9334e93682a3239d2dce6968b72994f41a48f94b7385462dca652c44f004e334c652814500ca206486893f519d633a494f4ca5994e329494f4cd39992331c94f4b7396e6334a835c6a302e52dce01b807d086e3f248358cbb16e302440024b6f806e01f421b923d04fe3f248358b710db61b9c39585d116e617b45b74cd3806e457403e843700f2207491e8ba11e1a495c318824520fa09b47e48267074e4a8c6aa809119a541f62278f0720f23d4c7cf8f8b20f6002c93e5079889e009c83c507b81c63d4a83cc14500ca2064868809127ea3f3283bc0911ea53c1e78380911d9d2e861518413082e2e84207923d006e495c40e8c231a1e3e1c7e18d4722ba170c780814511f24184835c03700f209fc9da83a7254523e613a861d0d3223e275fd06b028a04ec75f506b9e2604fc76450698dca440a7cdc435085648b48d485449a3f4f2c0a48d1e974300dc9e2840f278e308c08791bb04b209445d0859d20d201e47cd933ca0d30b9c0f68f9b263d2e868dd825104b2043c01b91af278a2e825f6c13502d92e8695b909519622e825a0cb3f17da2f9c2fd8b409def00f477b4fd19db63e847e84011802204ca833c25503ea48d464e50658bae33c2129c03124f90936129824d0695028605081aaa0c740d47868e86a01b07c4403500b810e020c7654aa395461d8a804c7491ffb1c343bf4f3b8a0e058479d4ffb907203ba7fccc8919161bd27eac43d0a8d2e0e0808b8325653f3e0a980c89e8f09ec7a34fb78bba49e444d4f4784aa351464e81f504424f5438e85cb0dce0fa437585ab0ec6099405182a126093c3600280911e8e495c786809d004e2edc7bb4f47800a02746b54f0d84ea0014048809d1e923b4e0fa8d6b006e0a8c0944d6b812235aa6b6c3a30d2135ae0438e4a9ad30a9c155929e9ab74d5c0664cef855233ba6a2c30706160882678c633217d33be156834a99cf16cc09340a5860e029266fc2a523492f0e15291e289f310dc921409d813a2f0c2078cdf103a00dc8d793c500f2062c611810f2376494439886db0dd21cac27b84f90b3a12ba611c4171a892f0e04e803721a6027401b8cdf00f2062c8e08437278a18e461183cf19ce0bf41e78fc924a21cac239859f1785339e677809d006e337c03c818b238210dc40e93c524ae113c7e48483048a0bbc673826503e23b4a611ccef013a00dc66f8079030a05c492b92991846009c22785bb19e22edc1f88d6b20fa3d1c449933d0a0a425c8fb91a11e1933be04e803719be01e40c591c1086e20749e292570c7209b413a8fc919ce3edc17a83cf0d8d339e122925119de35a46734cf19ab633c446c8d6c97871b6c372872d17853f26184830b04d52ede30e85bb0d322eda66fc2a30139308e00284170d621eac04e8639004e113c66f80372532495c08793c9278a1b1c93d89090f4e0f6c2dd83f11846226c868856d117219343d8848a99bf1eac04e863904ea495c08786c724f63edc1288259006e49b4151843300f2461c66f90949f6f09b415182f89f5715e42454f7990ce45527b2d1130449027678f809c99031c7494e410d807a102a04ec027089e027408685bb07e2226c2b68de9216640d4744410da06a04324bdc97b20bd04360028027089e16ec1f8889b11c20274859810d1a621aac13686390d8e095464082f8993b07d413d93749707421493048ef82c207a231ec61d0d32192a04ed035000a009c22786391cba0fc486888b9113a207c44d856d021a1ab44778c9d00ca193c04e8e37026e15c42bc813f1d0a3904087863c91df04343568027089e18e472e83f121a222e444e881f113615b41ed8c9d00ca193c09b85711eca23bc08081ef07920bb4911922491df23bc5c14f65804e113c31c8e5d07e2327444e881f00ca04dc00b801b0202014412c92248c9f193c211848a9e3304140b084ab1e3207a27aec161234d3d0e358848a821b043478fc4170009398612a91ba88e71cac3968802821b40d4239810d193b09d472d410d804e113c31c84731cba0fc486888b9113a207c08686c30d2e0f3c5db80650846187409b8ea7091615c490c4473a06a0434239826d000a09541e782f50d861a5c013930111362384640c2911906320474482a1053e1874232867d21321774930803d1cfd11ce08686c30d2e009c2398ea70a9316ec9f344738d861a5c1e78027089e4c042dd8c27113a434478f84230c36207c45c8c9b193a0194245827b21da0a8409b8571053e42640f7410d879e009c2278fab021a1524136827505fe)) (q (ReplayFast.packedGroup 6 0x38a130c6c5079e098245dc2a324e922761f4842d087619ac9b786688b5b351462140e381c649b222fc5dd20fe1a8c3508e1e884f317462c93b6841700b462e8c41113a3192071c0e304da0a2c241803724ae117c23c847d041622ac0cf88bb04aa37646e88db31baa16b422186a327c61b1417488bd116a01e447088af02e2109a45dc20b033e091401b828b115611f423c845f01c609b4241925703fa16b434b86c505d201e40b88d65005a357c70e8e0b0ee3170c0b945ad833e094412c80370866461c45d82ab245601e2105c47d08f210ac22f828b090600dc92b91fb0416091412a87710b5a37646e88d8b1b9e36cc6ea86a3005617749f1907f054622f445a85b300f223844578f9d02e21b14213477188f2495c10590c708fa117c071826d0516120c01b844308e2387470585dd0ee21a5c36282e9245e35923b8ce191c3a41143bb8e1f227e4e822d6c02d04160914241828b08f247ec23e80e304da495c2d68e1d1c1620642e185dd20fe1a5c35090450eee387a2d6c5ad09060a2c23c91fb08fa117c34b86c51abd16b6105825501c609b486a90450e2a17442d68cd288074a7c93d420b8546120c145847923f611f422f80e304da00dc92b807905f205c434b86c51aca35843b884031ba2082c40c477189060a2c23c91fb08fa495c6ec820b0ee1100e241828b08f247ec22f847d24ae00dc03c817101c609b417c86970d8a359465388b5115e22f44708d610806109e6e78db31baa376c2ee857b0f12109a6b2c41d083e110c6de8e1d1c16386470f85dd0f1215f4481c9030cf535868fd845f1ac236f470e8e0b1c32387c9fa85dd0f1215f444d889311c222bc213c67b084e156a6b0c45f1abf329c652c8b7112a4fd2071d26d01c600dc0cf8251194a0aac4274ca581c6067c12c810925da10dc01b807904fe49d49da801b03f62b8c1d38ca5171702ec8604b6f9a2e22d49f148ab8ca6120c8fd484f8866461c12a825905c20ba445d40e3a4da038c145848308f247ea071c40301c5066e2c085731b81038e241828b01c611c401b884f1b66362c6e88dd307e6160423e882b00f6066c6d0484fa4da00b4071828b0906495c23c847d0ee220645b7884f115615cc7458d9296df00b46e08e211c1e160474548ab805a213c24885731d1636ea427c02d1b7e227470648199b7a365470c84911c2d0f8e6df83e31b551dc66e28d9d1c4a124471444718886112c70b43f39b66362c6e984911ba9038e20180e2841748f493d84e509d60a2412a8457086a48b475c88ab210608a432c88192751038e1458483006e495c93682a3249618b413f9275276a117c21a847d00f23f240f881f90b9e48e41d3817108e200b4071841d088636f470e8c611c1638642e185dd253e2a9402881cb048a0fcc10544719bb237446e78dd50d4617745c38b8b0d8a1e246ed40e38546495c93a85cf16de00dc03c827f276a07c4936847d08e204949e880e30eee0bd4441805088e30e9c0d280db00a2091423885b321821dc48f943f3909e214c457889b0ab60fcc3c484951156387a6aad3f50d46434445c93e281c709140714d4b88324f0a676c46508c638a2675c6b71c61329e2458ca727c616147154ca79b8e3eac6e04ba1805a369c6cf8db11b5a36a444ec57b1d15207e9a68058903300dc155807907420bf2284c13f1e69120e40c8483006e498c8fb82590ca63c641288ceb278a4a645d08f0d004e495c93682a3086601e48c3818b267a3594676881f1aa9120e675803710324f1494c8ba11e1a009c92b93c9021e49ec241850904da0a8c66980790616062c92d8ced1aaa359c40fcd4b1ac2357c31ac5731d1514262418819021e49ec6758ba11e1a113c0138fd127ea227440f8df100c9120e40c810f006e4f14241826d19a649b4151801b03f210dc03c900700a2099c0c58259194d120e40c859d021e4f246758037278a4a645d0844f24da0a8c2158435086e01e47928fc9031614240f7853d090600dc03c810f278a0964128933d19624bc2284c4371f9210ac2ce83c9079e074c2848f9b0952129c372874f20d207e431a4ec9806e4f1493d8d45213137c6779814b207135966b28d670695349635b8faa9a3f00dc0c292b699d720640878c31806e4f14151862d04fe01e47e48267031606148f986e524b514262ce83c903a644142a084f50a12131a493c10f0b42249a5b9c7890d4e15e4298c59d182909862d081ef247605b429884e304c12dc61e7859f03dd22ee21990d5208a1c542e886e70b5a37c41a548018b361ddc4004841a62a014240ccb7317423c3401b925724da0a8c925842b086e01e4921881904da334c0fc81fb1862091412c804f10822b8c5b888ba994b099c092922491770a8c1368267074e490c786844f004e3b5c45d8d251ea6170c65248bb9f263e547a78f871a3e3e72420c03717423c34151926d086e11f403c881904da334c0fc8c3104b20914921842b08be492c92b8ceb000a0244151826d04ce0de40b89243089e009c76b8ec91e1e3b047aa8f4d1ea2330435185dd108241fc45d85b31f563e743628f569d93113c01385c327ea224c84b8f1319823b448358ec89e273c4c8358f169e0f1a8c83f4ed79f9232ec8574d25817619b268fc5dd0d2e41fa660c09b198133ae0029077089e009c2e18091194b3e7c8358f8a9863) (q (ReplayFast.packedGroup 6 0x1114700803f08fa380c92b827f276a22ec0b992390b9e0e147044195807e00dc03e847d1c0601e43518db9041622dc41e92b11b4a06640ca9251006e01e40cc827f05f20bd4362884087e7083401f83e381223daa16fc0911ef50836925803f1bfe3df477c80e3209e4124151803f006e01f423e904d00f217740a2820d08a6412c01f847d209a495c13f93b5117605cc91c85cf070a414a106c171007e177492b92551e7a09fc9da88bb024a173c56d4173886e10ac9444119882a2aea071c03f02e60464106803f01c5083601f82751bd905ce925803f02322e2c22381731e8a16f4071c0e31b9905ce34e844708ca23cc2b690a5117a05cc1058db91ef6016c1ef8415259e4efc2ee854d07f5082e9f18415012237f20b9ce0301223e02091c9c3040a274208ccdff1efa3ef477c85bd028a23e2071c0911e9500fe01f92ed032e00fc455848324ae04646358c6d007e00dc15180790246495c2418119006e37640718e2d054601f423e8e291c3a42dc86888b9089a371435693e28247499c9094119807e194c0718483115649c408c91f7048a048c08c803f23ee09643298f1901c60f6c92b90c7253249c4455848304161a740b98c451886373c93285dd0b76306a0b9c03f0202194c0b9420b9bae38447138e23005a18d208cc0e324e200fc45586530906067c12281190247374470d85bb1c1600b462c4119807e067c12c824501c649c445586530906046434e8123188a310c6e78db3276e17742dd8dd50c2a4f8c45888b882472e2c232803f1156038c938869d216e434445c848b1136214c130826d11261714016861d033e094412c82450ca6120c1ee803724ae082c0cd926d054604a421b807903e20c2c13390af041a0e9c5d0830f06962ae499b84ab1c41046601f819f04b2038c93888ab0906375c6338c69276e213a01fc3e324f600fc00790c90856048c0e891a2807f0f8c93d811905be00fc24192571c3a0fcc0878dc487e7046416f803f24ae120c6ce802b01c638b498090d111721ab42268c6b18da0f8c9f193bb1c510f8e08c82df007e120c92b81971bb10b7e207923d0c624e7c114c41708263f0a01fc197007e465401f81190906362c6e8929909063754237802b01c6375c30e844d0d3a4f246e785dd1dc100fe0cb803e824700dc864923d24f610ac217918905be432421591c1054e49ec8d180db0b9a00dc8c4828704aa003c07181a5024607dc089869f0db60c8c2e5822885bf4eec275919c807f0464071848324e213e401f8dd118c2317c6ca923d24f600ac2dd83f1113615b431e87591ad200dc03e842b086a11f475c8818807f046424183e3054e0aac01f8c3d1876100c6c5403f87c60aac153829101c649c427c8119090600dc01583f308fa00fc16f842724f601446228c4324a1109e34e84650c3a120c0898ca7084d0fce01583f304aa36cc46c8dd487e71a7402883f326022edc868826d117216b49f18c65253d0fce6208c3f253d0f8e08c8483006e01f421b83e32486362a1f1c03701c649c427c807d0866461c23e8435085601e408c848307c606640ca83f304aa311492843f3805610dc34e861d19a6490c1f94cd380aa014427284eb086a10ac29f875926324c021f1c02b08ca18741ee93010b76226c868856d117218f49df87590ae2066c1f181670a890f8e1f18e20994f3edc98048d98d3a4f8c78a88b689f3038c08c84831bae319c634927b1ad200dc27c807c8233065c08c4827882e104c83042df806e0f949e68d4b230e4a7a08cc11924ae120c6fc411981c649c416f811909064f248fd42df82324a6424183dd006e0b7c30e90b711264f2408782a300f206144138173806e0a8c03c818b24da10dc7e485c5278a00b4241869d00a2496c122817318b9209e70c8ab91b510b7e08c929901c6120c70d8c671b3631a4713846527ea1a8c44990d1212e22e49df8d25162a15c47178e23124e043c4138b7102e236bc09b82de823300b4071848311b209149cf91fb0232386c70585c518b3177434c907e8233120c46c939f23f60964122802d0232109c2ee85c31e0d0466232848311b24e7c8fd825104b2038c1ee803724ae213c34e861d216e098444990d124da0a8c13688b9086e01e4133848b1f9205c41bc820b215e2e8455c8d99212e2ae404d8119038e370246cc8d90906492c8fd48d991b22e2e23e926c91b300140718483006e495c676884f0d3a42dc13090d124da0a8c13688b9085610d417c82f50916329c3f7819b00aa014475c8df2909f370c6aa8e2684c300b446c40e3890600dc14580e3278a09845c5926323ee3114621825904a2213a5c5c48301c6098462c8b8b0886334a62cc28b24ae37646368c5899a70a2c6e88c6118b349ec12a82891d920a9c6744b8b84c2038c14584832792043c8fd927b1b1631146218dcf1ba200ac2ee86a318b200dc07193c5048a0964128933d24ca41fc66682e10b664352130c1fd006e038c9e282610202347c22f484fa67a213c666445fa4da09fc9da88bb03f62b8c5c5426181c60a2c241925718b209846368c6b1a55098662c825104b2038c1458483021e0984221847118c2317c2ce933d212a0b9c0f6426181c6043c62c8d1f09060a2c9cf91fb048a00b401b93c52532495c151862d1f9234b499e826118ba170c22f46e78dce174262cc0372236) (ReplayFast.packedGroup 6 0xc420b846700ba110c1ee90e51a3e40e44498501028225ec84b880724de186c0f8837919c63f8c13e82689a5718dc214811c9a4718f40458e869a3f105c68590e51de6417c81c4637882e18f4743844301163dd46858ef30056023497d8fe321ca40e424e857309fe18dc95a4d0b8c7a3a1c6718d0b1fc5345e31e92fa99c718f46714d0b80e6105c8318cdf1bed33a62a8811c99c702347434cd380b2458c91282190191234e1e692588a5311ec8c944419e4e0024720411d800a04746fa84411fc200240438e848883001408e80931be9047608e9093207d047608e8e850c7218f480c411d800a4b4413e805d000a0474232808b00da01a47b990190882116422d813702aa057c1ee9037207e3cdc7788963093a1874280897b11a61214294411d823a410400291ad21664b7208ed041000a3ed4669903f203218f4742808d01163f847b990e5206e338c08e8893212e09f42dc82a5275605540af83791e6e47a47784ce3a1ca40dc24e8ef119bf057c2dc4cd3800a0a2c7f08591011a3a1265ec15f00d104ae23f91b10c660ae400b8019087e01fc09591a4997310449904cb58ec234c2657ccaf20ba1ae47f84caf8d5e1aac7fa4ca7810a38e264dc18902d93266833921a98e74d24452867c98d710bc21592e1259a0ff233ec6990bba1874235867c98d31a1c1d687a298cf16f46e64c59a11608fc378834a988f005402a4c3fa5aa4baa618cc2d178a30be6168c2e97972f2c5e28c2d18612f2e3da87bd0f5e2f2a61dc3ab057d30be3e48c2e985b1f3c3dc8c2c98631ed43d68bc6985b1f146164bdb875632c25dec7ad0f6e2ef25dbc2e706d63eb25d0c5bb0b86375a5c5c2e922f918d622d8634970314340ad854090a71ddc94941e9a1de0584429937d03d12dbe23d86950d1e1e6c3674ae399aa199256dc1890f0916be11d85af0bc92aee1528cf10d2a0bbc8ff93aa957307d49f74ab1862e053c422886c86330d4c059831884df3f641378fae955b02447ac40dd81b6037403d49c3800a02346ee49039be6363c0a08da291f32ac42708bda91b301f41d5807a91771d1c1be484f88ae1ddc97f482f84f6114a40cc4f9083a027440c44f989f2213c04388bb105e326245dc84f0126002467a48b1861243ea456c43300f922ae02184790811214e0b08105252d213e27c8c4a905f115497c44f989f2348a410c15f10290c36183830d02023f3a40dcc511033021c6424815860e0c3485a46ef860e0c34556469f86160c1c112465388b6437a31ec009012d18d60aa806a80cf0c2c18480668c630c2c18492b8883b18c420e8095012630fa318c41d058202540468cbd18e613e404b45cd8cc6174a2d6c33d06760c2c184826304d218cc15f44f98c5a0c2c184828504d1107620e84f9011632e220ec009083913e620e86f10dde1b8c18586f3061231cc0488c350516120c21b8c9918ea3fe4642841109f209b42a6d34700d913e618582611336326a241c28708a511c6185830919bd117e144845288ab0c2c184827f2571114e12a8d44886f0c2c18683e51035107665a841d012210dc623444d8e0a4e5221bccfb084f424c04b441d98f6022c65a440388a6113c82543f382763d02006c007001a4b3a1f1c82f06290f861e5923a870b2edc6f4800127e223ca16fd0c7267e173c11142ab8e9e1dfa151c44f08e1083622292cb116e2c52105c3671f4d066622185811e46417a0bac47d07c105ce2cd877708ae4f04410866481c71114456403f824a05aa004c00924f6043c004803705464fb2004c03f24ae00246a18009007e05cc0718009007e4f3469a8d39253234ec671810f006e0a8c03c8185195e14140ba8c311a7d05d6224805b07be09d42de8d0b11e63d12071c009007e32fc0718173832e3152071c009007e024469c4009807e495c0048d4124ae00fc00480e3032e381a071d257007e002482880911a5e3e12004c009006e461c219926c8013065c0044025888e111482b400981c60094329803f0012412416f8dfc804b00dc9e28101235e47dc9099251267a499c17380fb09a207b2004c03f001236e40718653006e495c0128da522ba4ee40cf840f1c06431c0ba861d02e638120bac5051bfe15ec0ba86a30bba11ac1c28e09041606642228e051c021b142cd8c0c84170f7c10593be804b038c01b819f04a24aa2004c0e3007e00dc1518079025207e49538009033211240b9904e8013038c01b82a300f204a40fc92a70ca6495c0fd85e924da11f401f915d0212067c2078ae3001205cc1068fc1004a4162106c3df0d464d0c30e80251e962dbc78e402584ea1a8c2ee8091004a16f47c14173821200dc151807904fe08349da402582e62e02004c037054601e4936847d086e00fc7be8fbd209a3cf4012813b00122054032826d04ea099c827820d874e117a004d097214a0024904420b9a2e22d2071cd2f01c5066622a84471bfd06560b8925481c7065c0714173a18e0bbc60d40e3841600fc0718173103a37f20b9c03f0416038c15382ab253e352c6fe40e38416066413680e3007e0fdc235820d0bba0a8c6dc803f1c0a00dc03c817100fa11f4351803f1b22065420e841f088a38040b98e091c060e162bd87891205083601f8dfe841700fc1f18004801300248a84199a4960834071803f006e0fcc6c88dfd1c0a1774151807d032a)))) (q (q (ReplayFast.packedGroup 6 0x16cc65c8c6a9837020c8ac4be39c36022c6c14bc199ce2ab25afc16f1782059a5adcac70c0e2bba5abcb571dd902a619186e101512d5e5ab85ef0c1218145af4b5796ae17e42fe8b5a96af2d5c3088c1c97bf2f7c5f18c1b0c1630725f1c5f90bea307a5efcbe317be17cc5f04cf38c021814612423b960a17c45694011802204b2094c23b0251334e21d8cd1803e09aa65cc6070bfe26ea635c9bd1522180c5414b5d96ba421c60f8d5f18392d0e292852114a504a612093ac808307e4020812889331264556c109269912661ce810f06ce0f440fa827b021212620a4cc4d1a42052465d42a780820a9c03c482b8e9e42a240bd0031b1920366f2808d1afd1e763ce8809a5ea024c96f479d9bbe3fac0438e6e8c6b406c1398dec8813136420484c689330d9c191871d26e9109e10b8cd8832b04146db415d888e3342032c80d1011008e00280651bba06547ac802325324e02011c1951eb204740ae84271cda47dc76e810f00b2103c20c800500463f6a213c0650c6905760028427049e095c08e81951eb233e467a815d1cda00dc84a91a323b601e42198fdb082a008c55c8edc884f01946ee800527021e7421384191fb5109e7ec879d081e01946ee8005089204742138fa3032a3d648b490d11172008c76e81e91fbe15cc8d88d1e804701946ee849900451e76213819522863d62352c4ff0ae636ba213c427000918d681a8ddc884f00dc736815d80ca021c6ee40659fb206547ac80651cda4d4c793805f253204740ae800480cb01740028065023a05760ca8f5921ca3f7c2b9815d0c6a186c44b8fdb0a4e3b740af8069084e22dc6a5463b80b2458c9058cd28a4f13fc2b9844b093a417c449889921a24e9485c88b90a4e18ec58a4635832a3d648728fdf0c6a116c79390df10563b720aec1951eb2103c20886a51fb50196002815d082201920aed093032a3d648728fdf000a119c40b88b71142186c5568edd02ba15c42bf8d3108523f6c01883fd0962410c7f2879d0f363c9c772856882bb417c44c90b9089606547ac815d09163c9c691879d16852ab630d81951eb243947ef8005102e228441183dd0c423c9c556889312c63f940ca8f5921be10c491f85971fb631ac1ff82910bae2dba556c1951eb2057c30d90b710763e8a40bc1951eb2225482f8edd21be057c22d80690c36109e44a90b705023e8a0cac0051fb2022c7368091084e3772032c4291fb5008e23084490046065469880911eb24a647ec811d1f42025c6928fdf116e167422b8817112a019465c813f092a2094793419588922ab42d092991fb204747d080971fbe1ddc22b8f25086a14348d181951e4d12661fb8463089233e467a826d093234c42bc86b71a4a024445b8f59112a3f648b4905f1f463f7c77382df0b3a3f94366849f8bba303224cc26d006e11240118cf919ea12642bd85731eb23f7c0878fd9012e213c3bb84891fca177424f8fa30b8641fc492c2452235127e01b8bf700a20914127907f212a16cc86091a289331eac1ef83f708c61124011805b19ee33cc0488f590b423f6404b8db1109e14643bb8fe51a3e3a2c2ee88b7116a3e8c44a850305be32e41f88c0f0932127c2da89249b63021c7369299023a3f7c27f85731fb236be0a584490046104424e92b49b5b12ac79d4669889e0fc228ac62d050643ec0fa86690cd617242e38aa30e9e471c37a8515087d2dc6883868c90ef001443b8ded00122aee0438e7c90ef00146d686ad1b5e118422383df0b7636c443b930121a222e424585711126429444d880b1e1a18e431e8d7700ba00c49a483fd07fe37e425885d7054a42cc3198abb24d634c42bf8fab1be604740f4850708f6363c2b292bf1b4647fc04d900d04d52aee2588571048a1864399810f09ea2aec08e8579162a34c46f986c3079e2dc429e8804957718cc23d92bf157521de7868639005600b46c78f471b9521d643b852b10ea15b4449864b0a3a0fb26d8c0051b5a3c3431c8db70c7a36c26ddcdb71b63022c6bb4dafa0263c346f74dad882a105c8094dab854a4eaa6d4c74f20421df26a0c2191a81369e14091eb086201b23a8c7510f41367e11a82be9b371c7c1134d69a1960a62658c10f237609641288d69032606346588f6924a135a608781a103da42140294d678a761e026b2c62d04cd1d563aa87629ac31b7437585d29abf17dc5ad4b5d9abe35845ac85ed16b9358630385fb1835357e30685f30bfe2d5a6aac7470f1d354e9cb8e4a9a971ab458a4d4588fe4c9a254c4a9124535061b2937a97b708d45ed4d3b86d24e3269cc30706ca0d2a697c3a103b606a21e0c39321ed0ef610c935686530f0419483bc9a571f746344c2d911620d407680ab06452f165e58bc5185a2f22691c6b50d3a3f9261fc61b25b630fc6ee4d1fa77e3f920a2c149028a3bba469c5a111a532e62218cb897971e1c5e54bbd8f722ef2429c45710a50e16209838482bb112c0ae4d17888e3d12415c44b1055034625580d0962b111458a4d0b83a64f62447c389111d0c66385831891770e5445d402588860092201c449080503ee01c80fa998f10746634ce389f2354a4bdc46f26650a5e23582968c37001430d901a8c6f13542b7461b8c6e04746918f750b2e043c30d8f390312345c0aa81e68c3718f497d8d231eea342c779809b005618f47438d2b204e) (ReplayFast.packedGroup 6 0xa9c11d8afe854f0a9c56685ed159d0a9e2fd860715f507de0988acb015202941a1821f09321b8402583670e3a33640628307084e07dc21c843b09b20a9a57cc43326a11b861b3871d064605945688acb0262082c10a812d063a446490b92ff0dc12b5e098820b042a02a409680a506862bb4062836715ae1c7425e8cd895af04b4098820b042a2cf42498367166a2b2c10f8ad109d61fec37044bd843e0c1c10e8493221616a425e85e28537218414d4acb821244da561c67722bd2ab656b8553157d13c638984f09237086412d46e1820a0f5a278c109064508560ee9378841704c40548ad1018a082c22c84f103ba420c8bf80c107ae1b84389934d0b36248c8db84391236008410a806c923700f40258c0089e3082c22c90cd09e1196e1af931084172b44105810f07ad082e084820a863b0c7432d490d958601d457045138a261824941451395fe1844566420b86ce04c418380a50686462c10580a9269a0c8c36f87130e3a13c4216851300d2086402a803d1559144e0258021042a01a2278d1c92699082e0608168826302941d0838715da087c5688499018a082c218843d026204d40ee908301820f5c9a691b718d6144c62384eb09e1082e05283a115da1264105842f167e04d227dc0050046025448d420b814a0e841c38aed043e2b4424c84fb041515de2bb85731ebd144e10c806c89f703049a6917f0e3a1c4c0ee83d709e21fe4275859b18d601b410c8b3c89e303049a687ab22fe1c7438986df0dee1b8484180c50ff6243463590d700da0864278804b0832136403c86c90bca15a433884fb1596144c5898b2d0be22c9a565cc1716aa181c6054513837a246a27dc4fb126a245c4668acb0a2606f42a98af79f223d8c0468e528a272bdc2898b2495ef1cd41af8b0d0bda2c3a565cacb16362c843038b0a95972b2c39a835f168e03d45a54acb97fe03d45fa4513962217c459544fba0661e3c3c98747162e2ed42a88bb089e313c46238055026a00f428984fa955b17945ab490d8a1a14fa21ac1e31a0110165ad8ae888032be457b86071595082e5768499014a0e849cd9191269904b605283a115da087c568849906ce04dc10581e307ae1fe43fb8401273604b4098832309aa005421a843d0dbe1c742758691080e17a44868bde88030d9c062849915a22bb410581e307ae1fe43f8840508022ab41b3816515a2082c0f183d70ff21fdc10c84eb1679101609b9205080a2d041339191051d2d06926816508ae19aa105c10904152ce67b08f8f011a394248dc023000a0234725420b95a204dc05283a115da12641058b39026e246c0968131087a2cfe00d826a967301ac215842f00fe04c4582cb0500462cce7418b07811a0012582c005160a02340114b059c6e05047204afd885610bc2b54aef9a6204742bc8004814b0d9c56880a495db2b441b3839f014b0f445e080a4847b075c1d081a4817b0e7c11e80a481530d9c05e80a895d70a7c0fc934504d52b46084836706461c7464e934c923704dc1058508920b36140458dc4920710b421c85408a13240c75d814b82961422317cd6b1b75183e43b861a880b10c47ea40f58aaa03d2126c72b0e5a1fea0cad2010c3504a620282a6802312640628367060e2ab40ca872b0e26444c27784ed064645fc1e283cf07961fd43f58543017a09340078129240a04cc0088435120904a63078aed158e25bc2fb812915d5183e307897d15a204a42fe8b028c1f183c2fa896102522b3a249c4930c5e2b3c2f98ad08c5f183496c449395a62c1c2fb8b04832b2ab424c8aef032a0bc498e431d863a17e43088ace863b2b1c2fd8aea854f124c131c7570de9090632c85ca843f1cb41d180a4832b2bbc0ca82630c5e2ab40fe82c106ce0be41438215043e2cf45ae8b3304560cfc1208afd275a0c8c89b86f70dbe2cfc153831d03ba31ac98a859b0f56246c5ac8b39161a2d3403a8489037a393a59fc88303ae13ac20c80090ff617843cd81a8863b18bc1318195155a2bbc17c821f06ce2d7410a8b3d1666090457e93ad063a0c8a57ec9b70c1a2a0218ecaad063a1bdc3178263032a2bbc17c821f15fa085459e8b5d16660cfc11581fd0582043c06293150f5613ac105891b16b22d245868b4d0362122428f8f8e92370d7c125891b0e692bf657e860d15992cce556836700962ccc59ac3230dbe10642f24b33817a07dc9d68b3187ca1792577c19504c62ab41b382e3073e0bac59a8b5d0e3a0c8c8bf80bd001e2bbc11e80a5166218342fd8b8717ce2c0a598cb330be62b3c5f38b3096672b445f38b3295df2bbc59f85f31376085a59fc9b9084d2bbe30685fb1512109a0cac26315de0bac59a8b5d0e3a45fc0ca4b35873e1cbc11f80a4832b2ab40078aef05d60e7c171826306ce0c1c38e8323017a2d0459f8b61047a0294275819517122cd42fb8b8c832b06545a885f717ce2c125a8cbe7160d06565698b5100c6071c0ca4b6196c2307c2fb89bd042d307e548821696c32a2c10b4b418e5e33bc8624b3f96822cfc61285fd16c12bbe5568499183e4c7232dcaef15a617f4582445d8cb6117260fc62f155a087c14482f1183e2fa630d86ad00092f9e0318c4c97831b6c08283228c5f2f04131c2ed09320b9c556821304c512f623b8691087a12f4317490d921a33cc5f485ff17cd31ae060816e983b)) (q (ReplayFast.packedGroup 6 0x1b0c5e141038f361b0c08184d710052d5e2d785e507d2008211ec0db04792d4682b85bd1f7d2d3610d90ec967b01d472e48a3967a228a40dc235103504fe002813f169600240438e409697024c0114771848e1dc25a4cf2f013a186a5a3cc1718321f145df4b418d82346259fc0b5062d11363e1851d08992cf659e8b6b0f5a2da259ec7b90f662e4a451cb9716da1f145ca4535850207d429a88a2966b0f448de9170965b10ec00f8b2b873a0e7c1354285850a4a82593c01900a92c963b68773238d2c862748a2496370e7485d4b1783f20ac41574b118e320c8a204c0c12699037e06f8408961f0e4c498817d109b21344404743874206a22d3c7010e86169c36c451b88860f7430e851a95ff00140048e5b161e00140048e5b08ce01748cc8faf08b6186c218842b25863ecc0878897045216ec57f8b110c3a3ee42dc827d1627266c1528dab02aa19562d7865496230f74588811d0b2e21d4280883f1e3521d61ee844510e92c46222857309fe14aa587c08b1e912c36172807c961716142bf8f709613165c658421584aa0854851805904421c748bf4b01825e142257fc6bb0d5a008c57ec28b0c352bee138802295eb2a8c3354af38fbe1e8a576c74501492b868b58e4895bf0dac22e45358a6a089a56ec8d903492b6622291d509152b5e01e84192135146e232869d0a364b3a56ac4131e192b4e04b813095a30c0c1c6909f10312b3e8958046959b148405a845495971fdc98a486f8faa2f6207ac6fd01ea21bc39a4ac986b61bf40db8fb111fb44348ad48f386de452a417c62f00090eae37e848d11b503de1d580f690370eac47e48198e0a0c523b4c48d01661292378c319221a0caa36bc70d0cc647342e5469f8da21b5c251463181ae03ca2a6c555073603d49b68527919e24e2241c71326b10da63898369064906e606a81b9065503c606b80f088e3035c24680b30972443c07844558e060c5c4368811118a24b425186d70ed110de33282890ba10c2e67a830b061210dc13e8526886f11c467a845519c6344c00486310d3e153462f8483086d1536671809d0a991a7e6468819186911c667a84711a4d18c64178cf48a9b020c6634453979630c45e7438583b601ea033c38504da18c4229838504da019c364445388aa0e14229826d06160c24293445388a6338c24183848a4f4d1c8cc4483989609d466e4453870a09b422943858de200241c286f10906317c13e83850906317c18583090a99120e1c28c8d0de2115467186f10106331c04e8d36870b0e1429386f1103610de27c861d0c72107404e869e870b1bc42938483086e13e46708d1711e623dc85290d1070a2b1c6998c23216e3392563c0312739149e2938d26958b05b40f34385990a0e146444abf8126312a378c527000a13e431c86c88b5b317c0478cc680cf019c2d64527957e149c3498ac508e24be234fc6f10dc631442e58417184e00b462182550d3d2b160048ac68d274bdc56280930d252afe29386c1157d149e29386390de713e4002452799c61bcc29348218bf22a0a379cac9000a023403390e5086e1bc437186f31912324c20a85cb1042321463884af0b76127452a8bd1230e01346618b49048e31d2564c41d198e022464686938c7a34da293c4710d9e10dc3618cff1a0610748728ac718f60174683841d082a34343d586710de21b8c379830919f620842e584af0b763284293849d1a122ebc3cd869317f12b1e31e8cfa958b18f46284abf80ce4be22b1c563075e039c3d286ed098d2ab61cb80d510e11b862bf85831ef908ee34787a2842708ec109412d9f2e04b471045779ec615dc7b045e3811635d22d4c3e7085a151425745438a8636248058e328a87150c6b7808b1b29150e80580911c79144e3ab91c689e310b433585d2897b13ac02a44999d52361c0488e5688bb0e7c17583d8884f0e441be43f39f120fcc706440587461e92200cda51c0205046c8423b847632dc0498cc886ff075c03d431d8126413a10ac25504290a9e6598c45010631e211dc08f0122341210fc0911c9908568ee805484273104624809518c1082e6df8e17011635fa0fbcd971e06024c771412d811e04b20b2c42d087619b2098c0910126021c724412d81224002094c1e30ff20f62024c36715a2012419f80c5821e0f42054c115216102961c9837e8097154c1cd936c80930d9c278813104160854054812d014a0e84576821f15a203141b38acb009207dc215842d0862012c2138081047604a434884350a86100457e86e1054e2b1456a8abf15922ab428e80751d5504a61b385e30b9e1b7c9d6832280970d9c0628499043e02941a1812d026202a4105821515962b4402481f7085a10bc218812902ca012c202416586ce031424c821f014a0d0c09681310152082c10a8acb15a201240fb842d085e10c40948aed0e3a33640b2821309d6150c22e84bc84272b1c56e8ad90586008a094c307081e144c18e871d084e442c2d4812880930d9c12d8049009e0874109890d158218144bf8020958325dc010490d92de00820fbcacb0262082c10a812d014a0e841a18aed15a203141838ad7086a150c0fb85130802101402580790dc20a9c5628ad5157e2b243e1851d00ea06f4757918b1ca10a9e3038b0115be2b04579851d00ea0a9a370caf516122b844868ad30a3a0a9e1658e748477) (q (ReplayFast.packedGroup 6 0x2ebe19886e32295227e21986c120ca0f94160830b086610ec36092d3113e2ebc60c8ab2975f10b43608f9c913f34c4160830b183e1b0421d842d07d210cc1f2866b0cca2f3c5d78ab30bca0e8c19a889f07a9307e219843b0d824b4c698842d07d20f9454491570bca307419a833f16b22a0460c930d17e22f3c66a90e10b2e0f5260cc43b085a0fa421992030e9244ba60bc0871d2d2ffe5ff8a8c9817275c4e985fb134930064d687c513792ffe54587c5145d2fe694f926097eb289452387c514911b86370904b0b0a3dfa5e7cbcf15262a443e28a3297e7006421982e300f92fc65ef8a7714f21f0453a4beb84fe19aa5f3c98112fa1f044bf4be5887200740e88bec97bf2f7c54987cd15312f7e3e387c315212f7650087bf14192f5e2c18a2a97a32f443de87cf15352f565ea87bd0f922a725eaca970f662a4a5e8ca390f6a28d25e7cbcf146e1f0451a4bcf8f9e1f2454c4bc18f9e29da5dfc89d0e924cd25dcc01900a518de21c84330c6e15aa5d6c3e9177226e4301860d14fa2eb45454bb987d217cc2fb85eb137a2eb44db4bb58be617dc4de4bb187d200641f291570bca014419f823f262a0bf25d7c697087610cc3478a8b05c218344dc4bad8e1e293211bc2370bd12ea638c8224961b00642198b0c973b0a2c1eb4b95950226dc3068a82913f10cc21d86c125a60fa400c83e52236227c8ab8b94972f0b843474b958d1e0b8444e4b938a96131a5c8d38f06c2035c8964b8d8e2a172a17bd25105ed2dee87b938516d12dd606b836122721cd2105ce171b7e082c04a80091bc92d162318faa967f118c6924b199e1615e4784414b82963af477d4ab396b2442c3454aad955a2acc5bf87b516f52ace3dd87cd17292ab65c68b910f6e2de2526c5d10512172a525c65f0fce1e02496c8690b7a0c52235c46b24d1206e1b8881a92431d2438687d50ef911d62a7892f21ea4db419692e287c714f423a435d86ba1c1410083e3265923761b582f322d906ce59f81b31ef10fd63f7836305d63eb2162c2c5069e420488483f491871d3c3c1485593e61f144f841478df2347439a832d2259051642a8145028e37ca42ad3cb1b6d097e01c825e894b45bc194446981aa0e3443840f1891a03c446184a482f7072c07940598df21f0c39a4011802211a40bd805917de09de17883d680b31a5c02c8276802311a40bd836f00211dae1cf82e707b100461eb801107a911a63fa84688dbf0d4c34fc0af0e0a44420bdc1b902f623ca2d3c8c7107203b20bdc5a102f515a63f588f28a471fd439e44f3837a01d472744698fee09da22ac39d10a90dd606b832a83731c445ea870d0e6e0dd422a81b9177111563898ba906ea2acc1a9871117aa02cc39b83030e1e2f943868bf3172640c4432886d102243d4462846909a62f7428e87cb08a90dd61ba8b1909da2f7426d856886eb1cdc1ba888317710dd639b83751a6106e65a28b9d0e262ea4181870f17ca2fcc3818ab301660d4c18b886510da204487a880f118a24b40dc846909a62f7428e869f08aa1dac3e386390c922fbc5ba82f10d9d11a65598703092a292c5268bd709e61ca424680d7121e12e455585710b4e11a427f855b0a4623720dcd0f50e262ea41a983030dbe2d740dc8beb17ba134c5eb872912422ab41fb822b0bc92e4e5c98171036e2e5c5ea84df099a2f742b4cbd70ad233a25cbd11317520d4c38588fd06552e4e06a80d91566136c5eb4b45a2262ea4395839f06de23cc37186df0e221c3c5ea8b93168a0b9c11a83d90696096c84c81ad01a607f43788ab297272f9430185f117de48745f5437586ea13b48828bdd0f962fca5c4c917008d2e1e2238e8096db07141944b5b81ae2d6a578c663241d2b2e0e480ec90bf447421a485d8a7a43a20aec46502b9216606b86f0908f1c2418a46d1a6c207f412d4435859a0e2c1df417b8fea09da02cc17b17520d8c21a834100920164176821922ce18ec18f405982f62ea421a8341009201620bdc17b086b0dec5a2885907ae0f54178836f170e2fba1bdc36b05da0f4a0bdc387073a0e7c1d0837b175a2e7458c81ad03c2078c5788ab300ea045c1a980af01aa05ec424884710d221f418b86d101490dee1d0839d07ae0bb4178827700b20dec42e84e117a90dee1eb82ed00b20e7c5ce8b4505e209dc21a84ed17e60dec5f286631acd21765d68b1915e206c405a81171d8a4e6c788485983c6016242ac1dd2379109e1b582ed07a10fd61c583b886f7181c5f84299873e0b8c1e84011873a0f141cf83c307422e7458c8011168a0bcc03a827715962bc40d893311c9509de5f78bdd02cf1224002401196ea0e7c5ce839d175a0e8458c83c3078a0e1c1a082c1045a0fd403a829910be2174434885510b221f421390f906f61b4439f8bf3022a045c8928af117ca080c9968277156601840088167175202ac1a8831695970bcc5658bf31aca359a565cbef1a622dd43ac86470f82186c5f890470ccd10d60f0843505e20bb45f78b4516da2b2c5c3c60d17e12db61e28d310f8213b45f84435886a008c1678bee829f4dcc0a7884511012dae394832f119e12ea0a8c14f027e0542587c117161d2da61a9938296c302d405889448273454c09f8db9027236925aec72704622ab25adc6ff22992d66345823f0d21239e66a88e6828f051c6c7479b8b9e) (ReplayFast.packedGroup 6 0x2ef45a38a9d0f9628e239cc33f066a006488d83d88dc30914698801915162a3430887c3148631c453841b981e20a1411d8d3103722a2c5ff8a8d13721eb44838a8e83730fa41f281b90bc114561f483e514fa455c4db41b987d20f948ab8683137a26fc3d689c081e30a141c18d3107d20f9407885e122ae179490e8683222a0cd419f9105229606e428a83d907d20f948ab861f8032446a28aca37135a28b451c86090f6228942748a2a8373444c00f82251a6214540dc8a8513e60b247d28205141506e669887cb0f6629ec54384e90c1206e228ac9bf0f662702078d113050a08ec00f8a0501e2197c32c91410446274c4dc82011f5d03c6889823b140a34c454687050a2a2a3c3d88a7109da137c269895514ae03c4532451584762a341c1851522ea28ba28ad113140a1c14698801d069e1f2c53884ed09be25540668a5722b602cc4368edf101e0ed41ba84d314c90af654585ff14f90a161c18d310a2a08ec1c183e907ca2a248ab85e5066a0cfc60c8c1d057a0f4c519423b850a187c39c86e11a620e0c11d85158d721adc7f542bb8436096a11dcd31050a250430f87391012175c1c1863915022a44519836b04760aec28a423b9a6210ec21684330cd62a4c10d87ad19aa096c54b833f046a08ea4a0c43b08664b4c61a45158cc62274216851490132ed46118a908e733064404836f146617dc4d6461f850a34c44a0872b22262ebc60c88090e72187c5df8cb10bee1f244db8663137d32c65df8a811376198c2fe8a93148a1f2c2748a74977f17ac2f889ba92830a1415e86e18bda17ac54842bd87620e0c69882bd0dc120261b98c188dc30f9c5488bcf15061ae45e8866319f633f45df42bd876218e469883e70e661f3c3dc8bcf15022a5c331872d0e92227499a82bb89f234da146c72d0e92471a142c2bb057a0a340b29141196232dc4a086e1003e089c1b2806707061b3414282d5101132de51a8cb38bda28b2658c2bd0bae0e0c62386cc851b1b8414683831943008c649c005190b024c6f64c7b95be27ec40cc34f1031311e5db890715f12b7e54285ef149125064eb85ed13a11b861c182bd05761b84698801908661b344a085ed15be28d4142879d00fa1a1c54d87b31532197c13789d695bf0e0c56f4941870634c45418941145a2b7e1b590cf04b5250621687c5150a197c036826f13a120864a08821148125062f78c468dc30e0c15e82bb06e6096c19f8b8b0e7a1c4436e86f7249e444c2eb8d31085a0064219801d07ca1b3457c87a512462b7c6058c7b14061b846ad895305a225042b180808dc3043c27686e114dd31ee2f789fb18f6252c08784ed0dc228fa63dc01d01d6356c9408940981728ec2f78a5495bf1cf4388842d1246444c6988439003210cc00e804f09d2135c03e8d5b0ace2b7c605894114a629743e586e10f3a289c63ac1d300d5302e2168a0b14021e743e586e100d6074c4fc4adf885a256c4a8879d0f961b8403581d3129125060598ef91dbe023471c42d1940629544a98a6301e30d4c07842bd85760af432f82d10be217ec2fe8a851506290488984e3140629541a8870509ae13bc53180f112a50b4600f89b70bde17b44d789bd09c6444c11289a9136226fc21c842d003a13a4277853f136a356c4a0851d01663bea15ec2bb0706007c0b28223057a0b444db85ed137a444c4d4876b840e3eba168c5f10bf62a0c889910514060dbc1008a2d05a23e9215ec9d10be2269215dc5d7070634c421680190866197432c876b0cde302c03682bb137e26f43d689c10d9a1e74343807c8577019c00c843305a633f421b879d00fa0aec15e8b4e914702cc76a40f1816603c23b5c8a318ea411c32c865d0706006421990d718f6019c343876b04ae20266ef8cfd1fd61e7404892951eb51dae698801908661dac54c89d71536202416a87b100f628d453b81db15bd1dae69880190866095c64289d9153a202416a87b700f628dc53c81db0ed53216698801908661eb43e287c314f628e440483850ed5228e1c18c75208e196432e85d71a6210ec2168433190a1a545db88a3191301b4137c26f1bd93216216801908661a1c0368c7b80fa1e7263cca4714921eb45274c7587061b32635c85513c110de1f28ff30bba3fa21c1c383086e310a600cc01137d310e1f290130bba40721c1cc430706196432e83e507d210dc2f0801f18d649d2638c4eb00a119be1f4801f0cdd31ae69883e9003e0ba41758bff0cdf19bc38785d08707310c1f283e9086e1784698843b003e31ac53e8c7102ca2a8c132826907060ba41758a8f137228bc3df87b90c1229c454584e9148531c617882ef0cbe28bc4dc8bff151a18243e58a4309d229c2635c43b085a31ac13f866c98d7310c698843b003e197c13282e905d640bc62f89b7145a2a1c2fd85fd0f7e2a0c52084e914dd317e00c85ef0bda17c44d789bd18a313bc0284c478bda291a621c2c1061610b4698843704fe227461a85158866145261ac3e507d2178469a8d430bba1a845444c31803e444c613d04704412eb65d68c2595222a24611c5fb1375227e4f789f10f8227ca21bc437113d307e21d842d0cd60b8c5e74437886610ec36092d3085a0fa41f29113175e306419a83730e7217948e3861f0d161d2421b461f885a0fa41f3925f0ba2187a60cc43b085a44148a5870f0cc9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c467d901b0c92271c247875f1bee26b23afcfaf040a4d5c4fc448f850a123c51680f1170e28dc80d8649138e32e451a875f043234ee30389ac8ebf28b41f4801f07ca08948ab875e99732e1c24784cd087210b400f8cb90a7e1c4469d873d044932e614284cd1a66007429c8a27222613b44fc8949019a32e267dc285146603c467d8d30970f123c2668d33050a03c4698853b14562e1c51987bb0f9a28e44908a34970f0a14516801f170e28d48a08f64970f0a1469887b714722ef43afc5ed145d123e26680f107d22e3414280f11a620fa42478adf179d123e14281fd01e234c451b901b0ebe1a5c28c8439085a0fa42e590e30e3a1c3c513853f13f228d42b887ad26c228e44368bbd118a163c51784a1023a00142fc848f091a2e1a266c4cd050a36546d78a369bef0bbc36744cd81e206542664cdd803213b402846cb9b6227545408649203513366d784cd0d9634ca451ccdd14f2077c451895a9beb34c454c87b9153a0a145e7843b003e37a26f8c0f107d2007c1118fbb04411b2e6988a990f722a741428bcf0876007c3658de984ca374621d801f18d21d4c13446cb9a622a643dc8a9d19ba29e41428bcf003210cc36582ef1ba20eb434382351cce377603d82be9ba334c41428bcf0d96215417782cd1fb11b2e6988a990f722a7466e8a79050a2f3c07888a312b6077c6dd86cb10aa36244d083af01b615840d446cb85ca1b2a6ddc019086601ec03e86871ccd228e075876a8aeb2f3c20485750ed7006402845758812256c2168ba305de0a3c86f81c91ed513366998daf0ed61da49ab87691416133439e80f11b622a1400e871114ba15d44ad88a31ab602cc2de8efc8aeb0fa41f284ef22ae29242f78a8c899b282c0788db1150a1c244df82051f7e13346988439086613b453c84db0aea160c7e08f4b03a2159a266c3e712b6228c2668711095e29ac05580d72441228e4ad801d14ba356c4514db187d236c23b4c0f107d21da456fc70f0b951da60fe801f150a444c50582250e122b7c53c84df14ba13b44ad831910da2314269876914d52b7e69883e907ca1f4c3df8a93153a1cf48ab82ef0dba1c445468d2b13e636ec2778ade9b772974505801d12b6033405982cd1dbd1dae00f876b1862444c113476b81e20fa49ab876b1b631c3c2e9476b9b5e2a144ec876b141536be07887809adb032c2414d339a6635b26cac0f1032936260dd80751c9534ce142896d1a6200642198d891b2a25fc3e887b90f9e25d44c1897d205e424404089671a66257a6cac28512da36240788d311b2a25d43df892113053656142896d1b12007429b84ed019625c449e8483197225a26c4cd31087210b42a289810a8e1f1426f897e9adb03c43c08195130135ae5488a970f5a2a4a6afc7b71521352e21c87110b5134d6698801d0192033c0f184e717e134ce03a8e7c9753007c38a8ba89a4f007c90849d1887610cc1cf8d6c82b7190c4e8415982b2056c1ea935b073a0c4a692c42d00d5348e1cf82649a3f275c3e089d48d971a1c3654d19885a09dc0364d1381aa1bc2686d1ff04d534262b091069a0f10ec00f82689a072efc09cc14b0b3a04e25dfc01d0192138406742858876007c1428bbf1a030bc41758264977b0fa41f28bbc977f03c436782859a6203c467d828501e20f94307828504fa2efa67fce051d2a021c8274caf8e2a2e525dfc28508760fa400f83e5242209942f082e7177e2a22142c0f1195e0f5c67f80190f3a0a145db911a863b0c747024cff81e243943c0819515252efe5df880915021c3c4794cfb8d561adc8274cf9937e29243048a84984b2a043248a92972b30745ca440187d20f9419a836b0bca30920a5c14b080133de0ee805099eb33d467b8a7b0f5a29e267bc7b70f862a7267aca9915361ec453b4385803210cc1c24cf381aa1b7a677ca5b14b21ed452f42d385a6271a342c3e907ca1a148454203822e3cba091c1230402080c5014ce7946e34c41f28bcf146644543e38a2f14560fe42698a2899cb43f41344ce199c22a743df8a7899c31f2c3d98a7a99bb1f2c3e88a988dc31b8454c87d114f1336627384e300ad330e4da87d30f7e26ec81789c0997302cc7754cb195361ecc54c4c898e5610ec21683e908661d3c9018ffc986b34c437087c50f66399c54d4c239a6228dc51a87ad0f8628e47338a2a9833278416e89ee976b3f641da8f6a965b26ec1b58a328cdf411c33748ad8f8628aa370c7c50f9629da1fac9590f8a25221c1c74f22410a1600c88ac84772cb41e941b9873a09aa078c38304760a1407881b90cbe19641fa83e9003e0f945458a8313ae17848ab8685137a088c4f8820305863e921fac2850372196432f806704760e0c21d842d07d2007c21983e50dc2181c1fa872d0e92480c8908227176a2ef634185e0976b10b464489d287eb196432f8d3112821ee439c8bb513720fd457c86cc87eb0dac00f83f5044e2e2a5dac3e907ca17945a3c335219d25061f483e5151e455c4e0473987d20f94517915713591b8632c8d3107d20f9453e85e10bca1a0c19a833f150e0f4c3dc8a2c83730a141f283e9070608ec07881b90dc2178434185e5048a34c44a08a9915361ecc39c8a3492830f941f4838304760a1407881b90dc217842f2833f066a1a0c397824500ce34c43088c790e72250427591489283) (ReplayFast.packedGroup 6 0x33c2478a5a8aeb058c09b828501e234c400e88ad131615d41b3874f23024c3c067853914b6123c50445759a620a14456898b02c604dc078801d146a28e43d68a370e9e460498789f9019e15d24c5ce2723f922b61428d3107d20f9c87e898b15be1b8451a88ad146d2b7e0b1813701e210e421687170a821e024c5c163026e228c8ff41af941e04dc21c842d022e029479f88810a8e21140a881af118f13844a448a3887200740998d09025d0d9e65887c50f722a72190c1371a4904ee1428d31060e1c641468a390f6e28ac00e8163026e10e40789181026604e2038c0f12302058c1428d310f020c1c38c828d003a04dc21c813300e228e450787b7145614dc0658a2b026e10b40358f2f1bda045c09d898f03b23daa038c3070e320a3400e8137087204cc21687b91c4e288c29b80cb06ce3cbc101832100e2268a412c163026e0074412886b819e12ac42a48578e5a1d2403391c690ab058c09b801d019e1c5c14280f11a621dec5df87491c4e2e1c5154825850a03c429c89f90aeb1e0429dcd3101e20a140b187690aea28e43db8a2b0a6e14ea3b4c0671a7a28cc384c6b3061515d63a4872d238e1c5c29dc48f144d14e669883e907ce1f443dc87cf0a721c5c25785371c4e29d4396874900ce3cb229cc5391b5d0b4609b842d05a114e60b18137087210b42a08eeb026e10e400e84cd212204bc8ff8539040627dc05a8a128a73262c05a8992899b297c05a8a0c891f02d477544099a62058c1428a35049614dc52d80f123021024247895901623baa247c7192539102609b801d01960d9c38c824b026e10e4216801d0266287c1908f2f022e267c038c1d9176a3dac038813b1bd90b46035814a849704dc21c842d003a389c53b872d0e9239d403391c70e2e1c642a080cf14b6282428f80b51df5058e20482d102c607f4247828501e234c421d83e9099a172c36e8715179e14e45048a9919620d3c40c8bbd18d221ac5ff885510ae092c5a68c00849708c4164824a8a7303c469882d1050a13341f485cb0e2a2f3c24781630f8a1ee46fa8a9d04362ef460085fb17fd133620482d102c6123c2668d33050a03c4698801f044a089c2ba85390fa20fa41f291570a7638bc67d45758812058c00f8227044a0b4424784cd1a6634c421d842d0aea14ec29e8e2714ee1d2473a8c6905de2ed44128d0c8aeb058c204801f044a0b44113828501e234c429ccdf7179d1026168848f099a34cc14280f11a6210245e78539180215d43e28cb1177a2ffc2db85f1150516de1f48fba8aeb34c416880f11a66133424784090a72058c6f888a304f62ed229cc0f11a620b4469984cd091e102480d8163043a08646fa87c5150619244eb42d182c603c400f82d11eca12861f48ade877b38443e987bd14f50b462478d3108760fa400f83e7048a14e44638bd505a20ef43898ce485a334c429c848f048a231c823816303fa133428c8d3305a21da43e487cb094114e60b1848f099a34c421c842d249e444c39e82d10e220bbc29f859d176912865038a7515021c2440c853909a621b452c8a67118a123425042d1803e309c113416382c64d5c0b1848f099a34cc14280f11a6210ec00f82d10f8a1ee42048bcf0aea37a454e4409881234c2168c163091e133469980f11a620b44204c53b0e3244a471342d19a6203c4142848f02c6133469984090ed62f3c80d8a99267636c40b08649176a0bbc4eb4163891e1334699828501e234c41f483e705a216cc2db8e3d179e1b8480d85390e42058c54c8a091962192487e89d71b763ebc1028c010876007c74241638b6e0b4471e8d33099a34c42478285179e03c43e2816314153a161778cb904d5058e7d78205040e26fc0b189d89c7b16dc24784cd1a6634c429d8e3d178339d45e08a749ceb1f4c3e88a909c7b34c424785b71a66133429d82d101e238f43e88a091f5e081410388c113ae058e177828f02c62ed271eca771c7a181c4da4e6d875209aa71ec3e907ca455c717c5ed14e1389e7138a7b0f7229da713c7d10f7e2a6a460c9b50fa226f22dbc48f099a34cc0788d310b6e14ec38688c112421cf4711c9b50f7e2702463cd33099a14ec2478d312282231a708ca970f7e29d2463c9bb0fa626d2460c5b71a66133429d82d1091e03c469889211c222f722dbc2d10b6616dc4608cf91c461332460c4cd087210b427184e90a7d16de168848f1a621f2c2db88c11c222802460c24519b920461228b268b6f0b44380848f1a621f2c26685191a6603c480d875b1c4626a44da83030a72134c4d889b30e52123425088c1118e204c40885b71031388e21c842d0e7a1c4429f8e1989d238162768bb885a3123c2668d3301e234c430982d09b630f6c54287c51505184e1f4853b0ebe184c67dca6f0fa22a0a3afcdb114de1efc4908a8685a3123c2668d331a621d7c5428a030f8a1f2c3828a8314de14e426984ed05a11d7e07883da891f03c424783db050a0fa41f28a2d19f61d7c51b8e05135a455c9278e17996e28ba702c285145a123c142875f146e34cc266853b145638144fc8e11840a3eba702c28501e234c438c93570efa28d43a48b878f6e28e23afc0f119f6406c1428d310c92271c3af8a350f5a1f0c51c8a2b170e34ea65cc3ad0d0e367a5c3c2ef091e133469980f11fb20a3c6dd81631cfa02247b5475f850a)) (q (ReplayFast.packedGroup 6 0x3c466e80c0836f030469887c907d20f9c5ea89ef133a137c269838b14b2299c39482851502411c38789bb09da43f41ab822d0592255c50e81b7060a11a487f42859a621f2403883eb02fb13a4522408181e20304038801f00320074274808112ca25bc1258ac107d6137c4b8408181e20304274817d0101092e32e84a0810300640d18055003210cc0408071208e137c0d48d8913d60fac4f241a9932e0fac4c941a3803210cc04089e31b1226420bec0f1018213a400c81df00a505361f483e51486455c4d740c19a621f141d88019086625fc5e786e106ce05344cf838d0182287c3a99107075231a42a5855f0f4631ac0408a690ce21a0c06c8bff046247cc08a8d89035a05f442582cd053503060a68d3107621f1421d801f06f21d140d183f503520d5c1a78c01141203045d18268835334c414286e1060a0ec41b381a9133e0e345e780190866092c1d693710abe29a406c82d113ae0b941be887f10e608ac6ee42d19a620d9c1d88bcf04da3742125c6e103be267c1d880190866092a142c6e103be267c1b383b1179e00642198687049731ac0408d8883471d1418283b11a621f143708367035205344cf838d179e0d640db80d5034621cc0e1c1810d061a1c5ff823118d506061158d31179e0fa41f285e917fe08c41178c6b18020eb49b882e90a960afc0398181109a0df20d4cd31179e0fa41f287270e522ffc53486830bd2157c19f87a6834734c43e2814d133e0e3443f90f6829b34c41b386e107622f3c3e283e5075e075461a8d090ac2158c7ee8687143e29a45ff8c0318d62e641828231029a25641ac80d710e621fc9b981151b76068a0a6cd3107622f3c37083670ac20ebc06d8dbb035103c60788137003a05340e19113270d070e0a680ab1a621f141d883e907ce2f3c3708367177a2ffc39384ad09c2132487e895914d2287c1ac81c301ae0c141c480ef106221ec4388aed0462267c63586871869058e1d793a2829b04dc69887c5076210e4216801d0a8e033c0659113179e1b841b38a5b11462ef42928bff026e10b41f284eb09aa04145fa8a6907f201ac1f940f1829a03c412581371a621b841b388a30f8a0ec403883e5050a058c2ce84e109ba3afc4ac8bf5038610447654285834e132450484e114d225640e180d70dbd092e09b8d310f8a10e4216854714b61494777414f95020fac52c40f1829a120c09b80f100e20f940a784e90496104c20b8f00829f04dc0a780f116863bba125cd310f9628fc4fd8a3b09da0d3c9c184d3129621b451e81c3101e0dd20a6c14d090604dc69887c5076201c43708367114604fc0b181a714b602c41fa929d0e3a2a0c1f584eb17e9069e1f3871f095d058e09b8d310dc20ec421c842d07ca151c2ce84e109ba25645fa81c300d644ea0a6c1371a621f2c0a680f1029613b450080b514a505363e283b10dc2282405780b507ea138452d414b96c227f4057894c8277296405a8a0681e3137c6a540719a6203c41428163026e01c40a5813b034e092c0a784092036053454e87611df6137c266414d81e201c4698824b091e12840b18137034e053c09d8439003a1ecc1c78a0b150a0d3c29c895b038602bc763939310da219c422888905a20edc08a812f030a329c0a6453980e234c40a5824b050a13b4204448f82c604dc038824b034e053c09d828501e234c451b89f920361d8477d80af016a25242738a268813338451c8a370f6228aa190c3bd14721eec519424b80e21c340d38163026e03c421c842d003a1df43a7813300d606be775813f1bd9069e09d807102c604dc00e9387019d052e0a5807102c604dc0788d31087210b43868749051a1dec183833b00ce34f443781a70b1e0c2c65185410d66139c0d7414b80e2058c09b80f1087210b40a584e70a8e06540b1813702760074038814b09ce033c21684390a8e282c52e80b51df6147c53c88a305a1052e0a58163026e01c40a78d94835f281c0578956829f10e4216854509be151a0a5c163026e04ec00e80c912b6282c0578eea8277444c038413982722a4c3e98a7882731f243e58a7480e3058c09b828501e234c421c801d0aea04cc09d814b00e2287c1828389035e2f3c3708a9920362ef4190876117fe1c9c09c80ab1b7607140a78117133e0ebc7338561261206ac34383f501a631ac1ac8231059a17520d7c14b02c601c46988409049501c60a5813b035e01c429c830704071c6414641af829634c43e2813b003a058c09b84390aea04cc14280f1179e1b845de832117fe17b454285b71a05052e09d801d02c604dc21c857502660a140788d3107d228d40a58bcf146e406c5de875b0ec21f0c5ff8a2b035e263c1d785610f4a1b742e58cb682970a1451a813b01e234c43b4828d0e322092038c163026e0074038886a827700740b18137087215d409982851a62080c51a8a390f5a28dc190813b091e21540a5448f850a080c09d89f9146a34c451c87ad146e262c0b18137003a14dc067853a827734c41428203064228d451c87ad146e01c409d43218642058a101cd31050a262c5e8801d02c604dc21c8575026603c400c8367091e1ee45118a97115a080c4d1858f0b3a1b3c3639215034522b645688550a7122b600e8163026e10e42ba8133064201c40a5448f9a620d9c142898b0813058c09b80f1003a1e0420485371412) (q (ReplayFast.packedGroup 6 0x28d46988a090e0a04a4142897f1a4a0d744bf8a0901822a6c0408a35035a34c45f88d3503b6078c451899f12b247fc2848353015e287c28c811715610d76504801f05e20bcc4eb89bd0442018c1008dca850b0b040f081dd17e2256417882eb05e6275c4f889bd045a0d72094cd31010228d40608a9b14120ea45f880190252241c02841398e3619b2094c081146a030454d83a323ad03060408d310f0e030467a81391ad604a43d68a35050a28241b383a9835a076c0f181e1133e2564679897e86cf0f5c164c43b003e3402142c0c1010234c409487ad146a1e1c09c8d6b19ea10ec00f8363050a117458d826a850b0d8c69887ad087610e400f801d035a076c0f181e1133e04bc4ac897f01aa0a1450f839d1a020f4a142c741014a045c58788810aaa211453481510a4a132452d41299a6203043c38cf5010210e4216801d146e0a1416484eb0252076c0f0806b025e151c4c080cb0a1104a669880c10f0e04e46b58cf5010228dc094843b003e0d9c8369167073a0bc413443679a6203043c38081146e04a41b18cf505920a1421c842d0866151c2d184d126b615ba195c2f322910b261428a5d010228dc09483631a6203043c381391ad6019c67a807118f20fac542871d045e41b416481e307a90b2600c801d01964d7c02b42858f0e34c406081b719e908be21d843906860e742894129818234c43c38cf5025229740dbc4dd029f006427080528253053c5058081146e34c40608787027235ac67a822f025206da117c14f151a030454c85fb137d06de0408a371a6203043c381391ad633d41b582f304b607f41eb81ad03b6078c4d08d1312b504a621d843302520bcc11a86950d9904a619f8335003e006412182eb025201420a7c0c1153234c43c38cf507d200641f29157137e18446388a4882731ed43d78a9881831e1c6988139018206dc26f82c9050a053c505807107ca134c27484ed14d629244ad83eb06a62a1488a822f15190a1626f83070509053e69887af018206dc26f82c900e20f9450384d309d213b45338a4512ae053c1a99115045e2a22164ca5d0f5e29620dbc1b70f5e1ec453a41b795261eec53c40c18f0e34c421c842d086600740db80c109de13a4271895b09ae29e48898a5d0a7e29ac2b28a0b019a153c06b80b306a6243c78488d10b063fea060c24b036e030452441b78496019c09c87871a621ec40db8a6f09be0a14276824b140613a426f8a5512a60d4c52084d314c60b2428a822f87f211c20dbc7411a621ec439280710e0208bc27784e909c6254426b911314a629840db8a00845f34c43d88139003208bc7028a5309ce1c44168c52300ad0b2600c9184845f1d0469887b10e4a01c41f5822f147d0a16395843b087200742768713238e1d5c1ce906d1ad908be03883eb0e0213b488984d3129627ec51e81b7891a0c0c2e185b525ca0c6209cc787010201c46988a3708121ebc26f8a33144e03c612584e9145a0fac512408180e234c41d880810f0e1ecc204836717aa13a426f824b149229741f58a8481030ec40788081027206dc59341cd979e08bc1168bff0d0a31aa0dbca991a622fd41f483e522ae05f62fc8bfe827302040788a9906b61c8c69886e107622f3c54e8bbd09d6134426e8bff12b629ac52e80d7091a0724079883121ea12e4487854b0bbe441c5108305071221c2078c08107ca03c48239115049626fc54685f7152503c604080711a622a14078817d027103c60408a8500e203c453c817d89d229241f584df14b903c60408a9d177a2a34393911314160c0c1a780c11492138c52e80f10e7a135c27786dd14d6256c69580d7039a27cc195838b04624272078ca850be226fa060ca8500e2103c1f58a5d0e221cf467c40819a621f2c07880c1010205f4670813918d21b7439e828482fb020407880c100e2137c0db817d09d21a1414d84d3075a1a1c6348e670f4e1b7439f87530a9613b439e82c903520e341d489b114ae253452882d114250ea61f589b714fa254c5318a1905a30d5c11780d707f20c145b542c9935e28ec520894b147a28445218357045e1c0c06b8729091a0c141c485a482fb06dc69887c900e2053c0be41b79a621f241f483e707ca411c387911509da092c5ea8a591376255c54484d321fa1c0c1ab8727045e299c50e80d7060a0e24438886522b6444c503408181e203046988071010206dc26f82c905a22f54274824b05350b4669887c900e210ec21983e51cce13a4168911504961a3a168c2d1148a26bc52086830be2290a168c14f0d060b441f589b70bfa29f2168cc0b14ad0b26038904709d20a6c0b186dd0e790a6e5278a8707d6297a0dbcd310f9601c41f483e519c227a42b1838b14c21ca40db904722261cf48ab8a6f14021c445388303069e294c11883eb147e13bc4a880d7214d06de6988139050a3382040c0f1018234c43e5808119c204e44f48995036e0a161428a6f0497092c3374285936a2ef42f88a70836f0e2c69887cb00e20fa41f2904722261cf48ab8a6f14021c445388303069e294c393823107d628fc277829b12a1020607880c100e20fa41f281b709d20204136866f02ca137c142911322ae13b41648649104e278c4c88a4313f6252c3938231069e081c06a8ad0859329544f5899714fa280c4a9838b0e4e08c4181834f053740c406a909e850b) (ReplayFast.packedGroup 6 0x25240a581cb02a105f60948081029627e4590808101e2134c51484df144e01c41f58a2d208e339c4d684ed06a211c44a440f189be289c07880708253020451a8d31014a030451c814b13f21c145e783550f8628ac0be818102522fd20c0c4d10b4628a428c84eb09ba252451380b322b62aac462886c82fb02046988a350f8628ac0a589f906aa1c1418180c11472152c2af85611452263c06c8181141e1d140be894903862fd4115890f039908ae0408a3506aa232c433915b039b137451341c3810228d418183550302283c06c87231a62070c468932b039a17e439c41c381b201c420984ba830303640408a350e4634c45e780c114720fa41f3875321fa4abc634868318d62ffc1cb8231065e233c2f6890f145a1c6c513417d8102030451c8d31146a1f0c515855f145215844c780d90a96052c4fc83550e462f3c18184e1144e243c46588d107564cac5de85db17fd052e88980811a622f3c0608a3902961c745de8cb717fd052e3968307238e2f3c51a8bbd17fe32dc66a821d0bf63002094cbbd02f902960529113010202940948d31029628ac3e38a3302c606b40a84163849628b403884e7144e0fac2778a2482a327e469887c71466092c51680711292054451383eb144a135c51485c310b105461258a2d0e22138c39e8a250c1226b20a5c081025202942698a290296137c51381df12921c0c0d6911313f20d4c47e8374829704a404080a509be289c38184d3145206b44b6852509da25b4513848d129202c42d384a2825302940608439085a04a426f81e10a8e078400e81e3019610b4035843903b604bc39580190a12260c1d1917509a60b04074830b24b504a6060843907ce10cc1f2812906820e8c1d08a7b134615ac2638ce914d904a609480a506de0f4a094c1291a6203041648117078602941b78019003a052c57987a702a22bac8344151887210cc0c69398829710ec69382e319a204a669880c10592045c21c801f003200748ff9107255e0624908812f05da33da08bca970f8e29ea052cd310876007c094814b014a045c0a88d0117e1054669887c10876007c0f18d0112ad045e698814b014a0b0418581290f8205440c081c3022e058c06a899c8387007400c80eb07860f2411582c91ad61cb41a580e909a21d720c0c2c917e1045e09483610296029469887c10e4605440b18bf11ad626740f088a323fe2f9c50e8117060a1d141c993da82c7052c16480a482a303ac00c81db17e203ce1798050814b052c69881290f86030404083e9179e28e451580a51846058c34186c10dba2ffc2e58cb2814b02040948d310f8628ac052894902a2283c3a2830506c2030451c814b05821c8c0d6898f01aa0e4c0e181810726035418283610e460cbc40780f283872f3c33886870d0631ac5ff8075260d05460608081038628e2052cd3102521f0c0408a2b018228e40d681d903be228c8ff80a4829734c409487c3018202040a58a39145605440e1c597220d054669881290f8602040a58a2b018228e45e78723035a0f94507830502a2308c2b181d90d0e1a0c514894918d62ffc06b8361072208c48cb832e82a302040a58a0f1a6204a43e18a2b035a263c05281df02a22522079c36101e5054606a83610e8a1c8c0a8883101e5054606a8393060a03040408a391a622f3c43881810d0e1a0c6358b5d17fd029600e8439026a02044c78a0f0e8a34c43e18a2b12da029408b887f110221140a88525144e231c1c983050182020451c8d31179e03540e192d6829734c409487c3003210cc0a5822d050a33d45f889750746074c03d8cd30d0e2d1c15f42858e46030469881db03c2078c4af898317ce25ac49e83930d9a0cac182836101aa19c4341896712f201d4118829d058e0b2c2f6896512c225dc32e821b07b508b60608439003a0d9c11681db03c204bc8ff8982845b1c8c6988cf517e228044ba8753255e0c0c1aa81dd03a631a43418951132a311c4f48a7101aa26d403a839704620b2c6b4414b9a6204a43e180c1026e052c1ce8367050a1c8c0ed81e3045a09740f183670e46076c1168d310f8206b41bd835d13450dee0f18137003a0d9c0648385085a01ac698832b1a3e281c4ab8063015e205a1aec95d06c203541ae4367873a44d21aec95d0d3e2832116c137003a10e4097843b003e09941ce913507a60dec8ff834d138228344d1895d13ea08b4165830301aa01d41cb8d68829734c409487c30f8203040a58a17143a288c0ed81e3074626344a383610656277c3668683143644d44fb8303015e2d744328b6886570e8c1c281e300321a1c15f823500a1052e00e8137087204cc69881290f8610ec00f826b073e44d40a5828599ea280414291e6829704dc69881290f8206b406083e7003a076c0f180c906560d9c08b8aed06ba21fc4408957128a21a44228c6906aa4e0c0a886dd02961464257436783b62674343859719b50d763a283e7022e2bb406a8881161e21142a5815119b6101428c85250d0e1b742578a58865728344d1895d015e0e4c5bd428586aa06b41f281d70ac625445ad8a60825303040408a3515360e8c094836307a6020451a812906c60c1c0608a9b07461cb4698828503c207741958bf0850b020451a80c1153634c44bf8d2505922fc40ed83851146267c8ff8a1f022e39046d180751692307c44f41298102)))) (q (q (ReplayFast.packedGroup 6 0x2a0412a835085c30f941f480a522ae10ec21680710f5609541708a9315120cbc54885f90bda29145408351809e0f6c4ab866b06c20bb41a88a32865f0f941f480a522ae0b845448a9304aa01c43d582c1003a0c8454085ef0e02291402784e312ae296419782ed1ab628cc1b481c906b2281c1b3c0b309490cbe21d842d0cca1b2c54942e18012029412a83e507d2455c122843b085a0cac17e804f065e17cc2f583670642138c33282e100da056c67f42e194aa254c21d8433003a0b846ad868f13d60da433a8a0301663bfa1b3c3e507d2455c21d842d08662a0c1ed866b05c21a3c621432f814a0f941f4915704aa091419582fd009e01c43d5843b085a2a344aa832f057a2a2c1aec3db06c219ac1768a2f06a307240a3432f814a0f941f4915704aa091419582fd151a10ec21683210cca1454321904f09d21224538432b8bea182c3008a8b0642145217eca430be617ac523832114810bc633585ca84870bb420d415b848627640ad89d4848730943238645150908fe00c8c5100a9088e00c84bd0ed5036e06d8742819b190c83940a5819a004421c842d0032088c11f86c50012015402884eb09ca3ae44da89b10a3a0d44864806d014a3eca11fc223003226ec02a805109d6059c4da40a587ca0fa406680110d86178400c801f05ca090c178806703fa0f6c1f3805500a21394084811309de13ac3ff872d014a1e6437a831f0e4103e607c8048844710ec216801f047e0bf41958223044219ac2db432b847e0024144842d219200641f2887706550bf6216823f2192033400883e50d8a0bf42db925f161a21dc197435186a2380482580871d210d4600c80552236082c2079062865f00641f2832ba036209c8318be32236370a17ec127047f033400883e900320f94187823f0d861b142f083db14fa17ec2fe8a8318a2290211fc0cd00220c3c21d842d047e0bf41ed8321175a19aa17eca810bee29f211fc0cd002210ec1f4843307ca17942f0823f0d220bf417c87df172a09fc1ed430f88760fa421983e50c0e17c43048603061e307454485e50bc208fc34887df05f90c3e1f4801907ca1b0c2f08a4318a22a2a066c3e907ca26fc1878a850be2180c5468a930bc21b0c066430f861e2a6421d842d07d21c3c1958a4d0b964904618432b861e2a64190c70f07d21742187c9bf061e0cac19083e50d864cfc197432b81822a744df832b177a0cbe2fd8a8c865726fc190c60d15250c3e4df860715090b9e40a8b82845f0e8c11742e38ae20c82168c7e11b750b1e3d88474853b1a4c1854041856201020ccc7bd03310a16013866880971ec4025422d8fe2359a115c70d0ad108a61d1907080231d64008420785d232e20e6c4470c9d070e22592b483331a5c61741818e5e316208cc6a3023105f620b819882cb09ec833415188de140a0a5c4511e5504a620b8d0e81e70f7c45440cd802200640408a3701822a74160830b019a10ec216843301e619ac171868f22362ec2079c019242a00440408a3701822a7403882c1061603341d1872d054a0be4079827d0252386c752808320c63e4c207875c825300440408a3701822a74160830b019a2a4c3558d3081e7004415289f3003248540798081146e030454e807105820c2c0668a93074634c4358848720c604a469281e1108104a66c18be300ea370c0ed89a081e70a940088081146e030454e82c106160334698801114f22f7c21d84330d1e048c0798a9282470fa41f2915681e700441f29115150a180c4df40cd87461cb400f801905d60bcc3418243014b00645a74011825234c400880cd19ea02945538129014a34c400880cd17e2052c67a40cd819a13ac0918129014a0f5c00c80f28297006446e8050824734c40608011024604a405283a307aa052c69880110f821004094414b829610ec2168beb085a4664066840f00e200640a8843300fa418c0088d31113e2a440608123025210ec1f483e50d561a846c18e2d00ea1a3c4cf85e50ac20d146974151802234c4060812302520fa41f286891516052c1738808819b004409480a5018234c400c80cd02460e8c0a883d906d60db402b4151802203340a88a91148e04a40388d31087610b41f28811137a0bb468f866b0c8e209a0a8c0cd0252029469880c10022048c1d180810f8229141ea86111659052e09480a507ad048e54d87c1152d03360088129014a030469883e907ca2c9c46e9157153631e42fc8a8e8023004427480cc822f048c4db89a9040e2692066ce05002304a41b780a51a6203040088151022d004609480a5018234c421c842d086600740a58165061e05f453d801109de138c4ae84d70a7e297c06680b30aca1474766857d1e1105f600c88dd00aa00646284165829604a41b780a508ba092c0608071085a007c00c8433030205f48b682f102ca088c036807d2226418c5d08a0282fb03040be418191ba05f68898a0c829704a40528019081e052c0be88dd00a905f612580670e5604a405280c100e210ec21c829b141a1c4458d85128297103c094836f014a092c0608071029612540be414b881e04a41b780a504960304038814b09ce05f614d815187460f520a5c129014a03040a5830f081e092c1b78071003e0f94388829b22da237417882251362048c114414b881e04a400c82d0825302040948d3102fa28ac3e38a3302c6) (ReplayFast.packedGroup 6 0x12c03e807b11b208d45ed84f5040e069c545805912a9069e052836b00221fd43fc804f003210cc02588d900ce01f403d8bdb09ea081c09c87ab063e2564534854f01ae069c49790f506322e920d3c1cb1062238c0bd80ed0b120d4c0558519034e282218fc0a506d600443fa87f9009e0064219804b11b2019c03e807b17b62e2c27a8207027208d43d58059129e153c18f8913008e17b44a2821d12a50c7e3a080110f5624bc87a8791174a0cb418cc5dd0975016600887f900ce10e40e5836100b22474407817b01da034c055834b0db6342c2d4420780221eac53b895114c21be41b08735123a203c31881ad07a1012e1f2804f00221fe43fa836b02721d043d583e922ae019c052804b14e229dc4a886f906c21cd4489892f04c627a411a839f057e19c435f9033073617b44ca8a6f17b6438c27a404b87ca013c00887f502721d043d583e922ae0f9c0258a8b12aa072c1b0805912262474497880f02f618c4069832d14ca2e4c3c8404b809e00443fa836b02721d043d58067014a081c18c804b04c6267c4f8832b17b619c41a68a688633013c00887f512b2072c1b581390e821e1c0528935106a03b40558319063e1bdc382832514110c6649a883501da02ac052843b085a07f418c8a0926be0864541806d13ae19b43248e78863324d441a893310ce0c641a98a5b0c62132c534431f87ca013c00887f512b224d441a80ed015624cc45f836b0f560fa48ab843b08662e2c34a86c90c721d9428e831f14b6282426583530c6229a2103c36b06ce072c103436780221eac1f48367126a245c02385ed128a254c10e871d0ba10d9e3a080110f56012c49f826312860cac5ed8671129e0d362a7878c84c719e48af42078e8200443d583e707ca0d8402c8913123a24bc407817b0c62034c19687912066152c3388679098e279c11a901e827300443d5824507ce0f9409c87f50ff21f8c54d8a7b1282081c131804f12ba0d8402c891d101e23940bd863101a629b426584c714be152c28e858884c717e45274207848a25040e5820712b904e600883e907ca455c122813904c61f743f08385009e0d3439c8a350bf228921a6c1cf14e229dc2fc8a3e84c7091451c8941039e072453d895d0fe62a6c103c5f9009e293a09cc13900220fa41f29157014a081c51c834d04c60d76052802284c70f940338245128228e416a89db04c6392c04680851efa3e1c6de85dd1f2a1afc7c985bb05020f6c5434263887610e41f483e70b421ffc12e872b0e6e098a1a6c245128210ec00c843313ea1a54166834d149e014c21b841706b90d364fa80110f56013c4ae835906ce10d454d888b09ae20d43188a6c840f00443d587dd0fc2081c1a6804f06d228d44a48a2b0df20d8439a891d101e18c43a68a2905c2263a1b4c0110f560d9c53b89f112b20b341c58359077e222c41a86310e9a29a4170899e86cf00443d5835b0df21cd448f911d086a051c4a1434d840e00443f087dd07d20f948ab80a50032014c00887ab069a0d9c5458a2f13da29c41ad8435226201621b3c3670bf228d21b3c5f914ee27c424282cd06bb043c7af434d80221eac51289e3148e0b341c5835b0df20efc9c5888a8273004403380a5003210cc03e807b06ba04e41a683670e5a206c02943678866006403d807d048a0f944a08a4f258e014c12b881b17b629b469683f919890d36122834d1472250452781cf14f61fcc2fc8a9a869b10cc00c807b00fa019c39687e110360e1209cc0a506ba10cc00c807d046a01ec008804f06ce1f743f0868705c213d43648639027243ec12d834d06d20e141bd8a2914d2223c50a4385870a07240e58a2a870b25240e7895086f718c44a48947111e25621b4c0110f5620c441c887b123e4e2451a832f143d04e621d842d07d20f9c87e825d02710d9e02780110f5628e44ae81c906b20d9c3f984d1153629b41a8c6f906a10d9e51c8433003201f4027895d06b2072412289410e4e08d446c801100ce10e421683e907ce0f943ff8a7b0e560dcc271873709ae33341a5853f14be1bd453680d30e061474246873f02f6332c7c488310bb2204a1aec433003201f403d80110f56019c122836b0fea1fe43f18bdb14f6250454d8a6d0df217e4527804f12ba0d840e5835181ae40b2197c74507120df2195c23518750c8673784111ce50b8604083e707ca039c263859527b9029617080a505fb0bbc21d801f257502060408011146d0bb600880c115390b860528245087610b41f483e522ae0c84170825506560bf402782ed151a0af454589550f820d72176c2c1087610b41f485f30bd62a644ac8a8300220f6c2e887ab0cd61bdc38d871d05da296c504832f14690b860528255087610b405282f10cca0c84170801f06ce106c05282f105c20c8421d842d0cca0d9c03683e507d2455c122832b05fa13bc27182c10012418c5d08a8526ae0d421b3c3e507d2455c122832b05fa13bc27182c105da00746ad836906ce0d4454243678bd616ec2e1895514ae28140598eda86a300443d5895314aa28b45018703065f07241ac836686430b841f283e9014a455c21d842d08662a241978a9105e2199454085ef0b76170c12a80091f8e418c2ee8dd71fae2e5c03642f1887610b41f483210e1e086c178432f952600443d583e507d202948ab8a89087610b42fc85ed148a)) (q (ReplayFast.packedGroup 6 0x1d041b58263126624dc4338861063e2a443688a06863f0b3c84441d986d616841e8405980b2007c21d8e6c80b300fc21d83e908660f940ec805882ff05fc53a8485148905fe2438489147d016602c923919a5031604480851b790166103803f00b2004406287e50fbe1e5c0bf831993de27c42f989ec8463378c0418f5e82ff081c01f836b0866006403e80a5046e2a2454882e1063205fc046835c82ff00fc052836b15120c641188433003201f41f2817f0bba39c20bfc54b0866006403e809501260a547258cd323e606244ce8e4b0872007408a812f22ca05fc0ee8c3310924b5c4ab43198866006403e83e50632177474d43198876007c03a899d04d647cc0c483d085c310b417090051d4e022404280751f2a387463a899c85c33a24216808d011601d40438f67133a31d46f542378866006403e80a5085a0b3c10c8a710cea401473d8087011601d46f58f6718ea265210cc2cf087210b424490051ce619d403a89991a1615144bc85212001081e1f483e5046d031601f80590022031421d83e9003e10cc1f2826b247207668ab868e818b00fc060803f0e5a0c2c1f483e70f2e1bd42ca92fc8183306416682cf146501664f9803f15260b3c1ae403f807e016418c803f03b229ac060820715320fa41f29157151a035c1b082e1010228dc3d581c9018a27cc343831f0a96086218fc0d7018a27cc1d6843b07d2007c3d492390dba09a498185ed150903160e483610e4e08c416684351852222c36a891701890b8648380c0840f1f7410340c1807e0764535805900ce0fa41f38a9d01821eac1708a37071e0c7c54c872b09d2138c277873714f229744ad86f50a9e035c39f890f0a4e1e4218fca37153a03043d5873306b61ffc26e84eb14ba256c9c780d7039244b2170c03f153a03040ec8a6b00b21fe43fa8a7915320b8418cc04f12b50b862a780c10f56072c1b082198c62035c418883921ea247c25b86d30189076602c803f014a136426b84d10996256c54c8a7914ba072c1b081d914160d9410c8cf51a624e3c3ff891d101e1d3407689a10162342c4c04219807e016426c895b09ae2a641b084cb14ba134453c82070f561f8c9c782e1123a4da44d04207920e02020ecca9906c229e405980ed1072247c988937719ea241c51b4059807e29241f483e522ae2a3403380a503b229e4242820707f229ac3988058840f0f946a3820683b300fc52483e907ca455c546801900a613b42fc8a98834f28ac4f48d89132905361aa8ae7008d039e1f383e501ce131a0a3c3e90dee1be438085cb150504e654d854f14ed03161b0873480971c1437c8a08807f00441f483e522ae019c052843b08720f9c21981390f0e012c062804f029a00fc0d685a10ffe07b40f7837309c61cdc26b86f50aca1d5c1d38125034e034c1a2825b03fa00443d58147129e28a45288359071e1bc44ff8c2d04320efc16a89cc828f07640a3846d126a20d4466890f129a0d6431841a7803210cc83481ab046a01f20a3c0110f5628ac513851d058e238c2c4403f87ca0314027804b027200441f49157014a069c3f984d109ba166c0a3803f063228a201fc0110f560e3c0e481c50376256449f893d06b61be439a891310f624bc81986710d92424c197803f128d0c6600887ab048a1ce451a8949144e1be45ba80ab016627e49af8cb6828f00443d58147063228d44a48b91144d0c661c7831f063234744ac431f80221eac52d894d06b60d4218cc48d071e00443d5835901ae18c44188839125e43d448f903309724e3c2ee8a8a828f00443d5894f14d228a41ac8146834f05341f280c5009e012c09c878700220fa48ab8067014a10ec21c842d07ce10cc3ff838506e6138c39b84d70a7e1bd42b28757034e07645328a61145229442bb851d059a2ce47bf8f8f1f12279c04b80930bba2e2c35f90d71b8907661c2874100221eac2a78a2b14e225441c783590c6220c4407892f111a098c1df89e905aa09744e741a7803210cc7c88af71f023d8c049807d012e370486b8b8a829b012c09c87870022029419c83470e56096c3ff85a1085a4d3c10940c5809604e43c3801107d20f948ab8245014a10e42168019003a053419c83470e56096c3ff8053034e086c036821303b246bc2cf81df160203120a6c06707d20f948ab813900960914052801908660c640a6831f0ce219e436489e3046a2ee440d90ad00f60afc1d290fa863f006402981390096029403383e907ca455c18c8a25071e00443d590331266219c3c3843b085a00642198371063e0c9403e869513c639ec80280750116021c4c88f671bd6074403543259276447400887ab00ce206c4c881bb06510c7e122814d05aa0b344e489e3171607f410d821918f50c6600c8053040e104c20a80591fd6043c5178f7d03760b344cc881b13d9081e00c83e500a610cc1038417021e3fdc7c38089264e3a6a103c3e520923fa404a810f1ef5016600c8053082610542ee8feb20a2043c6a28f7d01123a3a025c04b040e0e7c1b58058840f012c00c80a502721e1c02980110fea0fa41f2915700ce091421d84330d2a1b2410390ad21ae043c10981a7253e1724117420780960dac19f8058834f208428a8a430c0a2a2a062c97f12f217e44b74059814a0064062805280970f9402780110ff21fd41b583e922ae019c05280190866) (q (ReplayFast.packedGroup 6 0x11c489892f26da0e1c1e8422f80220064028805509de139411789b114aa181c52d422f80220064028805509b203fc27784eb03ae02043d5803f045e26cc4da89bd136e0cb4197c7e3009227044d482c71226011a196c0110032014402a84eb09de020401f87ff177a0c9662f89b8845f004400c805101fe0154277808109d600fc11780490ffe2ef4192432b807e004400c805100aa13ac27780810ffe2ef42fd8a708653073c7b043258022006402a805109de0bb43038c5f15150bb654185fb14f908be0eb87030022006402880550226043c27784e5007e019c052872105da0c9411783d0825b004400c805100aa13ac21c843309b2159408784ef09ca020421691b703ae029453b8a690a3a04e40964325946a181c51642ed8022006402a805109de139439084eb03ae02043d5803f00ce02941f483e707620d5c3ff872d177a1bd439f87950d9218e43b3892b122e1cd4170ca8b18be2a0a0ebc0110032014402a84eb00220064028810f14f2075c51b81cf002226fc16c80810032014402a80a5087210b47ad84e5236e042452e8f61093a3b0a0ebc01100320144052836d03ae0f4453c8081007e1f8c54e82e1002226fc0528439003210cc1cf88d9074227cc2b589a1059601d473b41d794f2020401f87e3153a0b84008801900a210e421981d70ad60472040c0110032014401f80a501020bb41b6810f22d9051e4d689bf137a051c1ad85ed0e6a26dc48a83db0b6e219c0fe831513510c7e2a5854f01ce26ca18cc4b310250b862a585530a9e26840738a6a859f025c73d42bd83c642aa12bc0971bbd086e013928e807f00fc00880a507d200641f2835d00b2187c028815b0bca0cfc8de415b901226e4544860d1515048e1f485d121ae172a066c43b003210cc00e83e516b22d5c345405980b226ec16c8a3280b30b6c16e89ac807f08fc008c0a5087610cc01f8059046a033400882570c720b3c15e815b04360b8409187df0d16407c04b828119410bc612e8a1c85c30fa41f2820785c2455c10342e187d20f945488263a2ae08da0adc059057a0e7c16781fd04c6095c31c80cd00221eac11a803f014a10ec1f4843307ca056c17882e10632281c548936110ce172c8718ab3122a1b6c3718a59166e407c9c780dd12ad0c6621d843307ca1abc356869915664012170c15b03fa0fa41f286890c7200443d583e921c60c6432382e113a50c665038a9114b20d549b0912326210af616781fd04c6095c06680110f56016401f83e907ca0af40ad82f10ffa1a2418c86471466281c54893e910310c664e989d505c317cc4eb42bd84c6095c0668059007e029412e82bc859f095c31c803f014a0b3c14783db02b50b3e216806d00b2095c052825d04c6033411a803f15ca0af600887ab0046001435a80951466281c50e834f0712436c1974263807e095c131843b07d2056c10e871d09e1098e1b28059046a029448d4257814a033401f843b085a186c33282f104ae004440290930022008c0028095012616846db425784ae016411a80a515c9095e02c8235007e029421d842d04c6086c036866b04ae0dac1708e7884af10b401f843b04c6086c335806d019a004402c8235014a0c7c73c82570579098e01f80cd00220b3c18f843b085a199402c8235014a0c641928373057a098a192c01107d20f943fe868904310c7e395872d0ff90c66216801f00da089c73c836505790b3e21d803f085a199402c8235014a0dac167901f05c3025c69f82bc859f0dac21d803f085a199402c8235014a10cc96982bd269e39e215ecce3003210cc03d8097212a3fc49a5904e84c70a0473c4219840e086211bc20706522a2210cc32b1511081e19282bc819b00fc54983e507d201640668689151a029410382dd146e45d413140cd80b200fc219843b019a08d41f483e50431081e066803f00b208d421d83e908660f9410382198bca1a2a103c3e507d201643448a8d007e10cc21d80cd25a62a4c1038bb70101081e18583e907ce1e5437a873704c507661f48b30819b01641f483e521162a3401f8a93019a0bc413140cd80b20fa41f2908b151a00fc18c8a9280b300fc21d843300b21a4410381d905e20c7c21d803f085a0764178866506e610cc02c8691040e029406680c104322a5c54789f5068e2a1a10cc03f00b210cc21d8691040e07641b982f1019a03042168665014a086411b8a89150219e47f985bb202108de052803f086610ec02c8691040e0764178842d0cca0dcc06680c1043219dc80886ad200908664f789ed13d619cc1a240cd887610b433282ed08661a4400c807d014a1fdc10c823713de27a44f689eb0ce6122406642378866006403e80a5046e2a2433c82e0843310cc21d8691152e29ec10c89f483b30164176803f086610ec3488207014a10b43fe87fb03b2199418f832d152e2a3c4fa8a87059e0d1e33a8344865b10cc00c807d065a27bc4f689eb0b4219cc3218eb7202202247cf432d865a2a2453e82cf0cee0d163219010865b0c94195ca91065317b454043258bd617cc541431f95262a3418cc5eb1509076601f843308760164348820703b22a4c54682638be62a620ecc059007e1fec3d5843308761a44103801900fa02940ec833b067e0e1c11783a10e3a0c641318a97151e17cc54d4263840e098c5448999059e19dc03a8e7a84c7) (ReplayFast.packedGroup 6 0x230c37a833907a2498444e41598e2e04ec21c8d3107ae05643dd87b706de0b2454841d3814a012c0e98d3107ae1eec3db8a5914b60bcc11f41d38096035405280110876007c3f78a590912075c96482688373035405280110096420c06189fd0372297c0ee87ab0fde1fac52c8a5b0912011c0eb8913125e074a0eec43b003e348c98a41b98fb62a9a06ac0a50022012c0ee81b903ee088c3f580c304562962061c0c301a908ae4d8860d14b5088e0fb8011014a077407c804b0872220c98a839d07460c4c29e8a5f14b212240eb41f7814a06e43b541dd8fde09da07cc42d03ba03e486e876b014a10b403681b98876007c1b58427053206e20baca970fb608ba07cc42d00da0294008804b02ea03e43f787eb14b2296c24481d70742109c30689b083af1e1c2b884390866075a0eec571014a012c0088439086644dc06a89fd02ea1e1c07c87ab0fde1fac52c8a5b0912011c489892f03a6075e4c9856b037a154c7c841d3a592284c985854b0a9e039c52840f9809634c468c80f882eb0294008804b14be1f6c6988d19173a08bc3e6892114b503e63dd8a5881ab1c5c09d40a58022074c0ee81e1035a012c07c80a514ea294c4a8899526aa1c5c29e813b01aa2804055835301de20e448f81d70efe1d240ba8a7a83af1eac3f5804714ed05d60258a531a621ed453b84e303ad029607c81dd002205d40528d310f761edc1158a90814b006400883e907ca1fac1e7805122ae02920bac04b002205d418393550e320a3452f41758022074c0ee81ad009605d43d587db0fd628340fb8acf153505d6008804b02ea27f41118a0c82eb00440258175045f296454b82238e920f8a0bacd3103a607740d68011009612243e68175107207dc3a483e3129a264c06a835302f507de52f89a312ba1c5c09d80d506a6445a0bac1ad00960044474817504562a6a0bac74907462f641f1854b14b6161c38685190efd03e600887ef1a62078402580f90e2e1c543868a5314aa296c3db8a5f120e181c4d840f980221fbc698806703c2012c14680f90276294c52f87b714b6051e927823e82770f9c29e84ae81f300443f7843b003e054c0b081f68097012c12280190276004407c908300a103e6008813b226e125400e80f9019504ee1118495002210b400e823b00d6240c067813b02ea051c0a287ef0876007c4b480b3127a0db422e913304c9051e0ba813b092a007411d80cf085a01ac00887ef028e150a0fbd133154505d602582450c3d04ee24a801d0476033c1118903085a01ac117804b002200644be813b14ea071c28f823d1b2e3c0c0fb8ecd195232ac0438b19079205d471f423b845e012c1228011085a0adc11d87ef0fd608f450380b312ae0db40ee82c700da0a644f782cb0616056a163c0110fde08bc059895703ba1fac025824502de1ddc14e815a84770adc00e823b058e0db40ee888307aa34641ce8b5e858f012c122876a8477012c122801900a20db40ee888307aa0e8c31b823a847b0fa43d587ef0fd6281c548870b029a07f408b8205047a2a0211dc3a3073e0cfc219801900f6088c11783e907ca27bc4ce89d1152e29d40de85e90476355c27942b7803a4782111c04b048a088a08bc245003e08841f481170e2a174c32c8a07040227520f1d1370fe2007483690bb03c6032a11ec7150b99056e1f483e702b62e5439782430e2a4402117c22f00960b6c34b830b048a004411e8caf051908f6117804b0d2e091411e824387d20f9406685e0847b1a5c0ad422f809604b6122823e8097012c09687ab0876007c121822e847719dc33c8a88845f0dac11d41d7803246ba096c04b002204b44e082290446075c4da89bb0f9a08fc4de41d78e921cb41f483e700ce1a0c37a89b90e2a1c344db85ed137904b6008804b025a088c4da4147803210cc03e82eb07ad04b63db822b1379049618f85531309012e0088d310fde1fac3ed83e907ca03342f0804b079e0f14092842704aa086444e8b8c824b0f941f480cd0bc2056a025c0111a621fbc3f587db00960f941f480cd0bc234c4052c21900220fa438a85cb02461744331876d116202065928081056e31f462480871a09020621d801f08664ab43b1404b87ca0fa400887ef0fb603342f087eb07ce056c10c836b0e2a172c09185d10eda084c99a833b07a100fe1b5876a802310e42168019014a004401f805500a202043d581d709d613948db84ef021e03fc26c822f009626cc4da89bd1362147419789b50f561ffc4d68bbd039e26e47b0814705aa19744d2404b8022006402a805109de13942758081007e012c3ff8bbd024a296c2fd8a56824b00fc008801900a2015427584ef0102012c3ff8bbd021e139421c842d236e075c052812d0656147409285fb145d04b6025801100320144087805509de13940408439085a46dc27581d7014a29dc51a851d024b0b64194404b80220064028805509b203fc089810f09de13ac0eb80810f5600fc052842d0fc60124025832d024a29a454d812d0a9a01ac685899e824b10e4219856506be1cd44898915117e08f409289ff058e283211eca6114f615349ec8994824b2b342268125142a11544b94125a1ea4e4416389a31446260c092823c865b004400c805100aa13ac26c8081007e1f8c07f80490226043c27784e503ae1eac0528a5314a2296c52f89fd0a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x332092c023275e36da067c733007e00444c58175051a1f343e8816681930044025803f070a030c84187ab0192073c51389f90dfa0d54023891510ce05bc05583168193004401f8385210628ac50081bb008e265448a891f2592219c88e8a1712160b5416e9361139e29d40fe865f051d02c68178264814b012c0088719003a1c5c8ef816e809700fc008801d00960e140f780b10f56029437b87170e2a1c3438c88630ee6051449e897112ee25fc4b480b31d8e3b3c2e2814c814b032401f804b070a07bc6638011051a02c43d58439003a02944b6893d13060d640678b25118604cc4b581250292152c985893b223a40520a4c0190866039c03d8d5312bd04964c18439086615944b9854f0239033e21c84330e624674667854f12e50296058803f00960e140f78cc7002205241f483e701490326058803f00960e140f78cc700220fa41f389750292029605286f4816300fc025838503de331c008843907d20f9c00e8d3101b602c45158975019205d414686f5077a1d3c9278133136a3c4416c917a819325d401f81ef003a218c0a240b19a6200fc02581ef070a004400e80b10192032c092870d0e32033c4c541258f7e331c0088125051a120c4c18a5f099a0642064c0b11a62012c00883e7003a1c5c257812522260322058cd31007e012c0f7838500220f9c00e81b1016212bc0648307051a06d6889898a816325244b6801d0196289c28f80b11d9906c601f896d0022007438b871910c62a7c51381918a3e3b32067c01d019e39d43e8902f14b625fc50489f10a3e02d41668ee282eb00fc5158011131629dc14687cf00ce29d20b3c067146505660878cc6824b00fc0088e7510ae262a06dc72b0e5a262a025c10f0096007400884390a2e4ecc01f83e907ce036c10986f50e2e1c64067814512da25d44be80f9839e0b7407c40db803a10e402581332766004401f843b003e036c698878122663224132902f1315036e01f80110f561f5c3f3810902260514588896d12ea260c4bf8969039e0e3c1ad8d1b008d0336514854f1471015609289c08097043c025804f007e48144b6896105b2008a025c03f003e0064219801d021e48144b68975121a084c0e78485198e3d7c16680c512ce4c94725403f8876007c59580550022006401f87f1057a45c41e9403f80aa006459a8055009600440668a53007e297c06d83d30fde059c52c40db879a0dbc69887b714b500fe01f80cd1206012c4b88055002200643ed8bd907a6479c0c8818902b22c12066c05500221c5c06687db051a0cc41e940cd803210cc06d80cd06fe036c0668011007e056400e80c903ce48940c2882b21f612ac0c583070866006403e801121d21b948fc4159803a4832066c01100aa00fc21d801f0032007408080c900a20d8c6a083d30fde03346cf826481b7004438b8055007e10e41f483e700320f94257810f00a2014c1b584e322ae0f4c3f7885321c60862052c439003a1d3c3b781332409015600880a50fe21fbc1e283cf0fd61f6c216803f00d6012c00c80db084e2fcc0288055081e05640ba8e4b0362306c8318663172906c60d884891b7905d600880a50fde1fc43f583cf078a036c2138159038e05d20d8c4390866296454b897d099e071c2b28a670a9e37020acca7514ee18344da40db802202943f883cf0fb610b401f806b009610e400c843302b225d452989cf00c636dc0e081b112a2036c4ca41598582004405287ef06160f3c216803f00d6012c0ac816712f905d6025803f12e202941e780110fe21f6c21c80190866072c0de893d12be036e26785652492036a0acc1c702b2018c0b389d482b310ec1f4801f07ce00746208dbd0912296438b86f50a2e2a8a052c43b003e34040528d31036a05640ba87bb0f6a29da0bacd5f14e905660ac801902e906d605282c1061600440ac8717051a34c400c8a7b152e1f3454d817589ce138c0294159814a0b041858d310096004452982c914b21eec3e68a5f14b60356386828c814b10b401f806b0096004400c801d059202940db8a5f12e20e8c1148bd91146078c90a80cf0a12164c41740a58f0e34c406a87b501aa34c4025801107ce00640ac8e19014a33ba0acc04b002214dc52d84e91476121c00240d5809600441f3801914b214dc052c717095e13748ae403f8022006405280d505820564185803f045a2e740eb931502e900fe06a82c102b20c2c01f80a50022012c00c8a530a7a030c3c08b9d03ae05d68b883d482b300fc008804b0f561fc43f58a5314ee4d5438b813b01862804055895106a6011c37f891510ce0c5a06ac03f014a0044025801907ae1eac3f887eb14a629dc9aa87170276030c50080ab12a2011c48e880f01da06d44ca91711a1500fe0528011009603540dc8159007e0f5c3f787db02ea25744ed81cb05ae03e62448f5e807f0b0418581d3007e05640dc80a5009600443f787db164a05d44ae81cb0912332201fc011014a03e4160830b03a6075c0dc803f07a9075e21d8439085a0fa42198343073a0e84901831283a70564008804b03ae074c1e283a30f0214f452f41d7837200fa0e9c15903720294008804b07aa1fbc3ed87eb14be2a6c29e90e900320144930825103b2358411b415982b203546834159802202940e980f90a7a05ac0ac87ef0e2e0f9c0dc80d507d20064184874f073a) (ReplayFast.packedGroup 6 0x37c50a40b5839e0044216804b00da01ac21c801908661e0c38680b514122a6c0738a1f2592097403d856b133e27c403a8553059a09f473b40e7869e2a6c80a8887125e4c2c9ae854b0272039c4cf40b58dee073c1ad8735123e447405a8191077502d61ad81cf002210b4025806b01861cd448f911d086a01b41f483e5259209740b3898922ae06fc16c89a68097012c00883e907ca03e405a8245025a1c5438681351a621b0c08b4135848a00fc00887ab131640bc89982f4825b02d407c8067009600441468135007e34c4096898a826b004412283e907ca1b0c36287e70b96045e2f0830f05d902d607c8067009600fc00883e907ca02d414682fd135a388c69886c30d8a172c2f08325136d02d601f801107d20f9438a870d016a058c4d640b580221c6438686f7022e03e402581cf016a28244d487d106b61cd4174891f10be277205ac019016a05ac02840b5822e073c008870d0e2e1bdc02582c1026a02d40b5c43b003e03e495e804a816b0d3c4d88961118202d42524135869e045c008870d01f2012c160813525920bf44de88c1130a011c89881be826b00443868715022e03e402581351356286450f82ef05d21f444e282c513bd04d61a786f70712045c0e7804b05820edc4458869062e02ac21c801d17da07440b7411781f2012c01f80110876007c5158117026a0e140e289752592420c50b8a01028e26d41778268828f0b040088245028e08fc01f8a2b14ee05d49b5890a828f1c5438681a714dd04d601f8a2b01f2012c008816b140204d437b87150e1a29bc0a381a71369051e17782e9139e27a41c58146834f181c53b4135807e28ac1a78067058200441468a7b071e0edc4458869034e04d4698898b249e092c4da8a6f040a211a0d3c65f0cb2273c8408a6e82d703e4033804b007e004438c828d02d61b140da8d3082d703e4008871900961e0409ac3e907ca1b0c3f385cb0bc205aa08bc03f145603e40258011003210cc03d899503760e3409a874f0382069c12e82e9022e1c6494288c2822f26d44e780670d2e0fa400f83e71402088408b8147054e1bdc37a41c180221d3c01f8a2b132a0e340dd8433003201ec00f81eb03da030c8418a5314021c2c0a389cf05de0b9432f8af1044a27a459e8a6e828f0d3c16083e9028d04d601f8a2b132a06ec09a4147876e222c4349081062a29bc0fe936e826b007421c8135028e48141898974828f00fc5158995071a012c160801103d607b45f280c3210602ac5298a010e160d3c7bc831681f3012c160830b018e34c405883e50c1d035650680c987d20f94561878f13ba19c4339908b1409031e01f8011022a035407c40b1807e00442398b24809700fc0588d31009611cc00880c1800a008c049808d189637b46bb8b25012d029601f80c105ba0bc2040c0110e2a1c3438c8a03141217fc503404b816234c4052804b00220fa41f287e70fae020406380c922ae051c01141b9818606de02387350dfa27f20a3c03f002210e41f380190866341c96481ed0ad6030c06f82d5028d06461c783891445051e4eb89db1396261c4e6835b01e9032630f80a4818f00441f480c90022012c32f828f010202c469887d70fce02940d6843b003e051c5d4822511861e0c135873f0d0a031c1708191036e0d6c54389b714aa06c432d40c7818e04ea0dbc6070bda26e20d8c38f1226247c497911d0f2201561df82d900a906464da860714dd051e00880b11a621f9c1f483e522ae051c0b5ca771c5e29ba0a3c0111a820fa41f291570096197c14781fd010202c469887d70fce02940d6803f087210cc0a3874f1e66230c12e90e903da15ac37b8af902ce27c45458a9b133e0b3433c8553201d059e00c843307ce10e42b580df06b61cd4489891f125e44740b58167086a27d20b3c35b071e153c0b3879314ae19e44f2416b886a279a0b3c54f01ea1e4c4cc86791311051e0d6816706b6051c5018a87202a44249b0416794122a6c50f834f202a053647d88ba828f06b41ad86fb0bda2a3c50290150c3624b44454081816234c400887e7007e0fa41f28081028e05340b1d1571c2d053601f8a2d1a6200443f38d3b1469051e00883e901931c54981408180ce02c469880a5002203243b68080819302c469880c9002210ec00f88c304d1032601f89c70022007c38a87190ee6089c61f40b1807e004421d801f0f5603244c580f9226602c207ccbc1145628d43e68a3281931eac01f80110e1a0324927911f0229032600887ab007e008c02c8145226600fc16989ac814b00fc00880a5019203e4033828d028e262a0a2c2cd05b2330c4d341258032058c02840f9807e004407c828d022b0b8c1de8a2a81f30c2c20e8cc71a9e0ed45eb40c9814a00441f483e701920c2409240c9809605ac08a8d31019200fc0088439062603e43f387d7146a287c54d83890e8e24c443e89330f22152c09c80e781ce29a207cc14501f1052616a82dd13a90516185841d0b5903e601f8d3108e610e40258313014a03240a2816b022a004421d83e9003e0f9c14686f50e7e09ac07c8a33143a2a5c1c4893110fa24cc3c8854b0a9e039c53340f9807e0fa41f280f91472283c1ca893110fa24cc3c786710ce6422c5174145807e00445158a770fce29d416e8022824b1d3c10986f4819302940678d3101920492099c54b01ce)) (q (ReplayFast.packedGroup 6 0x1541218a8880ab013c02580110fb21fb41f485ff0c1a090c28a89b90e2a174416e82550045013e02580110fd21fb401f8a33146a17cc3068738809700fc008804f013a34c402587e700ea28d2025c01100960274698876f0eea015401f804f14560fa41f38a3308e6122437a8d3706160b0414e809721ca32340448cc680eb00fc027809d1a6201d44fc86ff06aa0044025876f0eea28ac28c843907d20f9c21983e500ce1f5c37a8a390e621cbc8ce8a29019a28bc6a480810e6a0fe4489891d144a24bc47284e5016216244818a0f037a4b244c7409d807e013c00887ab015202744c58a350e9244945168d3b009e00fc3d58011015202744c583e90e9244941f28162813b02a43d5809c81530154027803f1466031c3848ce2813b00fc0278011249e049202ac04f009600fc008843b085a0fa421987770ef234c406780db146a2ebc901404f809e00fc0088055013a0e141da81cf0376420c1858a01132a031c9648023142e051c17e89b4813b015402787ab00e200fc06d804b002210ec21683e908660f9405480c72406186c05a8023013a3db456a8db721923d242e28612813b186c02580110a7a1eac0388439003e439c0b0809d0176120c92784a11242388c1128bdd0ebe08146e540bb8c361eac0388011007e262c3a491250b7633ea05ac04f007e00440a282cd249e262c81789e90fa227c2054c04b002214f421c830b198e439c55f800480ab00fc0548055198e05640f740558022012c21c842d0a821c5c01f804f00320a34063898b249e3362027c04b002210b41f483e71a621dd43b7877700aa1bd4027853d00d602a465d861b189a3454059c09d275e008a054c1c5039e25d202ac04b00221ddc14e800521ca1072027c04b120634c40598075002210e4219873106920d0c395872d233a013c5008a5314f6298453b834f008e03d4489899510f64b240e88a1701520692027cd310e5a1cc405980750096146400881cf016a0d6c0dc891d123e239488e85890b1a121405d8a6d147a0e3c02780548177073c2a78551149e268c02792c91382064416c83be816b10e4219919d0e5a1cac1a18731003a2a6c53480e70a9e4b2405d8785199d02ce059808181024bca059c081007e0e14008804b0ede1dd421c83e907ce1bd41858cc70582439c0604081807e0e1402580110ede0fa429e81ef198e32ec79640758022012c3b7877507d20f9c18386f506722c4403a84ab25e501d621c842d21062322025c01100ea10b4025806b210601b46a0876a80eb00fc040842d009601b4008807514721d245788a2d016628d406187810fae02d2061c03f01020044216804b00da01d451c80b3146a1d245788a2d0cbe02d62ff8a3281671d2438691d880eb00fc0408075141e28ac216804b00da004421c84330f0e02cc32f81151a6202c43b98803126a24e448b88e501aa159406680c281671e1c01f808100ea283c4fc8a2b002210e421987810f5602c449a8939122e239406a8565019a02d436e80c3016503563d5803f010227e400c8047146a135c26d8052818700fc5158011085a012c036806b149628cc244906f01aa04ec06190df070a3e4206ad04d0f5600fc5158a27093a162c7828109070902d600887810f5600fc3c1870d0167011c51a40b18e8e0e543c3935d0f2204cc4c74075807e28ac008842d009601b4035843b08720064219874f25920974578807b131e278451681bd00ea392c0aa91ff147215ac8e290930aa63a4c75885c51cc90206008842d009601b4035808114020d3c0598d310162292c3eb8a7714f61bfc39a8913123e21ec88e88bb142e4b2412e899513d206ec21a40b1816634c40588be914e902ce008842d009601b43d59133018e29d416e830a81030044216804b00da02043d587bf0fa21f4c8998a9720122a42040c1cf002210b4025806b1a6202c405987490faa1f5c42e878301020d3c05a80d507120eec002888b0912245c0db8a9081ab0044216804b00da34c43a48af10fae1f5450f8a1d0bfe286205ac011085a012c036806b003210cc8ff92c902aa01ec13e84fa8167073c0258011016a02cc36e874f032203e400880b501661d3c0c8873f1a6202c40e7842d009601b452580d5069e045c05282dd152e05341dd40d5940e251406a82dd26c9045e008842d00da292c30d8005004612248648aff0dae16f454040d581aa281a07ccaa901ce0eec44589170e6a011c37d8123140502ce05a8d3101620044216804b00da01ac42e87830dee1c3407c8aa9039e02cc12e8191077e222c48b873501cd02ce55481170166222a08bc3bf086a0e3c4fa40b39552245c41a873514b628244ac80b3159503e669880b1007e472c1f483e5059a0b6407c868522ae269a07ccd31016200fc008842d009601b48e582c1016a1e0c37b870d0d9219c45548af1039e10ec219869504ba064407c80e79412039c50f40f98e6a244c49780f90bda2a3c6aa8a1a81f32a1c6aa8a1881bf296c52b85ed14a902d669880b101be02d2058c011085a012c03686390cbe1bcc05840df9a6200fc06f8803000a13bc0bf40df839e0044216804b00da01ac52580df01f2039c50440f98e9e06440e7835b1a3606e206fc011085a012c0368a4b0e9e064439f81cf07d20f9c00c843307ca287c4fb8a2306b6011c48981b1125e455c3c8854b0a9e) (q (ReplayFast.packedGroup 6 0x48e7b78507024611f4253862b0199068e2558f5c832f1c943948e80832316fc24d83ec82ff1684698416f88861114700414b8c5216c209ec13d0a02052a097c2950f161a0207dc27f0c5a49d4133801b03f20e0409782f701f605ba0bacd792532380a01fc0091b0900ce08c867d0cf600d40198249007d036e22b86270d820a9413f8f9d055e2d0442787150b5e07ec06d416b80123a22068c45709562e0406840db854a36ac06d8b7082cf1b04152827f242236ac17d85af07860f3c678868d08f61d4c3d24163801239920adc0091cc505662a8869a829f0ad40a6c18f023505260ab91e6828f055400740d78c66035a0a2c58100e104ee0048e34827318cc1528528826b477488d409d83ea0272068cdad01a245e478c413385ce07ba096c2c3173502f600b8039017a0882092c777049a05ca091c7790951045e57f8022822b130c07d40f7823a4a9473e40db88f6036c07b40f98572099207bc47b25a6143c06640f5882e491a078c13701950046008825e81cb004407240ef802203da073c011042d037e00893d281b700443a540d780222d9a06ac011041d033e0089182819b004421f40c980220842010c0110041031e008803703ea0a0c87893d5157102ee99d881e80e301c405d8009105d02ee03880ba817f04c46da808d1ae102ee5a58db680e33db405f8071018e09f42dc91990862032485982152486103c1488c731eed02d60fa9199086209f41458cd7016a02ea064c0c71ed602fc8cc8459085601c4208844708ce01747b88aff2762171444d889321a215b485288b90a360ffc7bb85d719e2030c34b8d311616122a063cafd017d030e3618cf0818307c44cd407180e2392a05fc07109f502ee008883b0502369c0fa806d27aa10c48768763074a1b74375908d0b9602fa05ac6e50ec502c63aa826880e3065c0388639012e3daa054c01108b201b423e850726264702006c00d273901c68498070814b00b43b8409d8c5a2bd2047c2751b6d02160cd8dbe8103394c2bc8e5680eb11142248dbe80e3025c7c140598d861a343cd84770b5d015602a8059012602147be80971c9d016602a8f5f15a63d6a02ac0830122023c739863d1fd5013e6de8db91b6a023431e8d708097021c738403f873235a200fc5731fd900760048fe880332bec7d74011807e0154033804f1a62012c008801d003213a426e8a5b0f72297c848902f05a20a344c989e50e2a36242cb913f0d06037a00cc04b003245cc00e803f00aa013c698804b0022007c52d87b914be424481782d1013a264c4f280a509ed007e0a7804a803b125401f804f00e234c40258075010213b402c801d05361ee452383eb1505007603a801100960204276803f00aa019c00f8019003a4244817828d0dee1c640548a471322278c0d189fb06b60e3416681df03662432054c04b00aa0b44008902f2122125402780710102016401f83eb035227ac052c10f1b110166008871500b10276027804b00220f9c1f28749229d02065dc8075807e012c27484d109d601d41ac835b12b101d601f8055009e34c4025801100ea020438a809d1506254c531830303921ee41ba8a8710624244817899713d62ef45ae8a7c810300fc02a804f1a6200441f480810f720904541409d8e2a1c64501408180aa019c008828d00b22a1a03ac03f00aa019c0278d3100220fa400c83e50e0e01448ab808100ea1ee42f68a8f0406281203ac011141201d41b280ab1621020602780710b8600fc04e85ed14d202044ac409d807e29944aa80818392216203ac03f00aa019c0278011141229a44ac87190392035c14680ef153620cc407838f227a223455585192266275c16a83b6807f015401f804f009603c400883e900ea1c541204075946a32dc51686070e71016602a801107d2090202ac03f00ea28cc008805500ea2a44040804f1a6200fc00c801d07ca1ee454b828d06620cf41858b57058201640a482bb043102061f483e50dc61c54131815a80eb01540278d31007e00441f483e50d722f44185828d02b61c5410340559c32012a027c01100961fb43f48055009e1c642eb83e91012086410e85d0809f01d402a804b00221f643f6804f0be62a5a027c01100961fb40278081029202943a3838f00ea1eac16e8a0706fa2e2443f4081813a0204027838f00ea0d6c02580110fda1eac0548a1d01624dac1df40b1838a06ec4be92c9133902a603a85f300a9020603a8055009600443f68080813b013c1c7807500aa175c02580110fd21fb43d587470152281c04e80c881530fa4485888b043221a438a85d103fa4d8204ec93b223a242c040c5f3140d01d602a804f009600443ec87e90fda1eac5488a9b05ba19cc1c780751412020450f874726ce242a040c04f009600443f480750fb22a6c02a87ed152219cc16e84330876175c34583e907ce0064184874f0102097403e809d0dea1c5410c409d87ca1cc46888d431a9a29a41fc827d04fe418c63640818e9e0c24504834f071e1eac1f483e713ae0ee4445886921022a0c38a8d290de901d602580110fb21fa454d80550fda2a44339804f05ba10cc21d85d70d161eac01f83e907ce0c1c38c8075143e1d3c37a83391a223e349bd4075871e1d1c3c7893b223a0ee41ac895921062db44bf4055809600443ec87e90fda01541218a8a80ab012c00887d90fda) (ReplayFast.packedGroup 6 0x41e86b8df8818b031402440e9a12637aa062c009004501268498049036d02f660a8cdb17750126849800501d2016405e87ab05820c2c0248111020e00b42218ced08ae1eac0e080c5036a38a435b84170b8603d444d889321a2202c85288b9158e122c707841923762fbc12287b70c31041e7018e070af21a9c7018e070f12041a088c0e9017a1eac160830b009237542bc80591bb21e24353810788ae1eac062853081a3167406840e9800a016405e84570f560b041858049018a041c08e80270892039c2bc86b701d2021c7344107820e021c74941078f56115c0628579182e1a9c074c7890a6103163a887a1227e2b8a05ec0050f560b04185804900b203140748e291c063754710802d017903a608387ab05820c2c0248057018a03a46e54107818a37b2074c02d01cd03163d582c10616012402c8087018a3a4c0b18eb31d56009c05e40c5810e015c3d582c10616012402c816b1576009c0628e6301cf105c09580f4818b009c72d80bd882e03d48bb80e28093012402c80bd21f60a0c87883a51b3e0afc8e1929b066a00ec38e80e703b2028c19140bd817a041c1448c98817b02f40e98048817b01242e482ab21f5018e2bf857920a9015e20182a302de37fa024c04908ae18b4141866a8093435c02b8049168e016480f90f08093016402b889712120a241e483c30cce16cc0248063017a41d47548e1f20a617740188403004e104c5bb40bd84aa446c64f908c80c7225c02b828900b2336c02483c30792018c02c82890cce4cfc0878255229235449d38d5880c7225c02b82890cce016499f85c911e6336c9e783c307921adc087825521f605948a486e52152430c0a981db09262ab40e480631ac6318a024c3c3079202f412a804880af0a0c02c866700ae48e42e48c7e80af015c0cc8d3080af199c2e4914b0222073c02c86670b92452c19987a7066a411c88982bf0442005c02b84e91a622bbc0628022809301248a440a7814e4264074412f888a06e2092c46f025d00661608018813b0a0c04e40df8b360492063c0df018d0646225819081eb110c07a40b1887a02c20eec0df1dcd037623c80dc81b7118406d41d98e3236a20a5c5c70295075e22b920282071654081415d8d3a05720e5c05916dd070e02c927e832b1eac0ca41ab8e460eaa072c35308e101d607281aa80b301d486b807524e6072c02c81c30095059e08e81670009074e87d83830389050e6f78f310286408a074c4bf01d104b6277873b229103160e9812d0189074e5bf8b650f662df20e8ce0f1c16383427f8e80825b23fc09641cf91e6073a07ec03d083220da024c0fd00924ce484c41c99822072460941cfa08e0bfa0bbc5731c55011602281770695072e03a90d7112e070c488808283931eb460a41c7912e020a0d4c08d0351020e04180bf817e04c404a85e2838b07d4141822682df11240b741999796114c5e281990f822f320e1d0b300e906ce14485c9043a449c17f41678af615cc7b840dd808622ac268840c818b2cec5a987b316a90226048807080ff01fc03dcadd00f501d62c88074810703146be8ae080eb001484980dd011201d40488e4a80eb0224041807501ba10a46b881c1109e025413f8ae08113021c0418429011201d406e808b088636cc6e0802d082e023407a8db521a222e459f8dc704fe213a044c08b011101d6041842900ea0374725809101ba020c03a81671c9635fc6c084170922235c2a1416780ea037410f8d7880eb022c03a40fba7ea375203ac0830852037403a80871b6501d606e808308ee0224016807508ce18e427c8087041602fc0b380f51b82021462086c1054a09fc0d9889309fe2f0c6d588af0f0e1f6c8ff855b0aae4f3c0b884b101f5022606e80871b71020e04180dd00b2070c74d8ff701123e1a0e1c05901ba01c404181c3012a39c2041c28b01ba01640e28e9b1c16020c7c341c5851601c40e180911af5070e045807081bb424c06e41c19ae635e46c08d87036b00b42e18443082e40f459f41b38d8209fc6d591071785037644b80dc82cf1b04152827f05f5037602c8167009502f605e8d468097012c8e88ff68097012c6bd808d1bc1012e049804a81b7118c2338e9e817b31740438c8a80b3164402c407f806e236419b80dd04b6452202cc07f07ee016486b80db036a1b04144845f04aa0be417f82ad055202f46648c610106323a05ec2550179036e02c807f21ae0fdc31c84f900e2022c04881b3186e1b04144825505f20bfc15682a9017b02f45fc405980fe0fdc0e181c100b20fdc160830b01b5070e03f83f700e2022c0e190930365070e1fb863909f2036c02c41c1a12606d202cc059000906d606281b280b301fc1fb8071012a022c0488059212635d202cc07f07ee01c4048808b08c21b04145820b1ae605bc20a8d7927ea434445c81b909320a9413f921100b20bec2d787db208a33c20c3c82900ed04ae8bb8b3e820f09540d140d58146061c083908d01aa452207cc49d0056070a03fc1c108fe189c15c812b236201fc00b818501f219840da41c187ee059c0dd4115831a04520dfc6db0dcd04fe09f8e36837b170c227821a8377424c0db41b98afe1adc24541b7800a2d2c4e18d76836b0ae447691b123fe46e20d9cae11afa06c604a80708353024c6bb40c5818a08c20d3c0a302a648920d2c0a30041)))) (q (q (ReplayFast.packedGroup 6 0x3a44746857f08c204d424588b711ea39742124135912e105474640d58c7a023435e80d4825709c472d40d5a1ca1eac74187610f020352075c0eb004504462238461082237ec9d840eb992618f40d4800481ab16ec1ed8c20803f34c406a9093003d039635d84431cfe3a240528e5a803f007c011407f8b76187443a401f803e4a6400280d5112e439403f80e501be00942cc810f107e39f473f8e8308c21aec71b905f21a2037645c848b20be226485c882d1126425c0158e410282037206fc41501bd0396583802281c31044214804a81bb127406e40df882e3a3206ec501013618fc8f4852d016e02e41e0835310fe20d43a640d5803e4a640db407f821e16648f686ef21be188408a815f00fe064c2158431233e07bc469918b229208d4119826b23fe436485485110ff5028e08e901d207640a477a857309fe104407c401f8082424c00f40798ae64efa00fc8971a62001402085a10c7213e402c8909014603547f48ddf1fde014c7f98cfd0bba1124351879d006e01e40b88185031e062c7948505003e3b7c494826d04de2c5c5fb9094803f3fa47f986a30bba33f40cf90c7166e30340f4801e81ab3214051c0a30046016431c84f901be4cfc2d084570eee40ac4778909012647ec6fc8def0d52110c06a80a5013a375206ac6a90b66110c2ee80a5181a037401580d481bb17741f8907f1136224c16588e1214a1a042a7929081ab02746c540a38146008a03cc0790522179c6068b290aa6154434088a52521028e0498def00b247ec0518df90b4218e427c8909021e03740b681ef11a60f1c08e816d03ce142435491fb088606b406a880d0bba02940c58b031ba6060487840dd8d52168408781ad01ba035408e40dd8d52110c631880d014a00dc0c28dd300f207b40fa82b10022462a06ac44307ba15cc27f8b15156e29cc2958197116e22d43118625112a429482f8c3901da0644948883909661b62051d1fb08860f742d080591212043c0d680ab01aa383c62e8e0d1c26316c62b857309fe028c35d8143156e29cc2958ad901da188c312849b092e487a06ad1fb0886168402c810f035a02346fc86a901b203546c08c65014a031c6ea40d98d52110c631880d014a031c6e940d58156110c1ee857309fe2c5455b8a73032e22dc45a80ed041a225485281511062188c06a819f218e127a06acc3303220c6494840a3861a028c0a985a1021e0354469922480ff057c080863b00d1017e356848a80a7105420b8fe8809f1cbc20540418046014c06e8041063a413c872934a8083014c02093e10082001406e8053023a0254049879d053a013c04989111bfa23ac62a81dd1c0e18741ef803717ee111c35a84630c6a01fc6d2805f0a0a194429588b301e61d6442188a101b223bc04d8d9081b336946fe848511de06bc0ac929080ff055c2868185030647e408d4041800a037402980e5006e036487284fd083a010404a8cbf00e211e403f40d9800a1ad406e80e10126319c06c40e5800a037402980e521ca02540468e4c81cb03743ce40e184e209cc6e640dd960e00140728053012e02548728e4a81b30f6c591405380a6186a064c10f0b42234c0f381ef078e42348a480c901c22cda029c053202e001402980d9012a023403889111c990366002808d00a60474006c8971cfa164480984ff0d6a105458a88b5214a003480e4053800a025c02980d9012a2ce206cc0dd01b20a040fa883b00da057c0aa84310ec61b7437585cb0a69014e002811d0d6a15cc06c80dd012e0254046806f00e2106446b803d00a638cc075849d082e23e45e9406f912e044404b828103ea20ec036815508621d8c03786dd0dd6172c09a4111850207d46d3883b0c6601b40af815508561d8c8ff86dd156614d206ec0dd012e2cca083c08d1d050376002810703621ad41ed85bb08320372083c005023a0f6c2dd86b50ae605fc60340a1834e48941e380a081b3001435a80d9023a03940498e091c0231546fe857309fe0f7c04a879d00e216840838a7303ba10540ae8e06820f373413886b50b420a3c5bc40e5800a025c0d440dd882e2f8206cc0d9012e071a06cc9110f3902162bd8084818b084c99340bd8c82366c257403f807e024404380091ca900fe6e2808b007d01f6488807080d7023472a40659d2e022c7c24049823a0014083878900921eac02c85790d4e0314035807d0f4e48e43d0937106820e1c0c786ed0e7e463c263859d00c901f60a6806b80921eac02c811100d501963d580bd17662e7c58f8bfd07660c14149872901b20192035c06b0886031408386a70af21e240248059182a01f401b810f157a04ac06e845b0ca634b403684dd09a201445d18bfb180a03945d5412b8d4e1e24221846f08222d1445e88e1274e1774863868105962d8a06ec6a70f12024c2bc8c15021e2af4221807d152a0f740d68c571c1a47ec5f781d1265e083427484dd01da188c3128c2b17f606ac419407d88de010c23c80dd025601f42eb848b0522103c34091db080e24040b884b111be15720a6cb73020d01ae02487ab00b2044406281070d4e15e43c48049182a024c01b810f157a37b422d86531a5a01ac03684e909ba01440ea81e1174630ac5fd8b2f17922b245d5412b92f6175c06e41118f4e4dc40a64107800a031402c8107012606d48498e06820f024c08390931bb1) (ReplayFast.packedGroup 6 0x1c06982552236005456d80d9802e026612a8c9d04f6026437585ab0ec5034e00382c1035a1464034c6ad00e20c2c06980d901d6036423d9299000e16f46f99017005a105c980889b112643442b690a5117201a40e685711d06348481183fd2332266c08784b1085e005c960856681d7045c6e9406984da01b403484311625039632a8daa81a701c494c8007088e034c08081e901ba437c0af859701bf467c09940dd81be374a069c07101ba408c00380d32532111c070d0171d06094c81d40df9c0238946bf82531c19034e7df8fd302b63f140698ed881bb01c406cd0e510ee001a069c02b260243ac56340cb8852066a053cd73011636ca012c03108ca17740128020813b18b404e40818b9e2a8490b40758102029c2c28eb4803716740b090ef0956041406581e703fe006c1d08074819315cc2bf8eb48023143400840bd9ba612746c540bb850643ec878929b038a2c5c1d28d38816f16147a1406780ce0e0456d801b0b2606240d081570a0e060c93a829f21320d2c1e4936280f709fc1e786c50b4211cc17d829f0542426403d923103d9029e2bd8080814b1b143bb801e81431ab43b0812f0846192a04fc57f181101e603c8e0e80f70cd419b85a10e7601ea04ec283038502660938fbb238501ee36283e080cf06246ae40638122391a027c731009d011e3518d8480871a8c6754041810a388201ac6970d620102010c6a3158e105411c401f8c5a2faa008c47900861314260807a801b00bc9ce400b81762e9a003c023006a002c01b91b1000e43949d78e0700e605d400f89111bfa31546ff81f5004202640a7800d00ce446c3648245166e031c316828321f600440e183791b4a06bc2d98505023223c408f4035800a001c005801f006e4ebc475911b048a093c0068697122200dc5fb809708ae4a6402c8909006a167c3bb88ef20561eac22190e503ea053c316828321f6008493b81c30ec60264429853f0b6641a409b849507da034c44d889921a2202c41688b90c32122c031802b017202dc0238355225605ea031cd9302323672025c823092a3ffa00fc007001a019c0058037253246c40a7801f279a207423c82b1006a012c364401f800e4ebc00f90e51bd9007e0068697000e4394005803723624ebc00284431bde37e400f8dca8097033c666859f0eee142c1e687a923c9009620f846a8017001c87281b6800f001c849800b195a0032005c897000a03540028107000e0014005805921ae009404680de804b0234072400b800e002c0068005006a1a5c08785a1009620fc8128443004a105c82f90d1011a0372025c00d0d2e001c0058005004a012c0468e7e8097104482f90d111722c5408e4025811a38da005d0df085e10ac0af8101001a00d403185a1233a20ec0254007800a009400380931c01001e0db8911004a06dc94c803700e6015c002800d00ce1a5c01a87ab0b22416c36493af18aa05d47038dfd0ae613fc1ef84150bba4efc45b88bd116a043c2d0885111c2202c8528125273a4a4400080070a560544311809d1b22002c5fb90f103ea446c8fc823501de0044562400b9bfa381c94884b3189e314c6e6824704de002a04ece071bfa177462a8697015647dc0638245218e373408c8617156a17045ba4025836e244404f800d006a06dc04b8059000a027401b805700ce1a5c08785a10126318c7068d971c4a47ec015801f0bba374c5fb911b048a093c012409f836e025c02c8005013a4a3420780931c1a0364712409d836e24449d791fb001a00d40db9299012e01640028ced006e015c0338697021e168404e80a117ee446c12290c7049e37e4052905f1136224c868880b214a22e458a8e0f18ca177494890950c2e12c404f8733029e0a0c0fa84f5014e02f2052c7ab2532019c34b8c3d1b26366484a85dd0ae613fc58a811b03da079c58e88bd116a0a443f7813711c242943408c0f15b2153494840a18142029482f90d111722c546ea801f1c1d02966c9801f1b1502762d0810f253202ac8fb8245218e02740638c5d18ca0294636409d8d2e02840648e0f013a373a064c697014a007c6ea40a58f561a5c2b98b15116e22f445a8895101642942ee929103222ad45ba8616814338a46ec809d962a00b48bb80f480df15fc0bb4063801a00d4364810f00ce057c03480c90096003401a85a1021e18cc03390df02be47b408a919f11a6064c15992252292423c0e5404b8b42057c8f688d3014207ba01ac6cf00b21b32005c5dd0c2e185494891510df612d400580350db20824188887880931b6c37484af25e5009684a907f263607b42d987ef0506430200fc41301490036012800d003e10a402440258046003400f87ab00924a6401290e508ae00143ce804b00c6027494c90e5011a024c0708443001a01646c2801f0d7a02946b940638b2606246ae838102910096006801f00924a6401290d7036d00960069093000a0234049801f0d7a0034024929900b2015c3ce804b1ae6361407080a48033119c2318d80801b008c30d8005003e03ac87286bd001a00940ca87ab0f02035494c806300de006206ac08d1cf901be140883b171e459c16a8bc6804b03ac037800c80331eac0ca878118250036075801f000a0354046812b1a5a103c87280250d7a4a6408e8b45116e23d400c81950c9a00345a8412b912e1af487280250256)) (q (ReplayFast.packedGroup 6 0x94a01fc05708ce373c6e9803f1ba9013602b84671bfa3804701803f8ae60082018c6c502e60f3c49388e7100100ae001805900e6007e240859d000e043c00184570c5a09fc067850d0162005c88d801f037e14cc979401f8006033c286800704fe02c40fd850b0c5a167408784570c7213e40eb92e7003e4bbc1748d64802710a40094029a126000a005c00300b2002a009c071000618e427c80071612103c14580590052110c00980311b9e384c62e8e0d27ea434445c80e304fe00ac70a4031802600a422180030c7213e40038b09081e0a2c2338059006237647128c6d27ea434445c812f1c6200d613f802a8063004c01880288057000c31c84f9000e2c24087802a806300c422180030c7213e40038b09021e0a2c233807300b249f401080dd188a15fc6ed827f00571b14493852f009a4b02009c003000e0a2c6f78003000e0a2c02c8df90052000c22b807301a2110c31c84f9000e2c24207828b0c5a09fc033803107ba017493e93491b163684450802b0136225400983ee8053000c003828b1bd9004e009849503e22a8c49140238696042c18d84e30201003e2218fa88007186c001800f01660154001800f082e3c32007c00f0126000a00ec4790189003e001800f0122020c00c401b803a3a3200ccf5b00123932007c0870005002e0468f66800700a40118003001618f400384fa8017002c160830b0c7a006408e801b016a432422c8287001e00d456b805e806b3b340458e3e80371ab401f4019882e1ab4005863d023a118c02992c3003200d400d8afe8033118c20b86ad003215cc00d8ec1011638d2029c463082e1ab4223802b2602434445c848b2586059a01ac57b11ae01c200cc463082e1ab476c8ecd0af6006a005c035082e1ab408e846321ca18f4223889715fe00b407380f5003634c44498573214a09f48118e8307fe01b407085d70856030a001c0230c7a06dc356800b0052008c31e8003003202dc01fc5bb082e111c01583f121a22b5c45c93e300e100666c0808b1b81002e44b88768007008c31e81b70d5a002c011863d0052006408e8003010a029c20b801b888e3ba2001c023082e043c01480230c7a2e84005811d0032000c85b90d111722c546f94003888e374c6b984ff162a017403f88b71bb220f444a83f107da0a940018495017a28c46d08179024203c434d400b8d5a008c31e81b700a6008c5d083db0c7a002c20b8447014e00b485b80e721a234c445c93e300e2106446b8be10d8600fc04781048017014c0118ba107b618f401484170036043c43b8dcb1aee363c20c90b700162abc44980af015a425c574891902ae368a029c0290239008e011803312220352019c2c1000e06c2011c0291bda00cc0118ad70012019401ac255028e036488d403380660f6c223806900d600d47f78f5b1f4a3fb404585bd09fe39bc4888fe900a62c542c888b70d923fcc53f80f280d700cc0348009018101a6003806902aa16e2034c11d000e225c0348cdf000e01ac041c007001239f2035c00901b6466413e85b9085610c409b806b24220a94072406ba026111c01080a280d315cc80b4033a586008a014c0290852001c0388095004500a60358099005200cc7a380690852003c143808300bf01c4045813700120854207805f1c6d01a67a38429082e4324217842b050e003c0048447010601c40458e9d1c7e1ab4230802b2602224c86890a51172025c2458eaf0ae2002464b82c1061605a410a806924c203fc08984d901d60d2c0ce856680d310a40048e9d192e0b04185802f007600e482183cb02063ab202fc581088e417c07c90d1084222e402f40338052026403585bb085200cc0348071028a2bfc78f808b216e434445c889b0ada002422386ad01424efc0888ea302723a82034c3db0b76043c2cb883f04fa01b465e842b085e10c48cf8069196a1e0404f8d3080d3043c160830b16120f3c493879f031a4b049288017211a04b41bb8891064d00ce21480290b760024160806b088e105c034808b1cc632546488e9d216e1ab4230889b0222238440585851d5e04e4756861d0bba00cc93e402980520024214808300cb041c0384029813200242a5844701a600a4356842900e2051406b808b1d1a0f7c20a848b01ee22dc45a8e4311aa258c09e806502723a62060c1071ed500a608785970052437c0af80de80531ab40878597107e002421480d705820c2c584840f088e03bc24588b5214a39f4775805d15fe404c797934900520f7c018809b203a030440340ef8afe043c2cb883f001210a4160830b1612103c2238e7d20263cbc698805d0062140414b81392039035e23084671d19034e0359016816f3d1c2a140a98b2e043c160830b009242148f78c9b03dd026621488768107165c0fa8f47013205940c491ee80d701ac041845901ad025e22380b680d7034c07780830152045404b8117012a01aa08bcf6701160b3a08acf85012a3fca054d3e10152025c22c806d04da10a40388095011639c472c832104c102a608a8f5b011a02a47264115812a022c0548e6e8107034c0778115012e020a08acdb9017e025412b41058d3a16ec2a4810504c200ac76040ef81a603ba083c08b1cf903be96180ee820b345c47b90d1088e0fc4130808b005604ea080c377229103be004862e81a710a406940eb83e64dd4640933881a7) (q (ReplayFast.packedGroup 6 0x34000800b1cde0114007400d802a0004224800d004e024403880110046000400a800d012201c400b80110156043c003841700060c041ee86a300b6002c02c863902b631dc72f8e650bba2c5410688b7116a18943118895214a4c8c0c8939d04fe125c44288db005e216c419925d01da431c13c8aa48023001c20b802708ca002c001801101ea434445c8e83025e34c46418034802f00040488071000e009c22480170032008e20b80f521a222e49df80070016000c13f802301921b14015402381ea226c40585c3000e002c0018e9d1d560464073824500523aba00cc00b02b6397c09d86a51cc9005e000809100e2043c2cb8049000e105c01384650016005c00c80f521a222e40118e9d025e3a8a011c0010892009c07a889b1016170c93e8119005e249200cc00b02b604ec9978e6a802f00d400140158002002c00a80170832006456b80911c9100667308006802f006400080150112105c000800b000618e427c8007021e167412a828900a2068c00b802f23ba4a2c11085b306720f240d98285248a07b432b889302ae05c41349097214a0de49ce8e3b1982391200cc015001639bc56b8003002a002c737828904aa321c000863909f2006c0488019021e16740d1911b1c72005c01791dd210a4e74922921b03da22840ab865702e220f4721826906f2330200ac6a3000211940068015003e04c421484170006115c224800b014a01d424588b7112a4fd4031401f8832001c087803c802b000c0008059012201c400f8001001a02440388007000603442ce810f082e009c3518465001618e427c8067027e00442e181bd01ea226c44988991cfe38dc220880b214a20b42ee81190136489c1fd82010e6612c405c849509e900460058e5a801f024400c400d801639f2000c00d0582001c008800f0006435c0118429001a0b0400386a90002005404a801380163944723804d1ca5003e0078013004610649e6931711561314001805921e2431405d402380660032009c015082e003c01b800d0582001c3548001088611940018059006610a420c847900264c5c9a0848b096222dc45a8895115e4fd407d8db3007e15640d28da0801f06a4006c0032126000400a844308ca000c0068009000e37946248db5082e1a8c0be85811b1a122c45b889527ea031c6e4400d80020054232800b000601646bf8d75008e105c0118255001a10a407e8ef70026003c6b7400d8046005400584170006016402380011afe110c2328d7b005a35c40a2817d091635bc45a8109214a0034930402d801635ec00180230512095400a8417000235fc232911b005200bc6c38025a73a07940974023802a002c20b800300b2011c0008d7f088611946b9804d0b864fd46c0889b21a210a440588b91af604649df812f24fa09140a28d87005e49744938c9b250d004648881b08003000404a80210012001c001845700e218b420c8479019a004498b40018006424c0108009000e000c31c84f90002378400ec419003900060108009002a105c2218023116e22549fa8dc9116a42949ce800107e216cc04e800280471a8c00480071b6a312400184570c7213e49df93e30b0a379c0918d3080430084001828b037500860058d76802b00840048015012a008400480032126377a010c0d50016000c737828b1af100560038003212636e2005c087011a002c00190d7004201cc00180591bd62414010800300b2381c20b800b0512095463684670c7213e401491bb021e010488d8e311c4a005401d8039210a15fc35b82f5001e367415080228043022c043800b00e6000c86b81b70016000c86b863909f209541448ad700e2446c014810f002e0884016802506360084842914905420bd2010c44508ce3174637857f00410096005800321ae2b5c144825500523984207911b005a009428c8031015201ba018c4450d46119c00780211b250096351800b00063f9c6fe8e090afe0092016c0030016435c12a8ad722361a8c730840f005e119c31c84f9006201046318fe71c1a421401293490ae200b2020c4430016000c12a828900b22b5c88d91dd0b9216cc00b82211cc2103c16f814b005e119c31c84f908ae16740d1928b224e06cc19c82f523de1964903829102e214fc02580768063000c0058e61081e00bc233863909f23f9c62a8e011bfa42142ce9349005b47bc4538171030d00a6362852e8017022c005401381960102005c087002600a4001802d05161a8c005402d800601643518dc480531a5c039800300b2001c1458029008600ae00385a1079e11cc0189287124e000c145863909f2016413f807b0a5e0bec8bc8251054242341a5923b26ae05b48d784e3266d00a6001800705161a5c02c86a318da33ac001800704fe18e427c867e802700a40168013005601cc05f402d802600ac001828b1b6636e46e0802d1b7e01362218417009900b6001828b1b82000c22b828b1b72110c01680e7014a34c2015c007005601160878419007b46ec5c2803c807f374c6c584170ae6003a01ec25104b200f420c804f000618e427c80590c5a09fc93a82e90542011492890d5098a02040864031800e000c31c84f900b200c2015c003000e0a2c015805700b200fc7038dd91c4a38a4094804d994a2c5201fc003000e0a2c0158057009a47ec01f80531c1a4fd48bb807880a7000c003828b00ae) (ReplayFast.packedGroup 3 0x50002003400580090122001c001805901263d9a005c00b0002000c02c8e88801b008400680950012001c03e400d80420024000800300b203a2000c00d0012001c0008061000618e427c801d00020034004800701110036000809300020054006800f002204c40008015001e00347698011882e11240058003000e043c12a828915ae0144014802f23ba16cc142889321a2429445c939d277e3a742bf8ea2801f0004005800f000600340058e6f0512095400a8e9108ca398407e911b0052103c00d802f004a3a62006c0150d46000400684290022007c04880128023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38314 : (runProg 6 (evenMask 217) (s38314,get4 s38314 0) p38314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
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
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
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
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [4] 0 0 (by decide))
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
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h52 h66 h68 h85 h94 h98 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38314 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3314,(R Z7661 u104 104),(R u1 Z3 1)⟩,⟨Z894,Z4444,Z894,Z894⟩,⟨Z1791,Z5828,Z1791,Z1791⟩,⟨(R u52 Z2659 52),(R Z6995 u98 98),(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R Z352 u69 69),Z3595,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1127 85),Z4680,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2009 u104 104),(R (R Z6126 u30 30) u94 94),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2831,(R (R (R Z7120 u30 30) u94 94) u104 104),Z2831,Z2831⟩⟩,⟨⟨(R u68 Z602 68),Z3822,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1254,Z5181,Z1254,Z1254⟩,⟨(R u37 Z2285 37),Z6460,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2951 57),(R Z7257 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z749,Z4184,Z749,Z749⟩,⟨(R u85 Z1487 85),Z5494,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2450,Z6896,Z2450,Z2450⟩,⟨(R Z3208 u94 94),(R Z7448 u98 98),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3382,(R (R (R Z7697 u30 30) u94 94) u104 104),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z930 u66 66),Z4508,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u37 Z1879 37),Z5858,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2708 37),Z7022,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3644,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1176 85),Z4911,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2138 u44 44),Z6186,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u52 Z2864 52),Z7143,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z644,Z3866,Z644,Z644⟩,⟨(R Z1355 u94 94),Z5295,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2345,(R (R Z6512 u30 30) u94 94),Z2345,Z2345⟩,⟨Z2998,(R Z7312 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z770,Z4248,Z770,Z770⟩,⟨(R u91 Z1585 91),Z5573,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2480 108),Z6918,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3258,Z7488,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3446,(R (R Z7725 u30 30) u94 94),(R u65 Z126 65)⟩,⟨(R u91 Z982 91),Z4568,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1905,Z6044,Z1905,Z1905⟩,⟨Z2762,(R (R Z7057 u30 30) u94 94),Z2762,Z2762⟩⟩,⟨⟨Z497,Z3707,Z497,Z497⟩,⟨Z1201,Z5067,Z1201,Z1201⟩,⟨(R u108 Z2201 108),Z6313,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2889,Z7188,Z2889,Z2889⟩⟩,⟨⟨Z678,Z4060,Z678,Z678⟩,⟨(R u91 Z1388 91),Z5378,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2377,(R Z6562 u98 98),Z2377,Z2377⟩,⟨(R u57 Z3106 57),Z7364,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u8 Z788 8),Z4312,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R Z1632 u30 30),Z5739,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u52 Z2556 52),Z6941,(R u52 Z2556 52),(R u52 Z2556 52)⟩,⟨Z3275,(R Z7526 u98 98),Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z247,Z3540,(R Z7773 u104 104),Z247⟩,⟨(R u85 Z1073 85),Z4624,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1959 37),(R Z6072 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2795,(R Z7087 u104 104),Z2795,Z2795⟩⟩,⟨⟨(R u91 Z550 91),Z3756,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1228,Z5112,Z1228,Z1228⟩,⟨(R u108 Z2262 108),(R Z6362 u98 98),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2933 121),Z7229,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z710,Z4128,Z710,Z710⟩,⟨(R u27 Z1404 27),Z5412,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2418,Z6680,Z2418,Z2418⟩,⟨Z3172,Z7428,Z3172,Z3172⟩⟩,⟨⟨Z819,Z4380,Z819,Z819⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5775,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2641 u116 116),Z6973,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3298,(R (R Z7638 u30 30) u94 94),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3319,Z7675,(R u1 Z9 1)⟩,⟨Z904,Z4460,Z904,Z904⟩,⟨Z1814,Z5841,Z1814,Z1814⟩,⟨(R u52 Z2663 52),(R Z7000 u98 98),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u8 Z361 8),Z3615,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1134,Z4696,Z1134,Z1134⟩,⟨(R u8 Z2031 8),Z6134,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2850,(R (R Z7126 u30 30) u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3833,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5190,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2307 101),Z6474,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2955 57),Z7278,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z754,Z4200,Z754,Z754⟩,⟨(R u27 Z1554 27),Z5500,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2458 u44 44),Z6902,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3219,Z7455,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3390,(R (R Z7703 u30 30) u94 94),(R u1 Z43 1)⟩,⟨(R Z935 u66 66),Z4524,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u37 Z1888 37),Z5869,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u101 Z2732 101),Z7029,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z455,Z3661,Z455,Z455⟩,⟨Z1181,Z4988,Z1181,Z1181⟩,⟨(R u108 Z2155 108),Z6210,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2869,(R Z7151 u104 104),Z2869,Z2869⟩⟩,⟨⟨Z656,Z3875,Z656,Z656⟩,⟨(R u27 Z1363 27),Z5303,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2351,(R (R Z6528 u30 30) u94 94),Z2351,Z2351⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7333 u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z775,Z4264,Z775,Z775⟩,⟨(R u91 Z1592 91),Z5616,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2516 121),(R Z6924 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3263,Z7506,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3463,(R (R Z7733 u98 98) u104 104),(R u68 Z175 68)⟩,⟨(R u52 Z1004 52),Z4584,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u37 Z1909 37),Z6056,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2771,Z7070,Z2771,Z2771⟩⟩,⟨⟨(R Z506 u66 66),Z3716,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1206,Z5079,Z1206,Z1206⟩,⟨(R u108 Z2250 108),(R Z6320 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7193,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z686,Z4080,Z686,Z686⟩,⟨(R u91 Z1392 91),Z5384,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2381,Z6584,Z2381,Z2381⟩,⟨(R u121 Z3132 121),(R (R Z7400 u30 30) u94 94),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4332,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1649,Z5749,Z1649,Z1649⟩,⟨Z2585,Z6947,Z2585,Z2585⟩,⟨Z3279,Z7537,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z3566,Z7785,(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4640,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1969 37),Z6092,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2802,Z7093,Z2802,Z2802⟩⟩,⟨⟨Z560,Z3764,Z560,Z560⟩,⟨Z1234,Z5151,Z1234,Z1234⟩,⟨(R u108 Z2266 108),(R Z6370 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2937 121),Z7236,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z720 u94 94),Z4140,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u91 Z1424 91),Z5461,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2431,Z6708,Z2431,Z2431⟩,⟨(R Z3181 u30 30),Z7433,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z826,Z4396,Z826,Z826⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5780,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2646,Z6979,Z2646,Z2646⟩,⟨Z3302,(R Z7643 u98 98),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3339,Z7685,(R u1 Z16 1)⟩,⟨Z910,Z4476,Z910,Z910⟩,⟨Z1819,Z5847,Z1819,Z1819⟩,⟨(R u52 Z2667 52),Z7006,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u8 Z368 8),Z3620,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1148,Z4712,Z1148,Z1148⟩,⟨Z2086,Z6145,Z2086,Z2086⟩,⟨Z2856,(R Z7131 u98 98),Z2856,Z2856⟩⟩,⟨⟨(R u108 Z610 108),Z3854,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1321,Z5205,Z1321,Z1321⟩,⟨(R u101 Z2316 101),Z6488,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2975 121),(R (R Z7296 u30 30) u94 94),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z759,Z4216,Z759,Z759⟩,⟨(R u27 Z1564 27),Z5505,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2464,(R Z6907 u98 98),Z2464,Z2464⟩,⟨Z3234,(R Z7463 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3432,(R (R (R Z7709 u30 30) u94 94) u104 104),(R u1 Z101 1)⟩,⟨(R u27 Z954 27),Z4539,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1892 101),Z5946,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2740 101),Z7036,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z472,Z3668,Z472,Z472⟩,⟨(R u85 Z1186 85),Z5017,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2170,Z6293,Z2170,Z2170⟩,⟨Z2873,Z7164,Z2873,Z2873⟩⟩,⟨⟨(R Z668 u69 69),Z3881,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1378 91),Z5322,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2359,(R (R Z6532 u30 30) u94 94),Z2359,Z2359⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7344 u30 30) u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4280,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1606,Z5685,Z1606,Z1606⟩,⟨Z2537,Z6930,Z2537,Z2537⟩,⟨Z3267,(R (R (R Z7514 u30 30) u94 94) u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3489,(R (R Z7746 u98 98) u104 104),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u68 Z1021 68),Z4592,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1913 37),(R Z6062 u98 98),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2777,Z7076,Z2777,Z2777⟩⟩,⟨⟨(R Z511 u66 66),Z3724,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1212,Z5084,Z1212,Z1212⟩,⟨(R u108 Z2254 108),Z6338,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2915 57),Z7200,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z695 u30 30),Z4096,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u27 Z1396 27),Z5400,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2389,(R Z6612 u104 104),Z2389,Z2389⟩,⟨(R u121 Z3142 121),Z7406,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z804,Z4348,Z804,Z804⟩,⟨(R Z1653 u94 94),Z5755,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z6951 u104 104),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3283,Z7554,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3572,(R Z7810 u104 104),(R (R Z298 u66 66) u69 69)⟩,⟨Z1108,Z4656,Z1108,Z1108⟩,⟨(R u37 Z1973 37),Z6102,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2806,Z7109,Z2806,Z2806⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3800,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1242,Z5156,Z1242,Z1242⟩,⟨(R u108 Z2270 108),Z6400,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2943 121),(R (R Z7243 u30 30) u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z724,Z4156,Z724,Z724⟩,⟨(R u91 Z1428 91),Z5468,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2435,Z6886,Z2435,Z2435⟩,⟨Z3192,(R (R Z7438 u30 30) u94 94),Z3192,Z3192⟩⟩,⟨⟨Z830,Z4412,Z830,Z830⟩,⟨Z1735,Z5787,Z1735,Z1735⟩,⟨(R u52 Z2651 52),(R (R (R Z6984 u30 30) u94 94) u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3306,(R Z7649 u98 98),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,(R (R (R Z7692 u30 30) u94 94) u98 98),(R u65 Z27 65)⟩,⟨Z920,Z4492,Z920,Z920⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5852,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u52 Z2673 52),(R Z7011 u104 104),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z406,Z3637,Z406,Z406⟩,⟨(R Z1169 u21 21),Z4724,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2126,Z6158,Z2126,Z2126⟩,⟨(R u52 Z2860 52),(R Z7136 u98 98),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z639,Z3861,Z639,Z639⟩,⟨Z1331,Z5276,Z1331,Z1331⟩,⟨Z2329,(R (R (R Z6502 u30 30) u94 94) u104 104),Z2329,Z2329⟩,⟨(R u121 Z2979 121),Z7308,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z764,Z4236,Z764,Z764⟩,⟨(R u27 Z1571 27),Z5529,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2471,Z6912,Z2471,Z2471⟩,⟨Z3241,Z7476,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3439,(R (R Z7720 u30 30) u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z973 91),Z4552,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1898 101),Z6033,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2753,(R Z7043 u98 98),Z2753,Z2753⟩⟩,⟨⟨Z484,Z3691,Z484,Z484⟩,⟨(R u85 Z1190 85),Z5043,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2194 u44 44),(R (R Z6306 u30 30) u94 94),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u52 Z2877 52),Z7176,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z672,Z3885,Z672,Z672⟩,⟨(R u91 Z1382 91),Z5334,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2368,(R (R Z6540 u98 98) u104 104),Z2368,Z2368⟩,⟨(R u108 Z3094 108),(R (R Z7350 u30 30) u94 94),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z784,Z4296,Z784,Z784⟩,⟨(R Z1628 u30 30),Z5716,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u52 Z2552 52),(R Z6936 u98 98),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3271,(R (R Z7520 u30 30) u94 94),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3528,(R Z7760 u98 98),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u68 Z1032 68),Z4608,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1940 101),Z6066,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2790,Z7083,Z2790,Z2790⟩⟩,⟨⟨(R u27 Z531 27),Z3746,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u8 Z1218 8),Z5092,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2258 108),Z6345,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2929 57),Z7209,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z702,Z4112,Z702,Z702⟩,⟨(R u27 Z1400 27),Z5404,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2404,(R Z6624 u104 104),Z2404,Z2404⟩,⟨Z3158,(R (R Z7423 u30 30) u94 94),Z3158,Z3158⟩⟩,⟨⟨Z810,Z4364,Z810,Z810⟩,⟨Z1657,Z5768,Z1657,Z1657⟩,⟨(R u52 Z2597 52),Z6957,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3293,(R (R (R Z7633 u30 30) u94 94) u98 98),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3579,Z7840,(R (R Z347 u69 69) u72 72)⟩,⟨(R (R Z1117 u21 21) u30 30),Z4668,(R (R Z1117 u21 21) u30 30),(R (R Z1117 u21 21) u30 30)⟩,⟨(R u101 Z1997 101),Z6116,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2824,Z7115,Z2824,Z2824⟩⟩,⟨⟨(R u68 Z593 68),Z3816,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1250 u72 72),Z5175,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2274 108),(R (R Z6452 u30 30) u94 94),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z2947 57),(R (R Z7249 u98 98) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z739,Z4172,Z739,Z739⟩,⟨Z1447,Z5490,Z1447,Z1447⟩,⟨Z2443,(R Z6891 u98 98),Z2443,Z2443⟩,⟨Z3201,(R (R Z7443 u30 30) u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4428,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1773,Z5806,Z1773,Z1773⟩,⟨(R u52 Z2655 52),(R (R Z6990 u30 30) u94 94),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3310,Z7654,Z3310,Z3310⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3315,(R Z7664 u104 104),(R u1 Z5 1)⟩,⟨Z896,Z4448,Z896,Z896⟩,⟨Z1799,Z5829,Z1799,Z1799⟩,⟨(R u52 Z2660 52),(R Z6996 u98 98),(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R u8 Z355 8),Z3596,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u85 Z1128 85),Z4684,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u8 Z2020 8),(R (R Z6128 u30 30) u94 94),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2837,(R (R Z7122 u30 30) u94 94),Z2837,Z2837⟩⟩,⟨⟨Z603,Z3823,Z603,Z603⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5183,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2290 37),(R Z6462 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2952 57),(R Z7266 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z751,Z4188,Z751,Z751⟩,⟨(R u85 Z1493 85),Z5495,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2451,Z6898,Z2451,Z2451⟩,⟨(R Z3209 u94 94),(R Z7450 u98 98),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3384,(R (R Z7699 u30 30) u94 94),(R u1 Z40 1)⟩,⟨(R Z932 u66 66),Z4512,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u37 Z1880 37),Z5859,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2712 37),Z7024,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u65 Z437 65),Z3645,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1177 85),Z4960,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2140 u44 44),(R Z6194 u98 98),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u52 Z2865 52),Z7144,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z645,Z3868,Z645,Z645⟩,⟨(R Z1356 u94 94),Z5299,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2346,(R (R Z6522 u30 30) u94 94),Z2346,Z2346⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7314,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z772,Z4252,Z772,Z772⟩,⟨(R u91 Z1586 91),Z5577,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2485 u104 104),(R (R Z6921 u30 30) u94 94),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3259,(R (R Z7501 u30 30) u94 94),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3449,(R (R Z7726 u30 30) u94 94),(R u65 Z127 65)⟩,⟨Z985,Z4572,Z985,Z985⟩,⟨(R u37 Z1906 37),Z6046,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2764,(R Z7058 u98 98),Z2764,Z2764⟩⟩,⟨⟨Z498,Z3708,Z498,Z498⟩,⟨Z1202,Z5070,Z1202,Z1202⟩,⟨(R u108 Z2203 108),Z6314,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2894,Z7190,Z2894,Z2894⟩⟩,⟨⟨Z680,Z4068,Z680,Z680⟩,⟨(R u91 Z1389 91),Z5379,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2378,(R Z6564 u98 98),Z2378,Z2378⟩,⟨(R u57 Z3110 57),Z7365,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z789,Z4320,Z789,Z789⟩,⟨Z1640,Z5743,Z1640,Z1640⟩,⟨(R u52 Z2557 52),Z6943,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3276,(R Z7531 u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3550,(R Z7774 u104 104),(R u8 Z261 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4628,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1960 37),Z6080,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2797,Z7089,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z554 91),Z3758,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1229,Z5116,Z1229,Z1229⟩,⟨(R u108 Z2263 108),(R Z6364 u98 98),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2934 121),Z7232,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z712,Z4129,Z712,Z712⟩,⟨(R u91 Z1421 91),Z5414,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2427,Z6688,Z2427,Z2427⟩,⟨Z3175,Z7429,Z3175,Z3175⟩⟩,⟨⟨Z822,Z4384,Z822,Z822⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5776,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2642 u116 116),(R Z6974 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3299,(R (R Z7640 u30 30) u94 94),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3326,Z7676,(R u1 Z10 1)⟩,⟨Z906,Z4464,Z906,Z906⟩,⟨Z1815,Z5842,Z1815,Z1815⟩,⟨(R u52 Z2664 52),(R Z7001 u104 104),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨(R u8 Z362 8),Z3616,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1137,Z4700,Z1137,Z1137⟩,⟨Z2032,Z6136,Z2032,Z2032⟩,⟨Z2853,(R (R Z7127 u30 30) u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u108 Z607 108),Z3835,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5201,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2310 101),Z6476,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2956 57),Z7282,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z755,Z4204,Z755,Z755⟩,⟨(R u27 Z1558 27),Z5502,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2460 u44 44),Z6903,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3231,Z7458,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3394,(R (R Z7704 u30 30) u94 94),(R u1 Z44 1)⟩,⟨Z936,Z4528,Z936,Z936⟩,⟨(R u101 Z1889 101),Z5870,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2734 101),Z7030,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z459,Z3663,Z459,Z459⟩,⟨Z1182,Z5003,Z1182,Z1182⟩,⟨(R u108 Z2156 108),Z6212,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u52 Z2870 52),Z7158,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z660,Z3876,Z660,Z660⟩,⟨(R u27 Z1365 27),Z5304,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2353,(R (R Z6529 u30 30) u94 94),Z2353,Z2353⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7338,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z776,Z4268,Z776,Z776⟩,⟨(R u91 Z1596 91),Z5649,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2519 121),Z6926,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3264,Z7509,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3464,(R (R Z7742 u98 98) u104 104),(R u68 Z176 68)⟩,⟨(R Z1010 u4 4),Z4585,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u37 Z1910 37),(R (R Z6058 u30 30) u94 94),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2774,(R (R Z7071 u30 30) u94 94),Z2774,Z2774⟩⟩,⟨⟨(R Z507 u66 66),Z3718,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u8 Z1207 8),Z5081,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2251 108),Z6325,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z2909 u104 104),(R Z7194 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z689,Z4084,Z689,Z689⟩,⟨(R u91 Z1393 91),Z5390,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2382,Z6592,Z2382,Z2382⟩,⟨(R u121 Z3136 121),(R Z7401 u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4336,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1650,Z5750,Z1650,Z1650⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R Z6948 u30 30) u94 94),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3280,(R Z7541 u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3568,Z7788,(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4644,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1970 37),Z6094,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2803,Z7094,Z2803,Z2803⟩⟩,⟨⟨Z565,Z3793,Z565,Z565⟩,⟨Z1236,Z5152,Z1236,Z1236⟩,⟨(R u108 Z2267 108),(R Z6372 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2939 121),(R (R (R Z7238 u30 30) u94 94) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z721 u94 94),Z4144,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1425 91),Z5462,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2432,Z6710,Z2432,Z2432⟩,⟨(R Z3183 u30 30),(R (R (R Z7434 u30 30) u94 94) u98 98),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z827 u72 72),Z4400,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1726,Z5782,Z1726,Z1726⟩,⟨(R u52 Z2648 52),Z6980,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3303,(R (R Z7644 u98 98) u104 104),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3341,(R (R (R Z7688 u30 30) u94 94) u98 98),(R u1 Z18 1)⟩,⟨Z911,Z4480,Z911,Z911⟩,⟨(R u52 Z1821 52),Z5848,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2668 52),Z7007,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u8 Z369 8),Z3632,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1155,Z4716,Z1155,Z1155⟩,⟨Z2112,Z6146,Z2112,Z2112⟩,⟨Z2857,(R Z7132 u98 98),Z2857,Z2857⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3858,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1327,Z5207,Z1327,Z1327⟩,⟨(R u101 Z2317 101),(R (R (R Z6494 u30 30) u94 94) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2976 121),Z7298,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z760,Z4220,Z760,Z760⟩,⟨(R u27 Z1565 27),Z5506,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2465,Z6908,Z2465,Z2465⟩,⟨Z3236,(R Z7465 u104 104),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3433,(R (R (R Z7710 u30 30) u94 94) u104 104),(R u1 Z103 1)⟩,⟨(R u91 Z964 91),Z4540,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1894 101),Z6029,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7038,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z475,Z3670,Z475,Z475⟩,⟨(R u85 Z1187 85),Z5020,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2181,Z6296,Z2181,Z2181⟩,⟨Z2874,Z7165,Z2874,Z2874⟩⟩,⟨⟨(R Z669 u69 69),Z3882,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1379 91),Z5323,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2361,(R Z6534 u98 98),Z2361,Z2361⟩,⟨Z3052,(R (R (R Z7345 u30 30) u94 94) u104 104),Z3052,Z3052⟩⟩,⟨⟨Z780,Z4284,Z780,Z780⟩,⟨Z1624,Z5689,Z1624,Z1624⟩,⟨Z2541,Z6932,Z2541,Z2541⟩,⟨Z3268,(R (R Z7516 u30 30) u94 94),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3495,(R (R Z7747 u98 98) u104 104),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1026,Z4596,Z1026,Z1026⟩,⟨(R u37 Z1914 37),(R Z6063 u98 98),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2778,Z7077,Z2778,Z2778⟩⟩,⟨⟨Z512,Z3742,Z512,Z512⟩,⟨(R u8 Z1213 8),Z5085,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u108 Z2255 108),Z6340,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2917 57),Z7203,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z698,Z4100,Z698,Z698⟩,⟨(R u27 Z1397 27),Z5401,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2392,(R Z6618 u104 104),Z2392,Z2392⟩,⟨(R u121 Z3144 121),Z7408,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z806,Z4352,Z806,Z806⟩,⟨(R Z1654 u94 94),Z5757,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2592 u98 98),Z6953,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3284,Z7555,Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z300,Z3574,(R Z7815 u104 104),Z300⟩,⟨Z1111,Z4657,Z1111,Z1111⟩,⟨(R u37 Z1974 37),Z6110,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2811,(R Z7110 u104 104),Z2811,Z2811⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3810,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1245,Z5159,Z1245,Z1245⟩,⟨(R u108 Z2271 108),(R (R Z6449 u30 30) u94 94),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2944 121),(R (R Z7245 u30 30) u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z726,Z4160,Z726,Z726⟩,⟨(R u91 Z1429 91),Z5470,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2437,Z6887,Z2437,Z2437⟩,⟨Z3195,(R (R Z7439 u30 30) u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z859 65),Z4416,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1736,Z5788,Z1736,Z1736⟩,⟨(R u52 Z2652 52),(R (R Z6986 u30 30) u94 94),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3307,(R Z7650 u98 98),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3376,(R (R (R Z7694 u30 30) u94 94) u98 98),(R u65 Z31 65)⟩,⟨Z922,Z4496,Z922,Z922⟩,⟨(R u37 Z1873 37),Z5853,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2700,(R Z7013 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z411 1),Z3639,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1170 u21 21),Z4728,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2134,Z6162,Z2134,Z2134⟩,⟨Z2861,(R Z7137 u104 104),Z2861,Z2861⟩⟩,⟨⟨Z640,Z3862,Z640,Z640⟩,⟨Z1347,Z5292,Z1347,Z1347⟩,⟨Z2332,(R (R (R Z6503 u30 30) u94 94) u104 104),Z2332,Z2332⟩,⟨(R u121 Z2980 121),(R (R Z7309 u30 30) u94 94),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z765,Z4239,Z765,Z765⟩,⟨(R u27 Z1572 27),Z5535,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2473 108),Z6914,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3245,Z7480,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3441,(R (R Z7721 u30 30) u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z977 91),Z4556,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1899 101),Z6034,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2755,Z7044,Z2755,Z2755⟩⟩,⟨⟨Z486,Z3692,Z486,Z486⟩,⟨Z1193,Z5047,Z1193,Z1193⟩,⟨(R Z2195 u44 44),(R (R Z6308 u30 30) u94 94),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u52 Z2878 52),(R (R Z7177 u30 30) u94 94),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z673,Z3886,Z673,Z673⟩,⟨(R u91 Z1383 91),Z5366,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2371,(R Z6552 u98 98),Z2371,Z2371⟩,⟨(R u108 Z3097 108),(R (R Z7352 u30 30) u94 94),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u8 Z785 8),Z4300,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R Z1629 u30 30),Z5734,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u52 Z2553 52),Z6937,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3272,(R (R Z7521 u30 30) u94 94),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3530,(R Z7761 u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1037 u116 116),Z4612,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1941 101),Z6067,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2791,(R (R Z7084 u30 30) u94 94),Z2791,Z2791⟩⟩,⟨⟨(R u91 Z544 91),Z3750,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u8 Z1220 8),Z5097,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u108 Z2259 108),Z6356,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2930 121),Z7212,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z704,Z4116,Z704,Z704⟩,⟨(R u27 Z1401 27),Z5405,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2406,(R Z6628 u104 104),Z2406,Z2406⟩,⟨Z3160,(R Z7424 u98 98),Z3160,Z3160⟩⟩,⟨⟨Z813,Z4368,Z813,Z813⟩,⟨(R Z1658 u94 94),Z5770,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u52 Z2598 52),Z6958,(R u52 Z2598 52),(R u52 Z2598 52)⟩,⟨Z3294,(R (R Z7634 u30 30) u94 94),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3589,Z7846,(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1122 85),Z4672,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1998 101),Z6122,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2827,Z7116,Z2827,Z2827⟩⟩,⟨⟨(R u108 Z595 108),Z3817,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1251 u72 72),Z5178,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2275 108),(R Z6454 u98 98),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z2948 57),(R Z7251 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z745,Z4173,Z745,Z745⟩,⟨(R (R Z1468 u21 21) u30 30),Z5491,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2444,Z6892,Z2444,Z2444⟩,⟨Z3205,(R Z7444 u98 98),Z3205,Z3205⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4432,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1786,Z5813,Z1786,Z1786⟩,⟨(R u52 Z2656 52),(R (R Z6991 u30 30) u94 94),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3311,Z7655,Z3311,Z3311⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3316,(R Z7665 u104 104),(R u1 Z7 1)⟩,⟨Z898,Z4452,Z898,Z898⟩,⟨Z1811,Z5834,Z1811,Z1811⟩,⟨(R u52 Z2661 52),(R Z6998 u98 98),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u8 Z356 8),Z3613,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u85 Z1131 85),Z4688,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u8 Z2029 8),(R Z6130 u98 98),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2839,(R (R Z7123 u30 30) u94 94),Z2839,Z2839⟩⟩,⟨⟨(R u108 Z604 108),Z3824,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5184,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2291 37),(R Z6464 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2953 57),(R Z7267 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z752,Z4192,Z752,Z752⟩,⟨(R Z1496 u94 94),Z5497,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2455,Z6899,Z2455,Z2455⟩,⟨(R Z3210 u94 94),(R Z7451 u98 98),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3385,(R (R Z7700 u30 30) u94 94),(R u1 Z41 1)⟩,⟨(R Z933 u66 66),Z4516,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u37 Z1881 37),Z5863,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2714 37),Z7025,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3649,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1178 85),Z4961,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2141 u44 44),(R Z6202 u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u52 Z2866 52),(R Z7149 u104 104),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z647,Z3873,Z647,Z647⟩,⟨Z1357,Z5300,Z1357,Z1357⟩,⟨Z2348,(R (R Z6524 u30 30) u94 94),Z2348,Z2348⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7315,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z773,Z4256,Z773,Z773⟩,⟨(R u91 Z1590 91),Z5599,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2490 57),(R Z6922 u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3260,(R Z7502 u98 98),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3456,(R (R Z7731 u30 30) u94 94),(R u65 Z129 65)⟩,⟨Z989,Z4576,Z989,Z989⟩,⟨(R u37 Z1907 37),Z6048,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2766,Z7059,Z2766,Z2766⟩⟩,⟨⟨Z501,Z3713,Z501,Z501⟩,⟨Z1203,Z5074,Z1203,Z1203⟩,⟨(R u108 Z2205 108),Z6316,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z2900,(R (R Z7191 u30 30) u94 94),Z2900,Z2900⟩⟩,⟨⟨Z682,Z4072,Z682,Z682⟩,⟨(R u91 Z1390 91),Z5381,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2379,(R Z6570 u104 104),Z2379,Z2379⟩,⟨(R u57 Z3112 57),Z7386,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u8 Z791 8),Z4324,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1641,Z5747,Z1641,Z1641⟩,⟨Z2560,Z6944,Z2560,Z2560⟩,⟨Z3277,Z7533,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z272,Z3563,Z7782,Z272⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4632,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1961 37),Z6084,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2800,Z7090,Z2800,Z2800⟩⟩,⟨⟨(R u91 Z555 91),Z3762,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1231,Z5117,Z1231,Z1231⟩,⟨(R u108 Z2264 108),Z6366,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2935 121),Z7233,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z715,Z4132,Z715,Z715⟩,⟨(R u91 Z1422 91),Z5457,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2429,Z6702,Z2429,Z2429⟩,⟨Z3179,Z7431,Z3179,Z3179⟩⟩,⟨⟨(R Z824 u72 72),Z4388,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5778,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2644 u116 116),Z6976,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3300,(R (R Z7641 u30 30) u94 94),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3331,Z7679,(R u1 Z11 1)⟩,⟨Z907,Z4468,Z907,Z907⟩,⟨Z1817,Z5843,Z1817,Z1817⟩,⟨(R u52 Z2665 52),Z7003,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R u8 Z363 8),Z3618,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1140,Z4704,Z1140,Z1140⟩,⟨(R u57 Z2067 57),(R Z6138 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2854,(R Z7128 u98 98),Z2854,Z2854⟩⟩,⟨⟨(R u68 Z608 68),Z3837,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5202,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2311 101),Z6482,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2973 121),Z7292,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z757,Z4208,Z757,Z757⟩,⟨(R u27 Z1559 27),Z5503,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2461 u44 44),Z6905,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3232,Z7459,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,(R (R (R Z7706 u30 30) u94 94) u104 104),(R u1 Z45 1)⟩,⟨(R u27 Z941 27),Z4532,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1890 101),Z5871,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7034,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z462,Z3665,Z462,Z462⟩,⟨Z1183,Z5006,Z1183,Z1183⟩,⟨(R u108 Z2159 108),Z6246,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u52 Z2871 52),Z7161,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R Z665 u69 69),Z3879,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1372 27),Z5306,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2354,(R (R Z6530 u30 30) u94 94),Z2354,Z2354⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7340,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z777,Z4272,Z777,Z777⟩,⟨(R u91 Z1597 91),Z5671,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2523 121),Z6927,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3265,Z7510,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3465,(R (R Z7743 u98 98) u104 104),(R u68 Z177 68)⟩,⟨Z1016,Z4587,Z1016,Z1016⟩,⟨(R u37 Z1911 37),(R (R Z6060 u30 30) u94 94),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2775,(R Z7072 u98 98),Z2775,Z2775⟩⟩,⟨⟨(R Z509 u66 66),Z3719,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u8 Z1209 8),Z5082,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2252 108),Z6329,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7196,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R Z692 u30 30),Z4088,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1394,Z5397,Z1394,Z1394⟩,⟨Z2383,Z6596,Z2383,Z2383⟩,⟨(R u121 Z3137 121),Z7402,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z796,Z4340,Z796,Z796⟩,⟨Z1651,Z5751,Z1651,Z1651⟩,⟨(R Z2589 u116 116),(R Z6949 u98 98),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3281,(R Z7543 u104 104),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z3569,Z7789,(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨Z1095,Z4648,Z1095,Z1095⟩,⟨(R u37 Z1971 37),Z6096,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2804,(R (R Z7107 u30 30) u94 94),Z2804,Z2804⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3795,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1238,Z5153,Z1238,Z1238⟩,⟨(R u108 Z2268 108),Z6392,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2940 121),(R (R (R Z7240 u30 30) u94 94) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z722 u94 94),Z4148,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u91 Z1426 91),Z5463,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2433,Z6712,Z2433,Z2433⟩,⟨Z3186,(R (R Z7435 u30 30) u94 94),Z3186,Z3186⟩⟩,⟨⟨(R Z828 u72 72),Z4404,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1733,Z5783,Z1733,Z1733⟩,⟨(R u52 Z2649 52),(R (R (R Z6982 u30 30) u94 94) u98 98),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3304,(R Z7646 u98 98),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,(R (R (R (R Z7689 u30 30) u94 94) u98 98) u104 104),(R u65 Z25 65)⟩,⟨Z914,Z4484,Z914,Z914⟩,⟨(R u52 Z1824 52),Z5849,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2670 52),Z7008,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u8 Z373 8),Z3633,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1157,Z4717,Z1157,Z1157⟩,⟨Z2117,Z6147,Z2117,Z2117⟩,⟨Z2858,(R Z7134 u98 98),Z2858,Z2858⟩⟩,⟨⟨Z618,Z3859,Z618,Z618⟩,⟨(R Z1329 u30 30),Z5217,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u101 Z2320 101),(R (R (R Z6496 u30 30) u94 94) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2977 121),Z7304,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z761,Z4228,Z761,Z761⟩,⟨(R u27 Z1566 27),Z5507,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2467 108),(R Z6909 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3239,(R Z7466 u104 104),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3434,(R (R (R Z7711 u30 30) u94 94) u104 104),(R u1 Z104 1)⟩,⟨(R u91 Z967 91),Z4544,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1895 101),Z6030,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7039,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z478,Z3689,Z478,Z478⟩,⟨(R u85 Z1188 85),Z5037,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2188,Z6302,Z2188,Z2188⟩,⟨Z2875,Z7166,Z2875,Z2875⟩⟩,⟨⟨(R Z670 u69 69),Z3883,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1380 91),Z5324,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2365,(R Z6536 u98 98),Z2365,Z2365⟩,⟨(R Z3075 u44 44),(R (R Z7347 u30 30) u94 94),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u8 Z782 8),Z4288,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1626,Z5691,Z1626,Z1626⟩,⟨(R u52 Z2544 52),Z6934,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3269,(R (R Z7517 u30 30) u94 94),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3510,(R Z7754 u98 98),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u68 Z1027 68),Z4600,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1915 37),(R Z6064 u98 98),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2779,Z7080,Z2779,Z2779⟩⟩,⟨⟨(R u27 Z518 27),Z3743,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u8 Z1215 8),Z5086,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2256 108),Z6341,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2918 57),(R Z7205 u98 98),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z699,Z4104,Z699,Z699⟩,⟨(R u27 Z1398 27),Z5402,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2401,(R Z6620 u104 104),Z2401,Z2401⟩,⟨(R u121 Z3150 121),Z7409,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z807,Z4356,Z807,Z807⟩,⟨(R Z1655 u94 94),Z5760,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2593 u98 98) u116 116),Z6954,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3291,Z7558,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3575,(R Z7817 u104 104),(R u8 Z308 8)⟩,⟨Z1114,Z4660,Z1114,Z1114⟩,⟨(R u101 Z1995 101),Z6114,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2813,Z7112,Z2813,Z2813⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3811,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R Z1248 u72 72),Z5162,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2272 108),(R (R Z6450 u30 30) u94 94),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2945 121),(R (R Z7246 u30 30) u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z728,Z4164,Z728,Z728⟩,⟨(R u91 Z1430 91),Z5472,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2438,Z6889,Z2438,Z2438⟩,⟨Z3196,(R (R Z7441 u30 30) u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4420,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1737,Z5799,Z1737,Z1737⟩,⟨(R u52 Z2653 52),(R (R Z6987 u30 30) u94 94),(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3308,(R Z7651 u98 98),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3378,(R (R (R Z7695 u30 30) u94 94) u98 98),(R u65 Z32 65)⟩,⟨Z924,Z4500,Z924,Z924⟩,⟨(R u37 Z1875 37),Z5854,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u37 Z2703 37),(R Z7014 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u1 Z417 1),Z3641,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1173,Z4732,Z1173,Z1173⟩,⟨Z2135,Z6164,Z2135,Z2135⟩,⟨Z2862,Z7139,Z2862,Z2862⟩⟩,⟨⟨Z642,Z3863,Z642,Z642⟩,⟨Z1353,Z5293,Z1353,Z1353⟩,⟨Z2341,(R (R (R Z6504 u30 30) u94 94) u104 104),Z2341,Z2341⟩,⟨(R u121 Z2981 121),(R Z7310 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z766,Z4240,Z766,Z766⟩,⟨(R u91 Z1580 91),Z5550,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2474 108),Z6915,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3246,Z7481,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3443,(R (R Z7722 u30 30) u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z979 91),Z4560,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1901 101),Z6036,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2758,(R Z7045 u104 104),Z2758,Z2758⟩⟩,⟨⟨Z488,Z3694,Z488,Z488⟩,⟨Z1194,Z5053,Z1194,Z1194⟩,⟨(R u108 Z2198 108),(R Z6310 u98 98),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2879,(R Z7178 u98 98),Z2879,Z2879⟩⟩,⟨⟨Z675,Z4052,Z675,Z675⟩,⟨(R u91 Z1384 91),Z5376,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2374,(R Z6558 u98 98),Z2374,Z2374⟩,⟨(R Z3100 u116 116),(R (R Z7354 u98 98) u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u8 Z786 8),Z4304,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R Z1630 u30 30),Z5736,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u52 Z2554 52),(R Z6938 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3273,(R (R Z7523 u98 98) u104 104),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3538,(R Z7767 u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1070 85),Z4616,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1957 u98 98) u104 104),Z6068,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2792,(R Z7085 u98 98),Z2792,Z2792⟩⟩,⟨⟨(R u91 Z546 91),Z3752,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u8 Z1221 8),Z5105,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u108 Z2260 108),(R (R Z6358 u30 30) u94 94),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2931 121),(R (R Z7227 u30 30) u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z706,Z4120,Z706,Z706⟩,⟨(R u27 Z1402 27),Z5408,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2407,Z6656,Z2407,Z2407⟩,⟨Z3166,Z7425,Z3166,Z3166⟩⟩,⟨⟨Z815,Z4372,Z815,Z815⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5773,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2600 52),(R (R Z6971 u30 30) u94 94),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3295,(R (R (R Z7635 u30 30) u94 94) u104 104),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3591,Z7848,(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1124 85),Z4676,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1999 101),Z6124,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2829,(R (R (R Z7118 u30 30) u94 94) u98 98),Z2829,Z2829⟩⟩,⟨⟨(R u68 Z596 68),Z3820,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R Z1252 u72 72),Z5179,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2276,(R Z6456 u98 98),Z2276,Z2276⟩,⟨(R u57 Z2949 57),(R Z7254 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z747,Z4176,Z747,Z747⟩,⟨(R (R Z1469 u21 21) u30 30),Z5492,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2445,(R Z6893 u104 104),Z2445,Z2445⟩,⟨(R Z3206 u94 94),(R (R Z7445 u98 98) u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z883,Z4436,Z883,Z883⟩,⟨Z1787,Z5819,Z1787,Z1787⟩,⟨(R u52 Z2657 52),(R Z6992 u98 98),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3312,Z7657,Z3312,Z3312⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3317,Z7673,(R u1 Z8 1)⟩,⟨Z901,Z4456,Z901,Z901⟩,⟨Z1813,Z5839,Z1813,Z1813⟩,⟨(R u52 Z2662 52),(R Z6999 u98 98),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u8 Z357 8),Z3614,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1133,Z4692,Z1133,Z1133⟩,⟨(R u8 Z2030 8),(R Z6132 u98 98),(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2841,(R (R Z7125 u30 30) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u68 Z605 68),Z3830,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5187,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2304 101),Z6470,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2954 57),(R Z7269 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z753,Z4196,Z753,Z753⟩,⟨Z1553,Z5499,Z1553,Z1553⟩,⟨(R Z2457 u44 44),Z6900,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3211,(R Z7453 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3386,(R (R Z7702 u30 30) u94 94),(R u1 Z42 1)⟩,⟨(R Z934 u66 66),Z4520,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u37 Z1885 37),Z5865,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2729 101),Z7028,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3651,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1180,Z4980,Z1180,Z1180⟩,⟨(R u108 Z2144 108),(R Z6204 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2867,(R Z7150 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z650,Z3874,Z650,Z650⟩,⟨(R Z1358 u94 94),Z5302,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2350,(R (R Z6526 u30 30) u94 94),Z2350,Z2350⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7332 u30 30) u94 94),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z774,Z4260,Z774,Z774⟩,⟨(R u91 Z1591 91),Z5611,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2493 57),Z6923,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3262,Z7503,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3462,(R (R Z7732 u30 30) u94 94),(R u65 Z130 65)⟩,⟨(R u52 Z1002 52),Z4580,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1908 37),Z6054,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2768,Z7068,Z2768,Z2768⟩⟩,⟨⟨Z504,Z3715,Z504,Z504⟩,⟨(R u8 Z1204 8),Z5078,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2222,(R Z6318 u104 104),Z2222,Z2222⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7192 u98 98),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z684,Z4076,Z684,Z684⟩,⟨(R u91 Z1391 91),Z5383,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2380,(R Z6572 u104 104),Z2380,Z2380⟩,⟨(R u57 Z3118 57),Z7397,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u8 Z792 8),Z4328,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1642,Z5748,Z1642,Z1642⟩,⟨Z2574,Z6945,Z2574,Z2574⟩,⟨Z3278,Z7536,Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z293,Z3564,Z7784,Z293⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4636,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1962 37),Z6090,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2801,Z7092,Z2801,Z2801⟩⟩,⟨⟨(R u91 Z557 91),Z3763,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1232,Z5139,Z1232,Z1232⟩,⟨(R u108 Z2265 108),Z6368,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2936 121),Z7235,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z718 u94 94),Z4136,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u91 Z1423 91),Z5458,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2430,Z6704,Z2430,Z2430⟩,⟨(R Z3180 u30 30),Z7432,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R Z825 u72 72),Z4392,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5779,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2645 u116 116),Z6977,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3301,(R (R Z7642 u30 30) u94 94),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3337,Z7680,(R u1 Z15 1)⟩,⟨Z909,Z4472,Z909,Z909⟩,⟨Z1818,Z5845,Z1818,Z1818⟩,⟨(R u52 Z2666 52),Z7004,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨(R u8 Z367 8),Z3619,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R Z1147 u94 94),Z4708,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u57 Z2070 57),(R Z6140 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2855,(R (R Z7129 u98 98) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z3841,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1307,Z5203,Z1307,Z1307⟩,⟨(R u101 Z2313 101),Z6484,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2974 121),Z7293,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z758,Z4212,Z758,Z758⟩,⟨(R u27 Z1560 27),Z5504,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2462 108),(R (R Z6906 u30 30) u94 94),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3233,(R Z7462 u104 104),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z88,Z3420,(R (R (R Z7707 u30 30) u94 94) u104 104),Z88⟩,⟨(R u27 Z945 27),Z4536,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1891 101),Z5872,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2738 101),Z7035,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z471,Z3666,Z471,Z471⟩,⟨Z1184,Z5015,Z1184,Z1184⟩,⟨(R Z2168 u98 98),(R Z6256 u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u52 Z2872 52),Z7162,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R Z666 u69 69),Z3880,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1377 27),Z5309,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2355,(R (R Z6531 u30 30) u94 94),Z2355,Z2355⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7343 u30 30) u94 94) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z778,Z4276,Z778,Z778⟩,⟨(R u91 Z1598 91),Z5674,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2529 121),Z6929,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3266,(R (R (R Z7512 u30 30) u94 94) u98 98),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3488,(R (R Z7745 u98 98) u104 104),(R u68 Z187 68)⟩,⟨(R u68 Z1018 68),Z4588,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1912 37),(R Z6061 u98 98),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2776,(R Z7074 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R Z510 u66 66),Z3722,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u8 Z1211 8),Z5083,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u108 Z2253 108),Z6332,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7199,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R Z694 u30 30),Z4092,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u27 Z1395 27),Z5399,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2388,(R Z6606 u104 104),Z2388,Z2388⟩,⟨(R u121 Z3138 121),(R Z7403 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4344,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1652,Z5752,Z1652,Z1652⟩,⟨(R (R Z2590 u98 98) u116 116),Z6950,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3282,(R Z7544 u104 104),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3570,(R Z7803 u104 104),(R (R Z297 u69 69) u72 72)⟩,⟨Z1107,Z4652,Z1107,Z1107⟩,⟨(R u37 Z1972 37),Z6100,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2805,(R Z7108 u98 98),Z2805,Z2805⟩⟩,⟨⟨(R Z588 u44 44),Z3799,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1240,Z5154,Z1240,Z1240⟩,⟨(R u108 Z2269 108),Z6396,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2941 121),(R (R Z7242 u30 30) u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z723 u94 94),Z4152,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1427 91),Z5467,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2434,Z6884,Z2434,Z2434⟩,⟨Z3187,(R (R (R Z7436 u30 30) u94 94) u104 104),Z3187,Z3187⟩⟩,⟨⟨(R Z829 u72 72),Z4408,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1734,Z5785,Z1734,Z1734⟩,⟨(R u52 Z2650 52),(R (R Z6983 u30 30) u94 94),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3305,(R Z7647 u98 98),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,(R (R (R Z7691 u30 30) u94 94) u98 98),(R u65 Z26 65)⟩,⟨Z918,Z4488,Z918,Z918⟩,⟨(R u52 Z1830 52),Z5851,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2672 52),(R Z7010 u104 104),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3635,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨Z1158,Z4720,Z1158,Z1158⟩,⟨Z2122,Z6148,Z2122,Z2122⟩,⟨Z2859,(R Z7135 u98 98),Z2859,Z2859⟩⟩,⟨⟨Z621,Z3860,Z621,Z621⟩,⟨(R Z1330 u30 30),Z5256,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u101 Z2322 101),(R (R (R Z6501 u30 30) u94 94) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2978 121),Z7305,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z763,Z4232,Z763,Z763⟩,⟨(R u27 Z1570 27),Z5508,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 Z2468 108),Z6911,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3240,Z7474,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3437,(R (R Z7718 u30 30) u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z971 91),Z4548,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1896 101),Z6032,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7042 u30 30) u94 94),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z481,Z3690,Z481,Z481⟩,⟨(R u85 Z1189 85),Z5038,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2193 u44 44),Z6304,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u52 Z2876 52),Z7170,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z671,Z3884,Z671,Z671⟩,⟨(R u91 Z1381 91),Z5333,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2367,(R (R Z6538 u98 98) u104 104),Z2367,Z2367⟩,⟨(R u108 Z3090 108),(R (R Z7348 u30 30) u94 94),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z783,Z4292,Z783,Z783⟩,⟨(R Z1627 u30 30),Z5711,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2548,(R (R Z6935 u30 30) u94 94),Z2548,Z2548⟩,⟨Z3270,(R (R Z7519 u30 30) u94 94),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3512,(R Z7756 u98 98),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u68 Z1029 68),Z4604,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1939 101),Z6065,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2780,Z7081,Z2780,Z2780⟩⟩,⟨⟨(R u27 Z522 27),Z3745,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u8 Z1217 8),Z5087,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u108 Z2257 108),Z6344,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2924 57),(R Z7207 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z701,Z4108,Z701,Z701⟩,⟨(R u27 Z1399 27),Z5403,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2403,(R Z6621 u104 104),Z2403,Z2403⟩,⟨Z3155,Z7410,Z3155,Z3155⟩⟩,⟨⟨Z809,Z4360,Z809,Z809⟩,⟨(R Z1656 u94 94),Z5767,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2594,Z6956,Z2594,Z2594⟩,⟨Z3292,Z7564,Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z326,Z3578,Z7835,Z326⟩,⟨(R (R Z1116 u21 21) u30 30),Z4664,(R (R Z1116 u21 21) u30 30),(R (R Z1116 u21 21) u30 30)⟩,⟨(R u101 Z1996 101),Z6115,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2815,Z7113,Z2815,Z2815⟩⟩,⟨⟨Z592,Z3813,Z592,Z592⟩,⟨Z1249,Z5172,Z1249,Z1249⟩,⟨(R u108 Z2273 108),(R (R Z6451 u30 30) u94 94),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2946,(R (R Z7247 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z733,Z4168,Z733,Z733⟩,⟨Z1446,Z5479,Z1446,Z1446⟩,⟨Z2439,(R (R Z6890 u30 30) u94 94),Z2439,Z2439⟩,⟨Z3198,(R (R Z7442 u30 30) u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z866 65),Z4424,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1765,Z5803,Z1765,Z1765⟩,⟨(R u52 Z2654 52),(R (R Z6989 u30 30) u94 94),(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3309,(R Z7652 u104 104),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3380,(R (R (R Z7696 u30 30) u94 94) u98 98),(R u65 Z33 65)⟩,⟨Z927,Z4504,Z927,Z927⟩,⟨(R u37 Z1876 37),Z5857,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u37 Z2706 37),(R Z7015 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u1 Z424 1),Z3642,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 Z1175 85),Z4910,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2137,Z6168,Z2137,Z2137⟩,⟨Z2863,Z7140,Z2863,Z2863⟩⟩,⟨⟨Z643,Z3864,Z643,Z643⟩,⟨(R Z1354 u94 94),Z5294,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2342,(R (R Z6510 u30 30) u94 94),Z2342,Z2342⟩,⟨(R u121 Z2982 121),Z7311,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z768,Z4244,Z768,Z768⟩,⟨(R u91 Z1584 91),Z5568,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2477,Z6917,Z2477,Z2477⟩,⟨Z3247,Z7486,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3445,(R (R Z7724 u30 30) u94 94),(R u65 Z125 65)⟩,⟨(R u91 Z980 91),Z4564,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6042,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2760,Z7047,Z2760,Z2760⟩⟩,⟨⟨Z491,Z3697,Z491,Z491⟩,⟨Z1199,Z5057,Z1199,Z1199⟩,⟨(R u108 Z2200 108),(R Z6312 u98 98),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z2887,Z7179,Z2887,Z2887⟩⟩,⟨⟨Z676,Z4056,Z676,Z676⟩,⟨(R u91 Z1387 91),Z5377,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2376,(R Z6560 u98 98),Z2376,Z2376⟩,⟨Z3105,(R Z7356 u98 98),Z3105,Z3105⟩⟩,⟨⟨Z787,Z4308,Z787,Z787⟩,⟨Z1631,Z5737,Z1631,Z1631⟩,⟨(R u52 Z2555 52),Z6940,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3274,(R Z7525 u98 98),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3539,(R Z7771 u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1072 85),Z4620,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1958,(R Z6070 u104 104),Z1958,Z1958⟩,⟨Z2794,Z7086,Z2794,Z2794⟩⟩,⟨⟨(R u91 Z548 91),Z3754,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1223,Z5109,Z1223,Z1223⟩,⟨(R u108 Z2261 108),(R (R Z6360 u30 30) u94 94),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2932 121),(R Z7228 u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z708,Z4124,Z708,Z708⟩,⟨(R u27 Z1403 27),Z5409,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2414,Z6664,Z2414,Z2414⟩,⟨Z3169,(R Z7426 u104 104),Z3169,Z3169⟩⟩,⟨⟨Z816,Z4376,Z816,Z816⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5774,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2604 52),(R Z6972 u98 98),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3297,(R (R Z7637 u30 30) u94 94),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3593,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1125 85),Z4677,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z2000 101),(R (R Z6125 u30 30) u94 94),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2830,(R (R Z7119 u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3821,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R Z1253 u72 72),Z5180,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z2278 37),Z6458,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2950 57),(R Z7255 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z748,Z4180,Z748,Z748⟩,⟨(R Z1470 u30 30),Z5493,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2449,Z6895,Z2449,Z2449⟩,⟨(R Z3207 u94 94),(R Z7447 u98 98),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z888,Z4440,Z888,Z888⟩,⟨Z1788,Z5820,Z1788,Z1788⟩,⟨(R u52 Z2658 52),(R (R Z6993 u98 98) u104 104),(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3313,Z7658,Z3313,Z3313⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38314 ok38314)
