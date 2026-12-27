import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s20655 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 878300894658461736) (lf 90117) (lf 90117)) (node (lf 1044936280432255140) (lf 9371810775139363586092) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 5302181903) (lf 8117234003248553295886) (lf 5302181903) (lf 5302181903)) (lf 8523833403)) (node (node (lf 1225005489071439884) (lf 1116999922454822970) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 11363464596172608667668) (lf 1144030867007455316) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 53332555767837) (lf 120957017227296) (lf 53332555767837) (lf 53332555767837)) (lf 141304359002361)) (node (node (lf 51131384569883) (lf 774706000279355420) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504365) (lf 1212436) (lf 33539064504365) (lf 33539064504365)) (lf 59930430971941) (lf 3506491)) (node (node (lf 1008911880453079192) (lf 1135032458745249820) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197744817) (lf 129757271130206) (lf 141300197744817) (lf 141300197744817)) (lf 69826438291503) (lf 3375485))) (node (node (node (lf 1597603) (lf 878300894926897196) (lf 1597603) (lf 1597603)) (node (lf 103915728511117) (lf 8486529189186280128556) (lf 103915728511117) (lf 103915728511117)) (node (lf 1744981) (lf 129751902421006) (lf 1744981) (lf 1744981)) (lf 114852675792889672658288700)) (node (node (lf 99516071190661) (lf 117661167542358) (lf 99516071190661) (lf 99516071190661)) (node (lf 516153) (lf 8412724220483030745172) (lf 516153) (lf 516153)) (node (lf 69825498701911) (lf 103365904662576) (lf 69825498701911) (lf 69825498701911)) (lf 141303956119745)) (node (node (lf 52229017165851) (lf 810742494416699420) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187765) (lf 127553684439066) (lf 106115557187765) (lf 106115557187765)) (lf 13208337187768711561254) (lf 3162439)) (node (node (lf 99517413499043) (lf 1144024267119116318) (lf 99517413499043) (lf 99517413499043)) (node (lf 1859779) (lf 8117234002149041668108) (lf 1859779) (lf 1859779)) (lf 17248919785) (lf 878304192119652376))) (node (node (node (lf 13355901063) (lf 1135014320024813612) (lf 13355901063) (lf 13355901063)) (node (lf 97318524477583) (lf 1144024268595511348) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609976631495) (lf 8117288049742616723476) (lf 122609976631495) (lf 122609976631495)) (lf 139104664527069)) (node (node (lf 14429708439) (lf 1117009268907638868) (lf 14429708439) (lf 14429708439)) (node (lf 4362543145) (lf 9372063007504822370404) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161129118) (lf 8707755018878469062716) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162395)) (node (node (lf 105014032031887) (lf 864790088797028380) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592315) (lf 120957285662756) (lf 4362592315) (lf 4362592315)) (lf 16712016103) (lf 3162463)) (node (node (lf 3154452519) (lf 8412553059507934543912) (lf 3154452519) (lf 3154452519)) (node (lf 15570903238) (lf 8781370831999322030092) (lf 15570903238) (lf 15570903238)) (lf 137455329886418) (lf 107214866432028))) (node (node (node (lf 3154370575) (lf 954870335466537012) (lf 3154370575) (lf 3154370575)) (node (lf 35737416605737) (lf 9371954898024021098554) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794139) (lf 127553684439066) (lf 1794139) (lf 1794139)) (lf 1153061709118423230)) (node (node (lf 85232590831888008332066826) (lf 1035953267949748324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638710399003) (lf 81373390077966) (lf 34638710399003) (lf 34638710399003)) (lf 794657) (lf 3506479)) (node (node (lf 6509830175) (lf 139651399532572) (lf 6509830175) (lf 6509830175)) (node (lf 17114325179) (lf 127555160834096) (lf 17114325179) (lf 17114325179)) (lf 16040943843) (lf 3162479)) (node (node (lf 89464347826477860678582308) (lf 9298185926231953539112) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1794243) (lf 8560136003903971360780) (lf 1794243) (lf 1794243)) (lf 16980549845) (lf 139651063988252)))) (node (node (node (node (lf 1138821) (lf 954870334661230632) (lf 1138821) (lf 1138821)) (node (lf 59926672416805) (lf 1035937877001551916) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714439) (lf 8117261024846317568014) (lf 16040714439) (lf 16040714439)) (lf 16980598971)) (node (node (lf 14161240211) (lf 1144021520219095098) (lf 14161240211) (lf 14161240211)) (node (lf 11363716799950764670996) (lf 1135030264822464608) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 12839366271999406669852) (lf 8117414157129253093408) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17249067257)) (node (node (lf 33537319477261) (lf 1026907583170199580) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860077) (lf 120956211920916) (lf 68723570860077) (lf 68723570860077)) (lf 107598678076773038304280612) (lf 3375425)) (node (node (lf 11208532131) (lf 1144050653250650140) (lf 11208532131) (lf 11208532131)) (node (lf 106115288670369) (lf 5460875833932270125068) (lf 106115288670369) (lf 106115288670369)) (lf 13503584176538181550126) (lf 3359103))) (node (node (node (lf 106501) (lf 109964250415148) (lf 106501) (lf 106501)) (node (lf 130304812884133) (lf 9372062976718496792620) (lf 130304812884133) (lf 130304812884133)) (node (lf 696341) (lf 9445579720543152078862) (lf 696341) (lf 696341)) (lf 141304224768237)) (node (node (lf 954846693886673028) (lf 126457260564582) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564857) (lf 9298185950421209350228) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424664186958) (lf 140749300564016) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3514795)) (node (node (lf 52228882915343) (lf 954857684640038940) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021045) (lf 1310752) (lf 139100906021045) (lf 139100906021045)) (lf 1044962122311188646) (lf 3260747)) (node (node (lf 99517145063557) (lf 9298167906335885885470) (lf 99517145063557) (lf 99517145063557)) (node (lf 178127595274244) (lf 6936669403027247153164) (lf 178127595274244) (lf 178127595274244)) (lf 140753462198504) (lf 1008913529116033048))) (node (node (node (lf 221195) (lf 878307492130979886) (lf 221195) (lf 221195)) (node (lf 131404458745999) (lf 8265096210403906191418) (lf 131404458745999) (lf 131404458745999)) (node (lf 122060220711062) (lf 122055723565076) (lf 122060220711062) (lf 122060220711062)) (lf 9445872513900345131228)) (node (node (lf 31338296188949) (lf 1026938372113596502) (lf 31338296188949) (lf 31338296188949)) (node (lf 8120639529) (lf 84671790792716) (lf 8120639529) (lf 8120639529)) (node (lf 6510338141) (lf 8707854098070271393852) (lf 6510338141) (lf 6510338141)) (lf 3490077)) (node (node (lf 7010483411371519295630) (lf 109963645501468) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228341807) (lf 140748495257636) (lf 4228341807) (lf 4228341807)) (lf 15638241449) (lf 3457381)) (node (node (lf 11745435815) (lf 1008916278968844328) (lf 11745435815) (lf 11745435815)) (node (lf 745551) (lf 8117306059743079727116) (lf 745551) (lf 745551)) (lf 8121131093) (lf 116557561364508))) (node (node (node (lf 927837190347636870) (lf 1116999922052169780) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 106114751783085) (lf 9371972912422530613306) (lf 106114751783085) (lf 106114751783085)) (node (lf 8255168603) (lf 8560136011600552755226) (lf 8255168603) (lf 8255168603)) (lf 70927023841401)) (node (node (lf 981886983952621706) (lf 1135032459752079460) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 105016045559963) (lf 1163278) (lf 105016045559963) (lf 105016045559963)) (lf 141302345474209) (lf 3473717)) (node (node (lf 6509830173) (lf 1135023662652096540) (lf 6509830173) (lf 6509830173)) (node (lf 1581121) (lf 120958896275516) (lf 1581121) (lf 1581121)) (lf 1639378441399517284) (lf 3359091)) (node (node (lf 97318121824421) (lf 9371981909726180720680) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925259) (lf 8191246158425383026700) (lf 1925259) (lf 1925259)) (lf 16443416757) (lf 878300893987373086)))) (node (node (node (node (lf 1138823) (lf 1026913083346157608) (lf 1138823) (lf 1138823)) (node (lf 59927477723173) (lf 9150539918246993887276) (lf 59927477723173) (lf 59927477723173)) (node (lf 16040714383) (lf 6936696425724523053070) (lf 16040714383) (lf 16040714383)) (lf 9372081034554964132026)) (node (node (lf 46731190542357) (lf 1008913531800387648) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996881045) (lf 1135032463845720164) (lf 103915996881045) (lf 103915996881045)) (node (lf 139103322218709) (lf 96768029491236) (lf 139103322218709) (lf 139103322218709)) (lf 17249050873)) (node (node (lf 51129237020685) (lf 837761893560287260) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311925) (lf 140747421515796) (lf 68723839311925) (lf 68723839311925)) (lf 1062977070778040484) (lf 3522881)) (node (node (lf 29140078370853) (lf 7822194193255813709854) (lf 29140078370853) (lf 29140078370853)) (node (lf 7121298999747529801888) (lf 6493893502061884063756) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16040714415) (lf 3539327))) (node (node (node (lf 10000375941) (lf 1008900883859898412) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693858444) (lf 1117002670428586030) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134155184283858) (lf 9445723835731228196878) (lf 134155184283858) (lf 134155184283858)) (lf 139105067180221)) (node (node (lf 5838675991) (lf 138551888470140) (lf 5838675991) (lf 5838675991)) (node (lf 1564823) (lf 9150612004428334268512) (lf 1564823) (lf 1564823)) (node (lf 123710025162911) (lf 130854501072956) (lf 123710025162911) (lf 123710025162911)) (lf 3260685)) (node (node (lf 88521357615247) (lf 1116987273641295900) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472877) (lf 120957017227296) (lf 139101174472877) (lf 139101174472877)) (lf 66527500755045) (lf 3244369)) (node (node (lf 125906229436549) (lf 8412490009113151242280) (lf 125906229436549) (lf 125906229436549)) (node (lf 1468229558850871302) (lf 6051252709085342334988) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 1007733) (lf 107212987154460))) (node (node (node (lf 1155085) (lf 1026916381881040942) (lf 1155085) (lf 1155085)) (node (lf 1071961176731410574) (lf 9298113878533520130106) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5839167513) (lf 8707854076080038838292) (lf 5839167513) (lf 5839167513)) (lf 2089087)) (node (node (lf 101715631349909) (lf 1026943869671735392) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416622745) (lf 96766418878476) (lf 12416622745) (lf 12416622745)) (node (lf 8657838175) (lf 8781641079862801956934) (lf 8657838175) (lf 8657838175)) (lf 3375401)) (node (node (lf 8191210140627843072142) (lf 1116994970222805020) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341871) (lf 1802332) (lf 8523341871) (lf 8523341871)) (lf 15638012073) (lf 3457383)) (node (node (lf 15503515811) (lf 1135017068535447592) (lf 15503515811) (lf 15503515811)) (node (lf 1695949) (lf 108861046964236) (lf 1695949) (lf 1695949)) (lf 8389566517) (lf 123158389325852))) (node (node (node (lf 3288457229) (lf 109964250529850) (lf 3288457229) (lf 3288457229)) (node (lf 12953460911) (lf 1026930679088971840) (lf 12953460911) (lf 12953460911)) (node (lf 16846135515) (lf 8707854079378573721626) (lf 16846135515) (lf 16846135515)) (lf 70927023808577)) (node (node (lf 18143888236557) (lf 1117019164512288870) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126004373065261210) (lf 120955809267726) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 6913040483) (lf 3408183)) (node (node (lf 6510092321) (lf 1144031961552699420) (lf 6510092321) (lf 6510092321)) (node (lf 96718788228421268288241712) (lf 122059079008326) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16980484331) (lf 3375481)) (node (node (lf 128104984289445) (lf 8412499018511429255212) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906480269) (lf 8191345237617185357836) (lf 15906480269) (lf 15906480269)) (lf 136905641238713) (lf 954870333990141982)))) (node (node (node (node (lf 1335435) (lf 1135014319756378152) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307602444) (lf 8412724198492798189612) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728595) (lf 8707601871202370748430) (lf 1728595) (lf 1728595)) (lf 70926889361469)) (node (node (lf 83418980732527781374738436) (lf 1116999922857476160) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098981675520925860) (lf 1144040762612105318) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1135030266232520908) (lf 129753378816036) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 17249050817)) (node (node (lf 85837127663781805736280084) (lf 1026913080728420380) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33538661785629) (lf 103364428267546) (lf 33538661785629) (lf 33538661785629)) (lf 1892455) (lf 3227973)) (node (node (lf 55528894341157) (lf 9150359766565317345310) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933327044768) (lf 5903624713299868942348) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 17248936173) (lf 878294296514854936))) (node (node (node (lf 4764852231) (lf 1035935128222482476) (lf 4764852231) (lf 4764852231)) (node (lf 26941189316623) (lf 7084387492795500675124) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098999269653364884) (lf 6493947549655459119124) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141304224719037)) (node (node (lf 10268893319) (lf 1008922874092453972) (lf 10268893319) (lf 10268893319)) (node (lf 4362543157) (lf 9150621013826612281444) (lf 4362543157) (lf 4362543157)) (node (lf 140202699579551) (lf 130855172161606) (lf 140202699579551) (lf 140202699579551)) (lf 3408145)) (node (node (lf 105014166282383) (lf 1026916379263352860) (lf 105014166282383) (lf 105014166282383)) (node (lf 1135012671898730668) (lf 140748226822176) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 1621353597059760168) (lf 3178845)) (node (node (lf 8412526037914533249156) (lf 8412499016312405999656) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 7305631306099873546252) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2007251) (lf 107213926793244))) (node (node (node (lf 112159649513604) (lf 1135014320159031342) (lf 112159649513604) (lf 112159649513604)) (node (lf 3288719405) (lf 8412724206189379584058) (lf 3288719405) (lf 3288719405)) (node (lf 8120967253) (lf 8560009910810986151962) (lf 8120967253) (lf 8120967253)) (lf 141304358887647)) (node (node (lf 101165338640532) (lf 1117015865977405536) (lf 101165338640532) (lf 101165338640532)) (node (lf 16711688377) (lf 122055186694156) (lf 16711688377) (lf 16711688377)) (node (lf 6510321697) (lf 8781713137456840015942) (lf 6510321697) (lf 6510321697)) (lf 3457325)) (node (node (lf 2214846493) (lf 125357748158492) (lf 2214846493) (lf 2214846493)) (node (lf 12953575583) (lf 1949806) (lf 12953575583) (lf 12953575583)) (lf 7449976939) (lf 3195245)) (node (node (lf 8486285992611741450374) (lf 8486511172588747358248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679499) (lf 8117360102938608271372) (lf 1679499) (lf 1679499)) (lf 16712114405) (lf 138546786828299))) (node (node (node (lf 3288604685) (lf 1008908580441292858) (lf 3288604685) (lf 3288604685)) (node (lf 12953460905) (lf 1008922878186094676) (lf 12953460905) (lf 12953460905)) (node (lf 14967070875) (lf 6936714450018637217824) (lf 14967070875) (lf 14967070875)) (lf 70926889394241)) (node (node (lf 33537051025429) (lf 1144052856904466556) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222026805) (lf 140747018862606) (lf 35738222026805) (lf 35738222026805)) (lf 15504007331) (lf 3522871)) (node (node (lf 123708011454617) (lf 1135030259721961500) (lf 123708011454617) (lf 123708011454617)) (node (lf 96718788228420168508112928) (lf 127558113624156) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 139104127590573) (lf 3473785)) (node (node (lf 8560118009301034123428) (lf 7084387488397454164012) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 778319) (lf 8781695091172493295628) (lf 778319) (lf 778319)) (lf 136905574121656) (lf 1116999920575774750))))) (node (node (node (node (node (lf 155653) (lf 878307491728326696) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 954873083708735532) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 5903651735997144842254) (lf 7449862223) (lf 7449862223)) (lf 17114833147)) (node (node (lf 1812111379) (lf 1135009370007896122) (lf 1812111379) (lf 1812111379)) (node (lf 11363716799950966136868) (lf 1144031966519083094) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 68725987057693) (lf 127554087092256) (lf 68725987057693) (lf 68725987057693)) (lf 17249067261)) (node (node (lf 18143888187405) (lf 954849988058529820) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504349) (lf 96766955749396) (lf 33539064504349) (lf 33539064504349)) (lf 7047258149) (lf 3522875)) (node (node (lf 123158188531864) (lf 1144039658134208540) (lf 123158188531864) (lf 123158188531864)) (node (lf 141300197744801) (lf 130856782774366) (lf 141300197744801) (lf 141300197744801)) (lf 13503584176538450182222) (lf 3391869))) (node (node (node (lf 7158066364012550996100) (lf 837764098019508268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812916909) (lf 9150611975841031946284) (lf 130304812916909) (lf 130304812916909)) (node (lf 5704933397) (lf 8117360104038119899150) (lf 5704933397) (lf 5704933397)) (lf 114852675792889672121417788)) (node (node (lf 117108257235077) (lf 123158725681248) (lf 117108257235077) (lf 117108257235077)) (node (lf 466967) (lf 8486511196778003169364) (lf 466967) (lf 466967)) (node (lf 53332690001951) (lf 120958090969136) (lf 53332690001951) (lf 53332690001951)) (lf 17248821441)) (node (node (lf 18144022421519) (lf 837764092583575580) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187757) (lf 129752707727386) (lf 106115557187757) (lf 106115557187757)) (lf 128108608413863) (lf 3227975)) (node (node (lf 125906229436579) (lf 8265096195010743402526) (lf 125906229436579) (lf 125906229436579)) (node (lf 21744091220) (lf 5903651734897633214476) (lf 21744091220) (lf 21744091220)) (lf 15906709681) (lf 878307490654584856))) (node (node (node (lf 13356032135) (lf 1144008872681259052) (lf 13356032135) (lf 13356032135)) (node (lf 105015240155279) (lf 1035937877941076026) (lf 105015240155279) (lf 105015240155279)) (node (lf 122060220809414) (lf 90169885884436) (lf 122060220809414) (lf 122060220809414)) (lf 139104664527037)) (node (node (lf 7895918115861830975622) (lf 1135023663659057236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543129) (lf 9298276032309361573990) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918370892693662) (lf 8781541995173441486908) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3277083)) (node (node (lf 122606218076303) (lf 109963242799132) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592303) (lf 122056797306916) (lf 4362592303) (lf 4362592303)) (lf 15638257833) (lf 3277151)) (node (node (lf 6912548903) (lf 9150422822457658785832) (lf 6912548903) (lf 6912548903)) (node (lf 15570903238) (lf 90169349013516) (lf 15570903238) (lf 15570903238)) (lf 2007157) (lf 107215269134364))) (node (node (node (lf 81605370723245044522893318) (lf 1008913530995081268) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3288703017) (lf 8486529196882861523002) (lf 3288703017) (lf 3288703017)) (node (lf 6376104027) (lf 129752707727386) (lf 6376104027) (lf 6376104027)) (lf 1153061708313116862)) (node (node (lf 85232590957988797898440714) (lf 1035953271707844708) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 67624059232283) (lf 84671925010446) (lf 67624059232283) (lf 67624059232283)) (lf 141302345490653) (lf 3375413)) (node (node (lf 2214830105) (lf 1008922871206674460) (lf 2214830105) (lf 2214830105)) (node (lf 12819226783) (lf 129754184122416) (lf 12819226783) (lf 12819226783)) (lf 1941613) (lf 3285391)) (node (node (lf 10920940896786378440740) (lf 9371972902526925963304) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1925315) (lf 8781496932788888633356) (lf 1925315) (lf 1925315)) (lf 16980549813) (lf 878294296917508126)))) (node (node (node (node (lf 1204357) (lf 963877533915988008) (lf 1204357) (lf 1204357)) (node (lf 59927477755949) (lf 1117002670294368300) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893165199) (lf 9445426598155821203470) (lf 13893165199) (lf 13893165199)) (lf 17114816699)) (node (node (lf 945840594210685075) (lf 109964250579008) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 103916265447589) (lf 1144037464077221984) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839492374438441861148) (lf 8560136014899087638560) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17249067233)) (node (node (lf 51129505521677) (lf 1116979577059786780) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860061) (lf 122055723565076) (lf 68723570860061) (lf 68723570860061)) (lf 130307766132901) (lf 3408193)) (node (node (lf 15235063971) (lf 1144052852273938460) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695665) (lf 5682236762817187397644) (lf 141300197695665) (lf 141300197695665)) (lf 17114718439) (lf 3383707))) (node (node (node (lf 2483200005) (lf 954857688331354156) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 9372080991117006307372) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241820693) (lf 8117459183229922230286) (lf 6241820693) (lf 6241820693)) (lf 141304224768221)) (node (node (lf 954862087049461892) (lf 136352864755832) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515687) (lf 9298276022413756923988) (lf 1515687) (lf 1515687)) (node (lf 105784551419033653416149022) (lf 108864268189756) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3547567)) (node (node (lf 86440483642843358226989070) (lf 1008900880973791260) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 139100906021037) (lf 96767761055776) (lf 139100906021037) (lf 139100906021037)) (lf 1071984270166769830) (lf 3293515)) (node (node (lf 125906229469349) (lf 9298275992726942973982) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 8117261023746805940236) (lf 1630279) (lf 1630279)) (lf 1153052362330144944) (lf 1026904287253135384))) (node (node (node (lf 1155211) (lf 109964250431534) (lf 1155211) (lf 1155211)) (node (lf 855780697969049742) (lf 8412670162993851039802) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999917328870719638) (lf 130851816718356) (lf 999917328870719638) (lf 999917328870719638)) (lf 9445872513900345131196)) (node (node (lf 2214797333) (lf 1117010364661170262) (lf 2214797333) (lf 2214797333)) (node (lf 8120639513) (lf 87970325725196) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329693) (lf 8781641074365243818044) (lf 70925010329693) (lf 70925010329693)) (lf 3359007)) (node (node (lf 8191075032088930599054) (lf 954865381221548060) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228341791) (lf 1441840) (lf 4228341791) (lf 4228341791)) (lf 136904835899561) (lf 3539301)) (node (node (lf 11342766215) (lf 1026930677478359080) (lf 11342766215) (lf 11342766215)) (node (lf 876623) (lf 8707601870102859120652) (lf 876623) (lf 876623)) (lf 8121131061) (lf 116561319460892))) (node (node (node (lf 927837191354310794) (lf 1135014320561684532) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11879702701) (lf 9298194943326812946490) (lf 11879702701) (lf 11879702701)) (node (lf 6376087579) (lf 8707709964190497603610) (lf 6376087579) (lf 6376087579)) (lf 70927023841377)) (node (node (lf 981886983751221386) (lf 1135032463510175844) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 138001394393243) (lf 96766553096206) (lf 138001394393243) (lf 138001394393243)) (lf 140752589668572) (lf 3506485)) (node (node (lf 53330676293661) (lf 1144030862041055260) (lf 53330676293661) (lf 53330676293661)) (node (lf 70922862567473) (lf 122058407919676) (lf 70922862567473) (lf 70922862567473)) (lf 1639370194860933164) (lf 3391859)) (node (node (lf 128104447402149) (lf 9298275998224501112872) (lf 128104447402149) (lf 128104447402149)) (node (lf 8634058124478226382986) (lf 8707754992490189996044) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 2039929) (lf 837756401438113822)))) (node (node (node (node (lf 1204359) (lf 1026927928699289640) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 9298113870836938735660) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770998018190) (lf 90169483231246) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2072701)) (node (node (lf 46732801155093) (lf 1026926277485690944) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460757) (lf 1144039663100477540) (lf 134702859460757) (lf 134702859460757)) (node (lf 9298167940976811344076) (lf 103365099356196) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224751841)) (node (node (lf 51131384569877) (lf 109962437394460) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221912093) (lf 90170288537626) (lf 35738221912093) (lf 35738221912093)) (lf 1099005867797004452) (lf 3547567)) (node (node (lf 55528357437477) (lf 7895981169550786134046) (lf 55528357437477) (lf 55528357437477)) (node (lf 9445602264933595545776) (lf 6936615359831718608908) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 131407411994799) (lf 3309953))) (node (node (node (lf 11074117765) (lf 1008913530458210348) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877965025420) (lf 1144024268192858158) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 120960574963860) (lf 8707908115977032499214) (lf 120960574963860) (lf 120960574963860)) (lf 139105067049149)) (node (node (lf 5838725143) (lf 139651399639166) (lf 5838725143) (lf 5838725143)) (node (lf 1368215) (lf 9298185957018279116896) (lf 1368215) (lf 1368215)) (node (lf 123710025097375) (lf 140750105870396) (lf 123710025097375) (lf 123710025097375)) (lf 3293453)) (node (node (lf 105014166282395) (lf 1135001672419213340) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100905971885) (lf 122056528871456) (lf 139100905971885) (lf 139100905971885)) (lf 57731273498665) (lf 3260753)) (node (node (lf 6641602578041397330052) (lf 8486276985408123666472) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 87970325725196) (lf 127008023060679) (lf 127008023060679)) (lf 1666398940121808978) (lf 92368305192988))) (node (node (node (lf 3020136461) (lf 1026927929101942830) (lf 3020136461) (lf 3020136461)) (node (lf 1071961176664227982) (lf 9371900854828492554298) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120967255) (lf 87971265249306) (lf 8120967255) (lf 8120967255)) (lf 70927023726687)) (node (node (lf 828750302635278484) (lf 1026943873429831776) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622837) (lf 103363488743436) (lf 16711622837) (lf 16711622837)) (node (lf 6510338081) (lf 9445723866517553774662) (lf 6510338081) (lf 6510338081)) (lf 3424553)) (node (node (lf 8191210140077751713934) (lf 116561655005212) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 1818718) (lf 8523341855) (lf 8523341855)) (lf 136904835670185) (lf 3539303)) (node (node (lf 11745419399) (lf 1144024267790204968) (lf 11745419399) (lf 11745419399)) (node (lf 1679555) (lf 120955675049996) (lf 1679555) (lf 1679555)) (lf 7852564533) (lf 125353654517788))) (node (node (node (lf 122893) (lf 954865384912748602) (lf 122893) (lf 122893)) (node (lf 106114751766697) (lf 1117002671636545600) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832853147) (lf 8781641055673546145818) (lf 14832853147) (lf 14832853147)) (lf 70927023611969)) (node (node (lf 33537319477275) (lf 1135033563021803622) (lf 33537319477275) (lf 33537319477275)) (node (lf 137451571470490) (lf 122055320911886) (lf 137451571470490) (lf 137451571470490)) (lf 7181492323) (lf 3424567)) (node (node (lf 106113677910169) (lf 1026943867054456860) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268288241696) (lf 129755660517446) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16980484325) (lf 3408249)) (node (node (lf 128105521160357) (lf 9150368781461153497132) (lf 128105521160357) (lf 128105521160357)) (node (lf 129757137707148) (lf 8560280119092047478796) (lf 129757137707148) (lf 129757137707148)) (lf 140754200461544) (lf 963877533244899358)))) (node (node (node (node (lf 1597579) (lf 1144021519011135528) (lf 1597579) (lf 1597579)) (node (lf 103915728511141) (lf 9150593961442522431532) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839167571) (lf 96766553096206) (lf 5839167571) (lf 5839167571)) (lf 68726792364093)) (node (node (lf 83418980840616371454885892) (lf 1135014321366990912) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1098981675520925844) (lf 1135043458961997944) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1135028616763703500) (lf 8117360116132747804708) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 141304224555201)) (node (node (lf 85837127663781805736280076) (lf 1035920280117379100) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570810909) (lf 108861986488346) (lf 68723570810909) (lf 68723570810909)) (lf 61029942616163) (lf 3260741)) (node (node (lf 88255274414894044026257412) (lf 9371720695450234617886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9445602263833815416992) (lf 81373255860236) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16040960177) (lf 878296495538143256))) (node (node (node (lf 10134610055) (lf 1116987274916986924) (lf 10134610055) (lf 10134610055)) (node (lf 11142112670088899641358) (lf 900822192135553076) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 134155184283796) (lf 6936669407425293664276) (lf 134155184283796) (lf 134155184283796)) (lf 141304224653533)) (node (node (lf 14429659287) (lf 1008922877850550356) (lf 14429659287) (lf 14429659287)) (node (lf 3825639465) (lf 9298194966416557129828) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918371161194702) (lf 129757136912476) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3277077)) (node (node (lf 122606352326799) (lf 1116988373152940060) (lf 122606352326799) (lf 122606352326799)) (node (lf 1135011022429913260) (lf 1343524) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1621361843598295080) (lf 3195229)) (node (node (lf 8412526040113556504708) (lf 900822191330246696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489704943750) (lf 8117288045344570212364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056419) (lf 107214061027356))) (node (node (node (lf 918828891447050372) (lf 1144021519413788718) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416622121) (lf 8486511182484352008250) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510256153) (lf 6936714446720102334490) (lf 6510256153) (lf 6510256153)) (lf 140203773386943)) (node (node (lf 101165808427158) (lf 1135030260728823904) (lf 101165808427158) (lf 101165808427158)) (node (lf 12416524441) (lf 129751768203276) (lf 12416524441) (lf 12416524441)) (node (lf 8657838173) (lf 9445795924111591833670) (lf 8657838173) (lf 8657838173)) (lf 3359023)) (node (node (lf 35736342749213) (lf 126457259802652) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114341567) (lf 2097280) (lf 17114341567) (lf 17114341567)) (lf 8255299691) (lf 3244397)) (node (node (lf 1384489) (lf 9150593959243499175976) (lf 1384489) (lf 1384489)) (node (lf 1695939) (lf 8560081960708442816524) (lf 1695939) (lf 1695939)) (lf 16712114389) (lf 138547794247708))) (node (node (node (lf 270349) (lf 1008913531397734458) (lf 270349) (lf 270349)) (node (lf 864788446912544936) (lf 1026937276695609428) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16846119067) (lf 8707601881097975398432) (lf 16846119067) (lf 16846119067)) (lf 70926620958785)) (node (node (lf 51129237069845) (lf 8264898033328603856920) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026797) (lf 84672327663636) (lf 35738222026797) (lf 35738222026797)) (lf 1876069) (lf 3359035)) (node (node (lf 105563922088088) (lf 1144037459110920220) (lf 105563922088088) (lf 105563922088088)) (node (lf 106115691421873) (lf 129757136912476) (lf 106115691421873) (lf 106115691421873)) (lf 9298226494919463764140) (lf 3539321)) (node (node (lf 1044931881915957412) (lf 7822257251347178405932) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 909391) (lf 5682263785514463297550) (lf 909391) (lf 909391)) (lf 140754200363192) (lf 1144001176099864606))))) (node (node (node (node (node (lf 286739) (lf 109964250382376) (lf 286739) (lf 286739)) (node (lf 33538393350181) (lf 1008916279237279788) (lf 33538393350181) (lf 33538393350181)) (node (lf 6375989263) (lf 6493947546356924235790) (lf 6375989263) (lf 6375989263)) (lf 16980599019)) (node (node (lf 10403094675) (lf 1135014320964337722) (lf 10403094675) (lf 10403094675)) (node (lf 11363716799950966136852) (lf 1035951073020133472) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 68725718556701) (lf 8117360113933724549152) (lf 68725718556701) (lf 68725718556701)) (lf 141304359002337)) (node (node (lf 33537319477269) (lf 963857187447488540) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860085) (lf 103364025614356) (lf 68723570860085) (lf 68723570860085)) (lf 7852630117) (lf 3309885)) (node (node (lf 2617548835) (lf 1117019159478976540) (lf 2617548835) (lf 2617548835)) (node (lf 106115557105825) (lf 130857722298476) (lf 106115557105825) (lf 106115557105825)) (lf 13503516619794991923246) (lf 3416479))) (node (node (node (lf 1089541) (lf 878304193461829676) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 9371972904725949218860) (lf 130304007577741) (lf 130304007577741)) (node (lf 761941) (lf 7305757407988951777294) (lf 761941) (lf 761941)) (lf 114852565098911132447113276)) (node (node (lf 117110136316053) (lf 125357748478052) (lf 117110136316053) (lf 117110136316053)) (node (lf 319511) (lf 9150593983432754987092) (lf 319511) (lf 319511)) (node (lf 69825498701855) (lf 129754184122416) (lf 69825498701855) (lf 69825498701855)) (lf 9482770506747171569856)) (node (node (lf 17044242358287) (lf 864785690750451740) (lf 17044242358287) (lf 17044242358287)) (node (lf 139101174472891) (lf 130852219371546) (lf 139101174472891) (lf 139101174472891)) (lf 1071984270166999238) (lf 3162443)) (node (node (lf 99517413531813) (lf 9150539910550412492830) (lf 99517413531813) (lf 99517413531813)) (node (lf 21743960068) (lf 84671790792716) (lf 21743960068) (lf 21743960068)) (lf 17248919729) (lf 109964250251288))) (node (node (node (lf 106507) (lf 1144021519279570988) (lf 106507) (lf 106507)) (node (lf 131403519221903) (lf 1135017069743407162) (lf 131403519221903) (lf 131403519221903)) (node (lf 122060220809366) (lf 6493992585651732906004) (lf 122060220809366) (lf 122060220809366)) (lf 139104664395965)) (node (node (lf 1253401) (lf 1144030866671910996) (lf 1253401) (lf 1253401)) (node (lf 8120705081) (lf 78074720927756) (lf 8120705081) (lf 8120705081)) (node (lf 9371950412022486253726) (lf 9445624781828193304636) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326235)) (node (node (lf 122606218043535) (lf 1026919677798285340) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592287) (lf 129753378816036) (lf 4362592287) (lf 4362592287)) (lf 16712016101) (lf 3318163)) (node (node (lf 6912598055) (lf 9297996775047603634216) (lf 6912598055) (lf 6912598055)) (node (lf 15570903238) (lf 6493992581253686394892) (lf 15570903238) (lf 15570903238)) (lf 8389599349) (lf 13422911516))) (node (node (node (lf 783713206178758790) (lf 1026919680415924276) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362477613) (lf 9150611983537613340730) (lf 4362477613) (lf 4362477613)) (node (lf 6241869851) (lf 8117360110635189665818) (lf 6241869851) (lf 6241869851)) (lf 1148555359906676926)) (node (node (lf 837756402512576650) (lf 1117018061242564708) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1414197357364871227) (lf 87970459942926) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 123710025212065) (lf 3391797)) (node (node (lf 35736342732825) (lf 1026937269984591900) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325167) (lf 130853695766576) (lf 17114325167) (lf 17114325167)) (lf 68726792478821) (lf 3309935)) (node (node (lf 10920940896786848227366) (lf 9150620980841263448104) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1925339) (lf 9445579719443640451084) (lf 1925339) (lf 1925339)) (lf 16443547861) (lf 878296495940796446)))) (node (node (node (node (lf 1335429) (lf 1008898684836642856) (lf 1335429) (lf 1335429)) (node (lf 59926672416781) (lf 1144024268058640428) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040845519) (lf 87970459942926) (lf 16040845519) (lf 16040845519)) (lf 16846250171)) (node (node (lf 1220629) (lf 954870336271843392) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 1035953272043389028) (lf 103916265447573) (lf 103916265447573)) (node (lf 12839492372788973043740) (lf 8117459193125526880288) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17249067201)) (node (node (lf 51131384602653) (lf 1134993975837704220) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738221977645) (lf 129752305074196) (lf 35738221977645) (lf 35738221977645)) (lf 1099008067021611234) (lf 3440961)) (node (node (lf 124255955353763) (lf 7822176178857304195102) (lf 124255955353763) (lf 124255955353763)) (node (lf 141300197695649) (lf 6051171644292049518604) (lf 141300197695649) (lf 141300197695649)) (lf 16040911023) (lf 3408255))) (node (node (node (lf 172037) (lf 954870334929666092) (lf 172037) (lf 172037)) (node (lf 130304812884109) (lf 8264979110216524578862) (lf 130304812884109) (lf 130304812884109)) (node (lf 7852433429) (lf 8191246159524894654478) (lf 7852433429) (lf 7852433429)) (lf 141304224768189)) (node (node (lf 1237015) (lf 136352865214584) (lf 1237015) (lf 1237015)) (node (lf 1515671) (lf 9372081013107238862932) (lf 1515671) (lf 1515671)) (node (lf 105785658228184424664121374) (lf 122058407919676) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3383707)) (node (node (lf 86441664369572614550765582) (lf 1026915279751708700) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115557138605) (lf 103364830920736) (lf 106115557138605) (lf 106115557138605)) (lf 1071983720075411622) (lf 3178833)) (node (node (lf 99517413499013) (lf 900814494748737576) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468229559387799623) (lf 8191048000041778364428) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 130857723297968) (lf 1116999920173121560))) (node (node (node (lf 1171595) (lf 954870335063883822) (lf 1171595) (lf 1171595)) (node (lf 1071961176731410598) (lf 8486457139288823463994) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6510272597) (lf 8117360107336654782484) (lf 6510272597) (lf 6510272597)) (lf 9445872513899808129212)) (node (node (lf 10330428900450345598996) (lf 1117010368419266646) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953526453) (lf 90169349013516) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051105) (lf 8191345269503022563398) (lf 53332690051105) (lf 53332690051105)) (lf 3490079)) (node (node (lf 8191210140627843104918) (lf 1008908577555300380) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341883) (lf 1540156) (lf 8523341883) (lf 8523341883)) (lf 16712016073) (lf 3359079)) (node (node (lf 15503532199) (lf 1035937876733116456) (lf 15503532199) (lf 15503532199)) (node (lf 876635) (lf 96766418878476) (lf 876635) (lf 876635)) (lf 8389566565) (lf 117660831105052))) (node (node (node (lf 7600842271574514024582) (lf 1144021519816441908) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 106114751783081) (lf 9298276008120105762874) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967087323) (lf 8781496940485470027802) (lf 14967087323) (lf 14967087323)) (lf 70927023841345)) (node (node (lf 8043618172539877081226) (lf 1144039659006836836) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466222637210) (lf 103363622961166) (lf 104466222637210) (lf 104466222637210)) (lf 140752589668512) (lf 3522869)) (node (node (lf 4362346521) (lf 1008923970718318620) (lf 4362346521) (lf 4362346521)) (node (lf 70922862567457) (lf 127555966140476) (lf 70922862567457) (lf 70922862567457)) (lf 1639378441399517228) (lf 3539315)) (node (node (lf 128104984289447) (lf 9372062974519473537064) (lf 128104984289447) (lf 128104984289447)) (node (lf 15906611405) (lf 8781541968785162420236) (lf 15906611405) (lf 15906611405)) (lf 8658034793) (lf 878307491057238046)))) (node (node (node (node (lf 1335431) (lf 1116985075893731368) (lf 1335431) (lf 1335431)) (node (lf 59927477723149) (lf 8265105209906579554348) (lf 59927477723149) (lf 59927477723149)) (node (lf 794703) (lf 6936714440123032567822) (lf 794703) (lf 794703)) (lf 70926889492573)) (node (node (lf 46732801187861) (lf 1026927930309902400) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 1117019164847833190) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008927827197329612) (lf 120957285662756) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 141304224751809)) (node (node (lf 51131384569869) (lf 954855485616750620) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311917) (lf 1261594) (lf 68723839311917) (lf 68723839311917)) (lf 1099008066820260004) (lf 3178821)) (node (node (lf 29139809902597) (lf 8264916051025648255006) (lf 29139809902597) (lf 29139809902597)) (node (lf 9445602264933595545760) (lf 7305550241306580729868) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 9372022478413690945710) (lf 107212584484888))) (node (node (node (lf 11074183301) (lf 1026915282369413164) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763625100) (lf 9298113871936450363438) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098999269653364884) (lf 5903651739295679725588) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141304224719085)) (node (node (lf 10268893331) (lf 139651400097918) (lf 10268893331) (lf 10268893331)) (node (lf 104465954029718) (lf 9298194964217533874272) (lf 104465954029718) (lf 104465954029718)) (node (lf 140202833862815) (lf 122059079008326) (lf 140202833862815) (lf 140202833862815)) (lf 3326221)) (node (node (lf 122606352326811) (lf 954858784151683100) (lf 122606352326811) (lf 122606352326811)) (node (lf 864795044787683500) (lf 129753110380576) (lf 864795044787683500) (lf 864795044787683500)) (lf 66527500754985) (lf 3293521)) (node (node (lf 8412526040113757855906) (lf 9150359772062875484200) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127007083520135) (lf 6493974566855176880140) (lf 127007083520135) (lf 127007083520135)) (lf 2056437) (lf 107213658325020))) (node (node (node (lf 9887652997285959254020) (lf 1035935128356700206) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1450033) (lf 8265105217603160948794) (lf 1450033) (lf 1450033)) (node (lf 6510272537) (lf 6936696432321592819738) (lf 6510272537) (lf 6510272537)) (lf 14093889002893577404478)) (node (node (lf 87971199107220) (lf 1035951072684589152) (lf 87971199107220) (lf 87971199107220)) (node (lf 12953526441) (lf 108861046964236) (lf 12953526441) (lf 12953526441)) (node (lf 794717) (lf 8707863110767084290118) (lf 794717) (lf 794717)) (lf 3457321)) (node (node (lf 1318945) (lf 117661166649372) (lf 1318945) (lf 1318945)) (node (lf 12953575611) (lf 1900648) (lf 12953575611) (lf 12953575611)) (lf 9150634525732254580904) (lf 3309929)) (node (node (lf 15503581351) (lf 8265096200508301541416) (lf 15503581351) (lf 15503581351)) (node (lf 1794253) (lf 127552744914956) (lf 1794253) (lf 1794253)) (lf 7852433461) (lf 136348770959388))) (node (node (node (lf 270351) (lf 954870335869190202) (lf 270351) (lf 270351)) (node (lf 11879686313) (lf 1144024269400817728) (lf 11879686313) (lf 11879686313)) (node (lf 14967070931) (lf 9445723842328297963546) (lf 14967070931) (lf 14967070931)) (lf 70926889590881)) (node (node (lf 51129505521691) (lf 1135043458626453624) (lf 51129505521691) (lf 51129505521691)) (node (lf 137451705688218) (lf 129751902421006) (lf 137451705688218) (lf 137451705688218)) (lf 15504023779) (lf 3473719)) (node (node (lf 123705863954585) (lf 1035951066443415580) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228421268288176160) (lf 130855172161606) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 15906676909) (lf 3424633)) (node (node (lf 128105521225897) (lf 6862999537914772619308) (lf 128105521225897) (lf 128105521225897)) (node (lf 1695823) (lf 8707854071681992327180) (lf 1695823) (lf 1695823)) (lf 1153058410180968632) (lf 1008913529518686238)))) (node (node (node (node (lf 1335443) (lf 878297596391964716) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 9298167914032467279916) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 103363622961166) (lf 14430150867) (lf 14430150867)) (lf 114852675792889672658419804)) (node (node (lf 99516071190675) (lf 1144021520621748288) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296204436) (lf 1144050658216755320) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1135030266232471756) (lf 8117414159328276348964) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 17249018081)) (node (node (lf 85837127663781805736230924) (lf 1116985074618007580) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570745373) (lf 120956614574106) (lf 68723570745373) (lf 68723570745373)) (lf 61029942616135) (lf 3293509)) (node (node (lf 88255274414894044227608580) (lf 7822257243650597011486) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1630403) (lf 6493920523659648335884) (lf 1630403) (lf 1630403)) (lf 16040927409) (lf 878297595049787416))) (node (node (node (lf 11208351879) (lf 1116999921515298860) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567662002214) (lf 1026930678283665460) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1761367) (lf 8117261028144852451348) (lf 1761367) (lf 1761367)) (lf 141304224653501)) (node (node (lf 10671546515) (lf 1026937272601968724) (lf 10671546515) (lf 10671546515)) (node (lf 3825639449) (lf 9371981942711529554020) (lf 3825639449) (lf 3825639449)) (node (lf 8265145767599913156766) (lf 8117459208518689669180) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3375385)) (node (node (lf 122608365609119) (lf 1135002771930857500) (lf 122608365609119) (lf 122608365609119)) (node (lf 1135012671898681516) (lf 96768029491236) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 15638257893) (lf 3277149)) (node (node (lf 8412526040113757855876) (lf 7822257249148155150376) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15570903238) (lf 8191075021639542636556) (lf 15570903238) (lf 15570903238)) (lf 2056403) (lf 107214463729692))) (node (node (node (lf 112161729912970) (lf 878307492533633076) (lf 112161729912970) (lf 112161729912970)) (node (lf 3288719401) (lf 9150593969139103825978) (lf 3288719401) (lf 3288719401)) (node (lf 8120868889) (lf 103364428267546) (lf 8120868889) (lf 8120868889)) (lf 1153061709118554334)) (node (node (lf 101165808427156) (lf 1135030264486920288) (lf 101165808427156) (lf 101165808427156)) (node (lf 16711622825) (lf 130851279847436) (lf 16711622825) (lf 16711622825)) (node (lf 6510321697) (lf 9445732885811436437596) (lf 6510321697) (lf 6510321697)) (lf 3408175)) (node (node (lf 35736342749209) (lf 136352864600092) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325103) (lf 108863462883376) (lf 12819325103) (lf 12819325103)) (lf 15906726115) (lf 3260781)) (node (node (lf 57727649128485) (lf 9298167911833444024360) (lf 57727649128485) (lf 57727649128485)) (node (lf 1794255) (lf 7305757406889440149516) (lf 1794255) (lf 1794255)) (lf 16712114357) (lf 138551552344092))) (node (node (node (lf 401421) (lf 1026922978950807610) (lf 401421) (lf 401421)) (node (lf 1482805) (lf 1117009269243183188) (lf 1482805) (lf 1482805)) (node (lf 1810525) (lf 103364830920736) (lf 1810525) (lf 1810525)) (lf 14167680482238421270592)) (node (node (lf 33537051025421) (lf 1144024266716463128) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026781) (lf 87970862596116) (lf 35738222026781) (lf 35738222026781)) (lf 7315693667) (lf 3391803)) (node (node (lf 123156108132504) (lf 1035953265466703900) (lf 123156108132504) (lf 123156108132504)) (node (lf 106115691421857) (lf 130856648556636) (lf 106115691421857) (lf 106115691421857)) (lf 1957999) (lf 3187075)) (node (node (lf 1044936279962468516) (lf 8264979109117012951084) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 647183) (lf 5903624714399380570126) (lf 647183) (lf 647183)) (lf 8523849851) (lf 1144021518340046878))))) (node (node (node (node (node (lf 1106053) (lf 954855489308098600) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 1026930677746794540) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 6936669404126758780942) (lf 14966972615) (lf 14966972615)) (lf 16980599003)) (node (node (lf 10403111059) (lf 1144016569262653498) (lf 10403111059) (lf 10403111059)) (node (lf 11363716797751741415444) (lf 1117015866312949856) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12839492374438441861204) (lf 7305757417884556427296) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304359002305)) (node (node (lf 51129505521685) (lf 1008893184392282140) (lf 51129505521685) (lf 51129505521685)) (node (lf 33539064438813) (lf 108861583835156) (lf 33539064438813) (lf 33539064438813)) (lf 7315693605) (lf 3350935)) (node (node (lf 6644080675) (lf 1135043453861691420) (lf 6644080675) (lf 6644080675)) (node (lf 141300197728417) (lf 140753327095916) (lf 141300197728417) (lf 141300197728417)) (lf 13503584176538449985582) (lf 3539325))) (node (node (node (lf 2483134469) (lf 878307491996762156) (lf 2483134469) (lf 2483134469)) (node (lf 103915460010125) (lf 9298276000423524368428) (lf 103915460010125) (lf 103915460010125)) (node (lf 6241820693) (lf 8117414147233648443406) (lf 6241820693) (lf 6241820693)) (lf 114852675792886373586534460)) (node (node (lf 810731505810817156) (lf 125357748936804) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1396149973103722518) (lf 9298167936022699835476) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 69825364418591) (lf 130853695766576) (lf 69825364418591) (lf 69825364418591)) (lf 3318163)) (node (node (lf 52228882915351) (lf 109962705862684) (lf 52228882915351) (lf 52228882915351)) (node (lf 103916399665325) (lf 140747824168986) (lf 103916399665325) (lf 103916399665325)) (lf 1071984270166999206) (lf 3195211)) (node (node (lf 125905692598437) (lf 9298113863140357341214) (lf 125905692598437) (lf 125905692598437)) (node (lf 21744091140) (lf 6493947545257412608012) (lf 21744091140) (lf 21744091140)) (lf 17248886961) (lf 954870333587488792))) (node (node (node (lf 122891) (lf 878300895061114926) (lf 122891) (lf 122891)) (node (lf 131403384938639) (lf 1144024268998164538) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211594469526) (lf 8117306064141126238228) (lf 118211594469526) (lf 118211594469526)) (lf 139104127525053)) (node (node (lf 18143619768341) (lf 1008923977362178134) (lf 18143619768341) (lf 18143619768341)) (node (lf 3825541145) (lf 81373255860236) (lf 3825541145) (lf 3825541145)) (node (lf 1843297) (lf 8560280145480326545468) (lf 1843297) (lf 1843297)) (lf 3391773)) (node (node (lf 122608365592719) (lf 864793387331960860) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523358271) (lf 130852890460196) (lf 8523358271) (lf 8523358271)) (lf 15638241481) (lf 3514795)) (node (node (lf 11342766243) (lf 954873083440300072) (lf 11342766243) (lf 11342766243)) (node (lf 1900745) (lf 6936714439023520940044) (lf 1900745) (lf 1900745)) (lf 8121131109) (lf 13423370268))) (node (node (node (lf 927828394254614662) (lf 1026927929504596020) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362477609) (lf 9298185936127558189114) (lf 4362477609) (lf 4362477609)) (node (lf 6376087635) (lf 8117414153830718210074) (lf 6376087635) (lf 6376087635)) (lf 2105473)) (node (node (lf 981871590588432522) (lf 1117018065000661092) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11585104751533025091610) (lf 90169483231246) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 141302345490593) (lf 3424565)) (node (node (lf 4362346525) (lf 1117009263874179100) (lf 4362346525) (lf 4362346525)) (node (lf 17114325151) (lf 108864268189756) (lf 17114325151) (lf 17114325151)) (lf 68726792429613) (lf 3482023)) (node (node (lf 10920940896786848227364) (lf 9298194933431208296488) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1794187) (lf 8117459182130410602508) (lf 1794187) (lf 1794187)) (lf 16443547829) (lf 878297595452440606)))) (node (node (node (node (lf 1597573) (lf 1008913530189774888) (lf 1597573) (lf 1597573)) (node (lf 33538124849165) (lf 8265096202707324796972) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966972559) (lf 6493974567954688507918) (lf 14966972559) (lf 14966972559)) (lf 16846119099)) (node (node (lf 29139004497941) (lf 963877535526600768) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 1117018065336205412) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839492374438441811996) (lf 8707755003485306273824) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304358772929)) (node (node (lf 33537050976269) (lf 1144001175226662940) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977629) (lf 130851816718356) (lf 35738221977629) (lf 35738221977629)) (lf 9003074085041039229092) (lf 3473729)) (node (node (lf 1351717) (lf 9150341752166807830558) (lf 1351717) (lf 1351717)) (node (lf 141300197630113) (lf 78074720927756) (lf 141300197630113) (lf 141300197630113)) (lf 17114718383) (lf 3441023))) (node (node (node (lf 303109) (lf 963877534184423468) (lf 303109) (lf 303109)) (node (lf 1062952877965025444) (lf 9150422825756193669166) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 134705007206549) (lf 8707754993589701623822) (lf 134705007206549) (lf 134705007206549)) (lf 139105067180253)) (node (node (lf 2080579607) (lf 138551888011388) (lf 2080579607) (lf 2080579607)) (node (lf 1564839) (lf 9298167937122211463254) (lf 1564839) (lf 1564839)) (node (lf 140202833862871) (lf 129754989428796) (lf 140202833862871) (lf 140202833862871)) (lf 3195149)) (node (node (lf 88521357615255) (lf 1035922479140667420) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472885) (lf 108862389141536) (lf 139101174472885) (lf 139101174472885)) (lf 1908841) (lf 3211601)) (node (node (lf 125906229502117) (lf 8264916056523206393896) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468220762757849094) (lf 8559982881516640485388) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 140753327947952) (lf 1144021517937393688))) (node (node (node (lf 1269899) (lf 1008913530592428078) (lf 1269899) (lf 1269899)) (node (lf 1071953480082833550) (lf 9150539925943575281722) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8120885333) (lf 8117414150532183326740) (lf 8120885333) (lf 8120885333)) (lf 9445872510601273245884)) (node (node (lf 88520954929301) (lf 1144031966183538774) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416622761) (lf 1146892) (lf 12416622761) (lf 12416622761)) (node (lf 794719) (lf 8707854103567829532742) (lf 794719) (lf 794719)) (lf 3309861)) (node (node (lf 8191210140627843104910) (lf 1026922976333217820) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228243487) (lf 1622086) (lf 4228243487) (lf 4228243487)) (lf 16712016041) (lf 3424615)) (node (node (lf 11745419427) (lf 1117002670025932840) (lf 11745419427) (lf 11745419427)) (node (lf 1486246157188972554) (lf 103363488743436) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 8389566549) (lf 123154631229468))) (node (node (node (lf 2214715405) (lf 878307492936286266) (lf 2214715405) (lf 2214715405)) (node (lf 11879702697) (lf 1008916280579457088) (lf 11879702697) (lf 11879702697)) (node (lf 14832853203) (lf 8191345245313766752282) (lf 14832853203) (lf 14832853203)) (lf 70927023808609)) (node (node (lf 18143888236565) (lf 1144039662764933220) (lf 18143888236565) (lf 18143888236565)) (node (lf 137451705696443) (lf 108861181181966) (lf 137451705696443) (lf 137451705696443)) (lf 140752589652128) (lf 3359031)) (node (node (lf 6509830169) (lf 1117010363385823260) (lf 6509830169) (lf 6509830169)) (node (lf 96716463925156082222497824) (lf 120959567364166) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1639378441399468076) (lf 3252619)) (node (node (lf 101716705222821) (lf 9372080988917983051816) (lf 101716705222821) (lf 101716705222821)) (node (lf 14832738445) (lf 9445624755439914237964) (lf 14832738445) (lf 14832738445)) (lf 13872528070710125199416) (lf 109964250300446)))) (node (node (node (node (lf 1597575) (lf 1116999921246863400) (lf 1597575) (lf 1597575)) (node (lf 11068316686594672459788) (lf 9371909854331165917228) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 22549364814) (lf 8560027918612425900046) (lf 22549364814) (lf 22549364814)) (lf 70926889492541)) (node (node (lf 83417800140907063963435012) (lf 1035935129564659776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 846777897163456660) (lf 1135033563357347942) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1135030266232520916) (lf 127554355527716) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 17249050849)) (node (node (lf 85835946946058649289785356) (lf 1008898681950502940) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311901) (lf 96767358402586) (lf 68723839311901) (lf 68723839311901)) (lf 1099008067021611172) (lf 3195205)) (node (node (lf 55528894308389) (lf 8412490003615593103390) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933595480224) (lf 5682263784414951669772) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16040960233) (lf 878288798956634136))) (node (node (node (lf 1105927) (lf 1026927928967725100) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 9150611976940543574062) (lf 1433647) (lf 1433647)) (node (lf 134154714497172) (lf 84672327663636) (lf 134154714497172) (lf 134154714497172)) (lf 141304224719069)) (node (node (lf 10671562903) (lf 963886881576763476) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 9298276029010826690656) (lf 1515577) (lf 1515577)) (node (lf 122609976598687) (lf 129755660517446) (lf 122609976598687) (lf 122609976598687)) (lf 3326223)) (node (node (lf 88521357582479) (lf 1008901980485435420) (lf 88521357582479) (lf 88521357582479)) (node (lf 1135012671898730676) (lf 130852622024736) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 66527500738601) (lf 3342673)) (node (node (lf 8412490009117514285188) (lf 900815594260381736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7896134315035445444742) (lf 6936696424625011425292) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2007267) (lf 94567328481308))) (node (node (node (lf 94567463469188) (lf 1116999921649516590) (lf 94567463469188) (lf 94567463469188)) (node (lf 26941189365801) (lf 9150548933142830039098) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120885273) (lf 8117288053041151606810) (lf 8120885273) (lf 8120885273)) (lf 14093889002893577273406)) (node (node (lf 828750302635278484) (lf 1117015862219309152) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526425) (lf 120955675049996) (lf 12953526425) (lf 12953526425)) (node (lf 8657838173) (lf 8781650087062056714310) (lf 8657838173) (lf 8657838173)) (lf 3522857)) (node (node (lf 18144022470681) (lf 123158724870172) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575599) (lf 1933420) (lf 12953575599) (lf 12953575599)) (lf 1925227) (lf 3178861)) (node (node (lf 15503515783) (lf 9298113868637915480104) (lf 15503515783) (lf 15503515783)) (node (lf 1925325) (lf 129751768203276) (lf 1925325) (lf 1925325)) (lf 16980582645) (lf 136352529055772))) (node (node (node (lf 401423) (lf 963877535123947578) (lf 401423) (lf 401423)) (node (lf 12953460909) (lf 9298167925027583557696) (lf 12953460909) (lf 12953460909)) (node (lf 16846151899) (lf 90170691190816) (lf 16846151899) (lf 16846151899)) (lf 70926889590849)) (node (node (lf 15944730714125) (lf 1144050657881211000) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 130851414065166) (lf 1548349) (lf 1548349)) (lf 15772475619) (lf 3506487)) (node (node (lf 123708011454623) (lf 1117015860944044060) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228421268019740704) (lf 122060555403356) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16980484269) (lf 3449251)) (node (node (lf 828759099802173604) (lf 7084360466799689891884) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 647239) (lf 8707908114877520871436) (lf 647239) (lf 647239)) (lf 140754200461496) (lf 1026907585788018718)))) (node (node (node (node (lf 1597587) (lf 810742500255236140) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 9371954890327439704108) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043744303020015894674) (lf 127552879132686) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 114852675792889672658419772)) (node (node (lf 117108257235091) (lf 116561655914580) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098981675319459988) (lf 1144052857240010876) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1826911) (lf 8707854084876131860516) (lf 1826911) (lf 1826911)) (lf 17249018049)) (node (node (lf 1302559) (lf 1134999473395925020) (lf 1302559) (lf 1302559)) (node (lf 95507501207548606221221916) (lf 122056126218266) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 13208364209916567371814) (lf 3342661)) (node (node (lf 99517145063587) (lf 8264979101420431556638) (lf 99517145063587) (lf 99517145063587)) (node (lf 1728707) (lf 6936642381429482881036) (lf 1728707) (lf 1728707)) (lf 17248936113) (lf 878300893584719896))) (node (node (node (lf 13355835527) (lf 1135001673426501676) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122137102) (lf 1135017069340753972) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6376054855) (lf 6936696429023057936404) (lf 6376054855) (lf 6376054855)) (lf 141304224522429)) (node (node (lf 10671546503) (lf 1117009265149542484) (lf 10671546503) (lf 10671546503)) (node (lf 8120639541) (lf 9298276031209849946212) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161194654) (lf 8191246184813662093372) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3490073)) (node (node (lf 87421577519247) (lf 837768490630152220) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564735) (lf 108862657576996) (lf 1564735) (lf 1564735)) (lf 136904835916005) (lf 3342685)) (node (node (lf 1368103) (lf 8264979106917989695528) (lf 1368103) (lf 1368103)) (node (lf 1646790) (lf 8560009903114404757516) (lf 1646790) (lf 1646790)) (lf 1859795) (lf 102263909990428))) (node (node (node (lf 1171471) (lf 109964250480692) (lf 1171471) (lf 1171471)) (node (lf 4362477615) (lf 9298167921729048674362) (lf 4362477615) (lf 4362477615)) (node (lf 8120967193) (lf 122056126218266) (lf 8120967193) (lf 8120967193)) (lf 1153061709118554302)) (node (node (lf 32437673631771) (lf 1144037463741677664) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622809) (lf 140746884644876) (lf 16711622809) (lf 16711622809)) (lf 1056865) (lf 3440943)) (node (node (lf 4362346527) (lf 138551887888412) (lf 4362346527) (lf 4362346527)) (node (lf 12819325087) (lf 120958090969136) (lf 12819325087) (lf 12819325087)) (lf 16846266603) (lf 3309933)) (node (node (lf 10920724719606218145828) (lf 9150611973642008690728) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1925327) (lf 8117414146134136815628) (lf 1925327) (lf 1925327)) (lf 16980549861) (lf 139647305891868))) (node (node (node (lf 401441) (lf 1116994971498381370) (lf 401441) (lf 401441)) (node (lf 33538661720085) (lf 1135023667752697940) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725987057749) (lf 108862389141536) (lf 68725987057749) (lf 68725987057749)) (lf 14167680482238152835136)) (node (node (lf 51129237069837) (lf 756691601501437980) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311931) (lf 90169885884436) (lf 68723839311931) (lf 68723839311931)) (lf 7315726437) (lf 3440955)) (node (node (lf 123158188531870) (lf 1117018059967332380) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115691323553) (lf 140752253354076) (lf 106115691323553) (lf 106115691323553)) (lf 69826438324327) (lf 3219847)) (node (node (lf 1044936280432255142) (lf 9150422824656682041388) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 7449731143) (lf 6936642382528994508814) (lf 7449731143) (lf 7449731143)) (lf 8389615675) (lf 878296496611885096))))))
set_option maxRecDepth 524288 in
private def p20655 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b321fac04b1a2d01e626c848880d701ac6608cab07f232fc03c8cbd0c2a33141fa84e717b911d639d872e87eb01ac1fd83f9197e33046558079197a18546ca8cc507fa30940268cc307ea2f7409d8bef00ce12fc23a8da28eb31d643bf872e80f301ac1fe8c2504aa01e45ca4bdd80fe321a5cac06b00fa2f723aac0b70ea91b060e4824c845f1b043be871480f30fbc025822e80d701e465583f507fa0fec1fc8b9517ce30b4035807f185501ae5f5804b0c2604ec0358067007a00ec646861b19b230bc66d4c8d827633446698c2f9b1a092427386590d4a060416f82b4985b333430d8cd49857323c30d8c8c972b0fe41fe8079009632ac309825507de36745f68c2d045f08bc6c94079995601e403e8b9497df04ec6c84beb8c2e18646674be9809a01aa5f3cc2f0c3630aa5cacbeb0c362f9a03cccab00f22e545f4861317db11b46c14b95972a2fa61fc8be8972b01e45ca807d17d52e561fe8bed00fa2e525f6ccab0c2e0fec1ea83f5027601f45f78d9117d9335e1fd83f919ad369600f83ea9b23139c6c8465b8cb6130265ac60905dd31fe1d085c097a30d94126407997a201e463f422f80ba00cc1174cab87fa2bbc65583f91b3a04ec65a4be980fa2fa26cec07f18fd1cee3bf873a995732ac6ce4da38076111a6d0c04d1b26001c033475d8eba34042454d9f88da130265bc46d0cb2138c2604cab9956082c65b4d9d87f60ff41e58b730ada1d743b1873d082a01f403f8b2f15de0fd41e4804d00ce01ac0098007007a00ec56a8b7516ce364c1248b6f056a121c245811308422c1c06880a89b3717843254d99810a193a6cbc08508f2039a6caccc50cb2330a6c9c3ef009a016229cc539074d1b0e3b186c29b231964260462d8c5a18e42e04d8f843609ea6c6c383071a0ad2359c6b30ad912f609d84bc9b17137c26784d519b9362609b813905691d7e3a2875e89870b6c06d44bf89860f7425f4d8787be0f9425e4c3586c230d2642c2dd03fd2ed65da80ff190936162de85b5086d360e272849898371c5c3974c0f809a359a411c54d1a251efe0308c1a8f6f208c3df83090f6d208e185831d10452e465c8804d181e012c0398bb49b031dfc3ac4d7f9a660a126bec2df19ed35ee1ad868d073135e606f82e68ff7013c02682ad055205223f5c341068e1fac37687fa9aef1c243c4c78b0f112e46025804d00ea01ec5c847178efe1c5a2a9c553087535d6060871f883a111a35ac6b50e0e1c7a6b9c7410efa1cb2388c7110e261e1a373c7770dcd35c604982848df71e2c37d4d6d8a8635b26b7c04f0652201a6b6c1cd0a5135ae385836e9acf0d5c6b34d698562034a6b3c1c904da092a6b2c54b0be9358e12c8bcc9ac30d942c781c904a5357e16e85d70a9e17d26aec54f0ed135062ef8d409ab70b541ad8279072535661a1836e99e70a9c67986d09aa7044c5d546ed86c2354a355c6ab0dd9355e301865c9a6f0234027804b1a6e013c025810301de041c5d54d55865e0b342f1829a8dab1d9c36a4d53809e354630582f49a9f2ecc5e980f5174935362bb864c9a971c343bac7770ee935260dc82349a8f024c57f4d458b1e093a69ac04f1a69350e36a87670ef134fe17e8d3e9a8315cc3254d3f81be3152697c6e50ee5053e03d8d2e8297052c158814e9a6f34dc0888d3d81f62e8a69dc5df0ae614342dd8648987730ec07f8c4e9a731aac3884d37809e012c5dd8c4101ee315a69ac35505d91d463b387508ed3177416985f48d5b1ab43b485b29a671c2c372c7850dc930d630586608ddf1ab437782a6966f1c34369c7770da51d363c5874c910f042c61a4843966e01ec56e47df809e1f7c3fd8843110e037c1838c5c9a63179c14e4d2f80e62b9235fc0ff01e23102354c6a90d7d34b630585c0903f207c0c9819110c9207e41a8197103d32960258c91992232941098bcc9a5717fc6764d29869217fc1724d23809a012c693807d1a45349e026804b15d634960398ad09a4701dc5624d2195b201cc5794d1f8c06197a687cacf04a32cec1098b56849f093c1578250902b1c6c35dc7630d75203620e84368c9f11cc073464d8c9e16d432648078c120bca28bc5d91a1d1446406881508b2201a21ac1d109f2149a1cdc5b50b7a10d206ec5110b6e145a06ac0dd055a03521cbc39b05520e5a68ec2dd0bb617e268dc5e50a191a3e347835b0cc1346606c8d15809634523aac2d7071705cc06d438187160e0415a45398e3a14e4353c6a70ea908ae025822b07e200cc02d475b8eb61c663b787189a2f0fbc68ac03100b1344e16c85fa91f723ec68589da847f08fc15386df0eee1bca1dcc39d077110ee16e85fa886710cc2dc843a9a2316d42de84308a57087402d4201839a14aa0fdc1fb05560802687c2dd0bf1343605284369a170b7c2fd4d0985be17e2683c04d00d134160ea84f50a4d340e16683948d631ac4680c7630e7933fe283802f074d33f601783a7033633ee38e86cf8e8a1b3a67cc6410b8133de2eb85f68e431df43904cf5854e1b8c679c78b0ddd1a161b386030d0933c63be86c08d671d7c3a286b299df11fc2e7862099db0d0417d82e48d0b12d4342866099d7073415a4ce986c2182c1784ce785b602ec06c4ce583aa14b2671c2b903320c3414141f5817611120f6c1f503da0ad2670c341068628ba66fc4f10a3d) (ReplayFast.packedGroup 6 0x29a70dc55907f61bda70cc46307f21c9a24ec6db0da1125e24b83d50939123e680848e9c2f11cc02c8499001637b60758ded01cd3856110805c8d671acc02a448d887e00e41d740e381c6026c182848c99ab186c246473f88ca3352362c73d09190e26362873e81a303441c481829c270e9439e84889c230aac06c4e0f87e23452669ccd301cd0a3614680a69b870fc46e14e0d838614cc0f14e0b836606dc2a287688cbb198c32e82a90b6a17da704c58d1c0f0754293468f8c0612bc3474e0588f203a259bc023039e0ad2303cb3706ed1816302860707d5380e2988cde9c032b1403e8aea9bff001c00a81ba8493092409c8be89bfb0fbc24a4dfb8c020b9a6b2c03f1ac919562fe86549ae3173c16183111ae12a5634183650b1e347a547c66d068e0dca546c5b50b7212bc22282b10cc1273e2c58662939b0d141b949cb951a273c4e6853113952a3654785370a6a2a32547ca950a662a3a6fcc6030cc137de236840d07d537d626484169be7136c20b451f8e9a147a6f8c6f70eae15b2295c0330a55361e1ef8d8709760d9c32f4def8daa1ba26e2cdc50efd37b61af8cb49bd7138c32c4de98062016a6f3c47301d5196620686589bcb04d43bf4de3842632ba6e0c3af1b82115404c4de1881e04ec0334737827605fa35bc6b70e6d377e37b872c9bbb18ec24947238e461cc26ecc77d007a37626edc13b0edd37663b782451b120e240f7827a9baf01cc5694dd3880e0ee20a8c47902a12fc60a18bf09b7b179c6e94725841215643928dbc828b051403347258ebe1c926eac40f00cd0ea601785070751374e0d7829899b333641d24dd18856356c66cc73d19b1373e15f85ee9b9b13fc0f94dcb893212542f086050b81048604181209b93182c6e3c3610cbd37161af80ea9ab700b46ad4dc3844a016a6e0c44d075d01e621280789b7b141c6de4dbf818211226dec5590ad536ee20186f69957019c6558d06902b0b4414d40cb8852032c40a83a49b33366402a4db9900a14dc4564147828a051c15a4cab86c632aa66cc4cd19b136de04280ea9b6b0fac075860d05dd36ce0d18022824304846d8c46b01c131be20880668f070ffc3c14141828231ba6d7c0eb028232d26d6c3610c160bba065c429019536ae02182b48197032c04c4da985a2036a6d3c3f1044a0172646c5dd1919368e05385e901510bc630482f09b3b13a424c477d88221df26ccc6b5074d365e05380a90bd20a6267cc3ed07d612642af8cf89b2b149c2df8444991b0b4c2fb4c2b803a06da320cc8d053518be098806c88df1904317846f185617026c8c1310efd360e1ae8cb49acb102c6834d5f8a060e9a6adc42b0749345e1b0860b0cc934366c4806717d200ec12182b499c7019c01d82b499b7107422246c38b46144a1e7c6c3079d3366231848899af0e943908714843b00cc10e80568cb3196425d4cd5810603ec07040bf817a02fc0114cd3826603ac1778cb50b7a33462da84370935333e1f7805c999b00c402b4cbf8e2a119437b4cb78b7a111a5cac3dd0c1e2fa412182ee8f27062401147918e061e423c5c42b0751143e27a850e8f0b00d465f40e388ca020c07147838a3a0ec23bfc08501cd1df61228d068eef033c06882b48edf09142088be88edb102c01f806c8ed7102c01f80668cb7103432d46bf81ee1afa3b3c5e91a1914ae025852a81c7012407140e180920382031c04700c5015602280548e8f103c5ca471387ee335a383c40d196d1c0e38987028daf1c4c36b46f38eee1bca362c7070d891ade38386b68e4f1dfc39346c98e8e1b223a4c7670e911b663b386d88ec31e143b547458f0a1e0a37ec7850df91b1e3c286c68db71e2c36d46cb8f161b2a3a0c7450f251c163a287048e471dbc39146f78efa1bda395c77d0ec11ca63be87408b671db42d943cf8e520f3a393c727079d1c9639583ce8def1c941e742a78dee0a9a37ac6f5054d1bce37982a68de31bc41534cc580b20f5407348238d3e208a661c2dd1ac933063468d5a8c9f013c32740e9809e03a2072c04f01c903ae02780ea81db013c07643bb873a0eea032c04d00c901b6026806c81cf013c073441f873e107a02ec04b00b9015e02580568fd7174c67143b7873a0eda033c04d00cd016e025805a80b3012c02c4069882201a23b1c6911abd152e1a287ea8a2f152c28b47438ec61d0a65fc2b501a20a3c053446f88e211ba5d1c04d174532f61e883dd092932ae12082b48ecb1d143b24c8f8ca6161a25ec40f08da139425e4c8d806a06da123c04b07de01620f9c3a70eb615aa0dec61b091506d60f982b4801b06f400681b480d3013401e824700d1321e16682d7014d31be09f82b488df11bc2e046f9854e1c4c37c4b95809a11e40a18b94985f30b45db8ba901ea2f7a616cc2d01e2042c6334c2d991203fc62a46af8efe1aba0d3c1a703f530ae1cf83ea984b3094080811317f5309660080f918112fc60278d9697df224444e866f11311cf639e87630e352e565ca80e697d72fac5f8810117592fae07e811518dd2e8e0988d9893df27ac4ee866f13dd0bc61af82f08ebb1d7408480f3021a2eaa3aec75d022a04045d1475d977603f462b43c987960f2430d875c80d70fdc035474f8eee1d3a5f3c17f02fa0b5c1c9475d8eba15b23b5c76b0b652f7600a81b6972b004c03346cd8e8e)) (q (ReplayFast.packedGroup 6 0x22f447481df05ee0c9c1b7887d0fa61c242ff80df0df60b9a0efcd0f02c6224c45e88e902be20441608267009608d40c788c310fa1bb469588ed10a219b40e083770e1a1b4c0ef48c382be013c17f88c318a922f60af804f1cce0ccc43e8d3f0fa509a60e68d0f02c6224c3fd87f702be152c40882c104ce012c00c800910ca06e4134823505ee0dbc38687090e161b9c37d8745117a23b457c82850b96174447288e905be393a57cc08d01a922f645e887d05ee37ec461c0df0fa522f617b86ed065623b447487d30ba217f433682850c4211f469b47fb839a1fec13480b701b509a6687816311261eac0b68b2882c72044027804b003200240268163031e06e419688c3046621f412a826910a207041a486bd0fee0d640a480ad016e1eac1638cf31c691af603088bd009a30320b1c04f00960134118823504d20cb4191837b10a2219443e87d303820d240b187f700c2056406f8c0282c70aec027804d029202b405b86ef0f561af40b1808f019922f60ac87d2914b012c5d945f1809601342f88bb100ea2e322f8c04d18ee01bc60941cd839a23946a4854d114907360e688d11a4617c422f87ab08a6232422c88bd017638cc2fc8865106a012c73788930fa60c34470c05315a517e643285cb057e09540aa82f7070a224c33d83790e1a1b9c1418285103e023467388108be3348c12a81cd11a2055402585f9046a0bdc1c288930be2239422f845308b20b1433d88a50f56232445e837901761074223870d1c660ecc3ba886511c2373c29a8275102117c66918385030635246918385112623441f383d905be169c67b85f70be223a42ed8679117a11fc5bf45f99a460734468801900122be44728e71037232342ee85a70bf139c60f88d49878e229257ccd230032002422f845308b21eac46488bd017638cc13a81b8839b073457c81770fa61fdc69182691a9221444618e7510f92be60e68155112639b4428834304be39c44088d2705822be433385a70d3a1a5c345837711ca23a4476870d0e1217142fe87750f1217bc32b8535114a23841e283b31192129c22b87f702ea1eaa57cc04b1cee2be40398ade95f3013457c4e77912620440258019001239dc47486770cda23944768c8d0dda06e419b82349cef399c43e87d303820b0412f834302aa0bf41b7870d0da639d43fb868511da19c40f288e50a5e175c2f94e75809e013403080df15c539c613a8d229cdb09ac6914d779aee195272ac07315d134ae0278e54839b20d46078d27039a343a676c5ff05cd150e1b28662839b39bc41a804b009a09bc42881cd02ea1fdc73687d2839b224c1a18c0f02aa1eac1618e710fee1f4c189836f0e121bec3c48e751cee23a40e688ed0dda34ac43e41cd8686013c33685fd0caa33b42be858110fa23841af82f5039a150c2dd85269cef1a5c3b184eb11ca124422e88bc9ceb127c25a84b111da232473a88e90ec6115c4724e758cda39ce2fe86569ce3047c0bd4e6f84f2343a736c05300c22e3a687c8350096006400481b71a1d39ae229845908be232445e87ab014a339a699c36f1a660a0a734c04b194a08c441a4d49809600640048273070a35221cdc39b0c91303e12c826504c621444498c0f1021399e027832b100d399631f84988c03180432b4e63859e179c0d5829c9cc3180425286569cbf17742fc46078582181c0f04e5d85a60a6a2fcc2d30bf1396e16985dd0531396617682f3055216d414c4e578b761432461c3211a6922e646188db090a22e272ac35d05d9394e2de865e9187394c24084831185394e3e4847f0fb539461ce839f18c5393e3408cf6998b04c4662805900260f44033467d86d6186433e46458c8a1702256c63f0959392e0198e4a9c9b0f8c2ca4e4b844e016a6d0c40f02763682724c2d1052d01b601f873500da1d941e685828f0700e43c1447588ea122a723c54701b939161228d649bbf377c20b4e43800e015a539c67314e52f760038bdc8b0f1d942c34015802a10d41dc4e4189ea149271fc0c5098e060271ec385030516261108056825f021c09780e6895b0e1c19e406d88161cd439687650e5212b4254811f087a01b41dd82370a32162271dc2bf050d38e61fd8d5b183637ca71bc07515e938d616381de9c670b4405280d89833070c290478583121e12290c4f10a410bae027847b05d630622f8c5db0be233dc2494e3187e208b402e40e188ca03d407044cd821a13340dec463037938b601483a48ae30fb41f285710935377630985689a0b14f46824dd382621daa6d5c13b0ed5369623684e31bb901060208daa9ad300fc20583b6872b0b5c1ca4c638176111a619c2b10552036a60ccda501d5305e6b48394974b15440fd4649892217843244a39896a0d9c33149f793ee305c27f8c1893ef140c2838c32924b111c6e9844492470b2c05786f286330c4c18c830714712486491830312420be4492430392460bf418189f693f3085471649f5974a08546314923924627d418789f89c5f084c6494e2d841e3262714c0a51c5108fe0e2823e816b02e405a80229c5718fc24b4e0189fe0e9a60acbc700e6305267dc6fb05c9067667d819c9a4b34947004e298bd20a72713c5fd0caa18843a2878c9c4b1aac2d94a4586360c0c5224d2580ee3492711c3f9099e105a710c02d0749373e2e58dce9c3f1bec3c04e1d806a) (ReplayFast.packedGroup 6 0x2d4270dcde116a501ae0358b3f044f089c02b448b8c3604042454001884a1354711872f0e2e0e8c1d280011c3137d61fc8df49a3f1a1c68f4e158262193a6ffc8e51ab537ee21d829b0bc6125a6f9c1c903f137c61ab83929bcb1a8c1cb4cd18416186c6684de39b662d2a6e8cd5b0856041c247c48f0e3536ee1e383b89b6701fc5944d89809236222b2c4c91665121e2ac856c87470f3438b873b074615942434daf873a0ef2070c1430ed5032e04180ef0195000e0018cf101c136262328e1a879f0f3c20b456f8e3a1d7c2b7448d862212326c1c5071a6d35be0178507041207ca6abc02f1abd352605b82b49a7f306c67f4d378ab207ca687ce231a1b306c60c4cc3881e050c66180ec99a315646f843cf9c361cb20dac1eb03690486024846b079e048262bc0491a1d22f628382090ad5221e3b588bd1ac91afe35f88870206044462b48878d7e221c61e4c2d836236ca615c00b18551d76028875d18591ac601480ff19a21ac402a414580760512668c46501fe122a665c29119570e1419e428f851e00346ff81e903de34d463f428f851e34341598c89807a32aa639c03f0ed604dc6554c6d98da03f408a8c7298db31b407f8cca8ae30fb42b8857a987f322408a8111187d3226644810f188132d607e810f15f532c61fd8c4b89be105a044c131174611cc32780e90026022469a82ef196a334235ac0291962312c087842900aa1ad41d24d35848604e40324d2f88ca118c58f422f9ab608bc39f4b7587f60fdc5ba4d2b870a0e3c6594d2787ee0fe45b84d2387f6105a68ec0851b5e1dfa687c46b0ded323e0f78c8e817b02f405b8e1c827f019c09f8caa99f7103c0a1806699c704c43278cc38026019a652c40f02762fa2649c00f004206ca647c28b00190f7e1e883df0af532062f3829898ff36246714c7d8eee05ea62ac735082d30be1f6864717d91cae395872c9853100c6474c198852388260ac0b719551c46148800c839b19b40e640cb805a032a18ccd570e210c0e18c83028fef0fec6f9448d857e1fda200c4010919303e10a8e2e8f1700b43c5480786b2201a261c2bf098530362998c189807172c71d4be589d238aa5d8c3ef1c290d361a68dfa849310441244b9187de392a139c32f04e51a4e3498d7c971b0b447144af981761c7a547c5d919851906320800c8957118c25548ed884a38b2474c5e70a190a363bb828c91cb306c20b48d1820e3742464c135118711e407348bd86c60932452c2df0bed224e28e8538884f109c244487d81ce0f7403346ad813a008a310c6ad0f021882432c39f18fd0486077812090a3176c2f94835896a198240fc4791bc9205620e84429023118c6dd480782e60e523fdc32b1b051fde2618d2f1b9d06f62648e1b0e7206f23c9c08501c9010e1ce80430f251f4e088810f16d11eae05d80d68e23198c61a835b067107362fe81cd151d1bb62ff86208d7b174c1424601809e012c2fcc75d185d17c6025804d0a972f7c0398c26887717a4052881487d3171c29b82a5859217ba144c34d1cc1057e0af89cc8463174414241cd8e22187a0b1c54f08750026691816307d20f6400c800904aa073440882890af606dc2d285a304620bdc32386430be6239416482a5112609ec54a88ed068e19c41b8870d0e121b9c3c4854b1ade21f4300849f09d6362c468454b8592219440f84c38b960a0a152c83500960e1419784ef103e1f4c468805302d22ec2118c009003206dc41a8811009e012c026880710fa08c4449827310ca207c1808c148463013c403887d001200640db88351022012c026836905f609ec1188a95182a23b440f86711cb62392144c163009e088c10f828911d216942d1859b04ee224c152823105fe0c4443e8e5910c90a96336867711da23942f985fb0b6a0aa432f42898aee058a139c2cd04a3178c14c42358d2a0b6467b423180960134614807317c9073613a816307d20f64027804b009a15ec41a827911260734403887d05f6077e5e78073183907361ec83e902c609e4449857b0ec62394162826f10a20d0c2d2859b03be073412a82f70c8e18c41b787090f121b2c36d823111a213ac24f8235027a1fdc030812d054a08ea11ac04f1a3e0bd4476887d0ce21802118c45308be23243d58e6b0bf1077e0e6816307d20f6413a857b106a169413c889303be191c64084ef09aa23420efc04f100e21f417d8c7c839b09e40ef889282c707340b18273112608c40af816d0fee1eac05b84c28463094411881cd02c608d413a8019001206ec63b4251839a058c13988931722097c42882351cda006400488350376303c6524231839a058c13988930096063c12882311cd2099441a425182c6094413a883484a3063c1284273846a00640048273106a06ec2f8825184a20a240258ada8513012c1098ace84e708d42a582f7009a359c4288865009609cc1988323046223a443e818f0bfe0d241448cfb0dc50a2647485d10fa60f9c1ec828305120afc69b88e50936153c68e454b809634d443e854b04e608ca2a5c86500960064004883503760c04134cc931bc62f3a11ac04d059e08d44498d6710a209a435e87f706b209e41c84269865a20d460782791a4d08d60258235106a069413a8230846b1f4c0ef80531149077e0b387d282c707344088d0f02c6224c13382c10ff61fdc2a5815f04d2))) (q (q (ReplayFast.packedGroup 6 0x3712143c5d5050d31ce0038246983b030460e4c71809e36d2036c40300d901e61f28dca80071364212846500f2384c0018738884f13542134c6b88da37f262bc4a3195930ee2088069049231fa610c58d1a0930762588cda813300b404c4c15841a315a609c60905e9304664680a6981f072463f824a97e3163c1b2865e979701c46264bbf840e083464f4b83885210945d046c184de1b0253bc6690cde29da136c26d05aa37c25b5c4ff0a062f2a2c9c26f1be513de2c981d509ed2d263918400968718ec6ce49478cbe0fb46d24941850a046436486ea927f074401146a18d4217da246c677091924860ae89cc86070a0c6f781e2850f0af40498286860324841818301127e0bec4a04301861a0c044a34b0b806a0a440dd4a2180e22b8a05cc0b70172019a4fccbdf173e03ec5d4451b80e6146a159c2b31c211c1e2f68be08cb311b432c8d750e0d26c6683836300cd25162058c72912700fc20583b89023191c24b425384a609ea2bcc7510dd1066e2bc8514805700ac0cd47f784fe141c4a2473b88f2330a395c5d10dd91c9e05482d1015513de27b85268e2701ec56a47119bde0a0a353c3ff1651133626a841687ff10d435380311b862d5c1ff80310b121c4426e84170e5e1cb439d8d89169a13345a98bf116291c461fa8b50886b01ec56742018402390421a81b68def00c42c446a78d4e2ca235ace190d631cbc6fa46a78d4e2c041ff86b116a11a9e353864507de01741128b568d4f19143538bb10d662cec1088b4c8d67185459d46b189ba37fa353c21d0c8919fe1688dfa8c8b1914567465d89ba33546ad464580f62ca2319c07b1669188616481e08c2f20840cb8836812f00ac082827f012d112605d8448833709fc0cd4145881e051230ac02f1b05181e5f080f3177d16a651089b10a6a288a0cecd570a0606722c3c0f718cd160e098817a8ad730ec07e8115187915a651e8959012a29ea222c4b1088914ee3198644845f303c1174539996a2c6407b8b048a0b141407e811518e1141663580ff199105460a880ea845f27e465741ef846e14140f4c1ef03d20ad204ccd5b0e36340435d842b045e020c244811f1c7e02621d3c3a7074a13ec21085708a3730741078c1289af01cc1478c2088d301ec0398c1088cf3054033428f80f60034594428b80f62ce209cc07315cd003609c859f001904e65ac828f027215640148dcd16a9085667183d1011100360068b5a82732d6472a800d0406084c10a828b1aca135c2338b55169a2d3c09c850488cf39541458d65194a1c4c00682030426085426b85590ac600a40228c9709fe0e9c5a1871d0e2a16a43af86a7102211a437b838f0ad2119c13d81db0a7214ec28d85c50c41135e695827b0b4e07c45a4428b9caa08dc147802905162d5427f83a70e3a1d945a7851d0b09132e1a38606851715640148dab0ed604c45aa84ff05150a3e00685a716b50036006828f1caa09146528d651a4e00340148b5516a6380460d873e851f199c2b185a8827313fc0ed88928077086c647400d8b3a003401d813909ae185472a8dab0ed6359409882451706132c3588b24827300ec14780290afa04e469b44d79c3632e2147c00d00760a042ce86150ade2d1a140c615090e1d7c39a87f68077003430a802909ae10941d28053091d00362ce800d005200ec1d3871d0e321d7c398856a8273156472a84fb1a1a07c41fd8281051e0efc329873f1aca1cd411b858680772d6472a803b001a13ec6868139077e1c4c1404505870a363a140c55909fa141427d81f1031e199c0148045051e194c39f84d10e5e1cd439686af1b021c5c39387650e8211a402a8487074a119c2c186170a3215542f58c8d0cba19fc52089d3058202547128280851f32c43978d810e2e121c60c861716161c445b541399caa00a4205876b1aca04e411b826b04820a3c63f8c8f0d6a15641fd86b30e7e1cac61446b396d61acc5854d0d83e23784652826b17b900ee2ce803a8ad7137c2b546639a1a32c201dc00d16b200a469b8507167500362ce8b591c562d440f882150406199c72a8029001a00ec3898663074e1c643988b530e7f134420b4663840608540f8800d1caa199c01d83bf09f62f7469a866316a6194c02989608077139401d400d8ab23954014840b1b56338c00684fb05170e9c39f8714801b102c0068c7305162d3201dcde1097a04ec236840f194a00ec22384c10486394a715c213167535ae3728d6a880b101437b4cbf997e356a2b4c5590ad138a628384ff192d15ae2b583cb082d38862128b408adf141c2b78cfe8d67185c08786b28e23086c3884e1d830602dc0bf4ccb8436332a70dc3f711db135447288ec8e7f2d4c39f8b1499ab306c691406b80d62d2a449c0291125156e215846319a9062e1d0818b004511a62ad84690ded16161fd85849bc701ec5954cc5859a0ad2035c07d00d5315e1038c98844f00cc11348879aca0754443487d90fa331239fc40318ad0e2624483890e7d16162ac85849b27356c39e84889a7f047c3b5487d800e002c098887c8913119421580fb091101ae6f1806b159d0e8e60d83a480d72d2c5ab806b000e00cc6f08b53167634fc711406b9c3600fc0358cc51b262c5426a84250092119420b872f07461c9a3acc759082d01ae1e583f71ade01aa6c9cd9316a1386e6c98e1b0002) (ReplayFast.packedGroup 6 0x68c23d827702a209e4297843b0a4e13d430084d909f7036c1c7875d138e13ec100475d8a5e0f641f384950bda34ec65987b7115d1366157835906b61f7c26c460183ae33142d4c37f1865149e293868d0ae316a430085710e0f244c29a895a8c03290c29a89ba8b5326b429a8a088ae314bc1838cb300a61c1a293c961148e0ed450644ef893613ba20fc41f0c2217021c0c1791b51022e23d800904e209dc0a88279011610ec5ee8019014206dc10e81890a02149c1c081790d4630cc1ca438184ee15c41c0845914950e06337838108b225921c0c2770702201c65980650f260c1c4f8899701be01846054571943229641da89728a4f29a451283b5130514061ad8cc489b302740c586ad073a14a20a8c27102a10f0e1ab81d51989054604580090a5e11ec21d82d1043a09dc26c85e702a227fc4a8805312a2293c28d850114ba12045e9415185a211ec004808b04ee13642f3829b013a0874297843b078620ec4988a1113e620f4616851b0a02286c24085110a4e00f42b88173029305440a4457192621e4c4cc80df00c23022293c5e7053624c4662851186b20dfc3c985f889f7166c28643c3801208741e183b512b90f0e23d8009011609dc26c85e7043a14bc27d85110785140628084968a3705e406d45119aca077c18489870a031a646a085731cad13ee004821d076913665328a23043a25fc1dac30711c1022e13c808a847b053c0fecbb300ea2e3a045c08b1b51042e08581fd172e04045d041fd81f2354a085c10f0ad5022e004837f09f60b4413b808b01b1031625f8cad1bae264c0298b92811702840db81891989006616880d880230a6c2dc808a801310ec1688e491902396c13980c5002200641ec83e70012126c0fe827902161804138837f03b21dda0fec43b04e603141ec83e709360b446408009053216e472d82790876042c30081790a2214dc46b88bf115611346ba88ca82171f5429b87b2818b0b4414c85b71c92027405082731cb63204297847b018a33141c0835906b60d5c072810b040607f411e85270b36015c134822f16d624b211ec20300ae0ed411e8a6312fa2ae455d8abd060e19a4659423d89b214d44e08919137227844f185ff060e07142c0823c89b3299456089df12fe28dc55f85ff060e16040e1823c876b244465983b50a6614c448e89c3131e014c06f8ba8876b0ed429b89e70cd227a21dac98513ca014c0c98bc683fb0b4429781fc82170b4429781fd1c9202741ac80e506fe0d5c16882990b6e02841398e5b190214bc21d810b0a52149c3b6839d014209dc2cd805709f21ab41da8a070a5e2dac50f806f13ed042e1bf852f04ee015c2d4877f02161364657850119862f1c0788c5a89b315c43ae84ef17be2edc26c851a821724c4298892e818b0b44724809d0142396c64082af13a20b940e880c5008214bc1e289ca818b392405082d11902396c04e843b08f609cc14c89d105ca074413b8057055e16d44a780c502161dfe47d85310a6e1dfa47dca2712620c2c4ff410b84ee042c0bc838f1966137c28dc9af0a6e286a085c2770a5e0e5435185a5092e32bc2808cc3193a2f1c0858932818b09c448882690b3603142d28394818b03140bc8173092e0e3c0328cb30cbe146c47d89ef0a6e14cc56148fb996614bc4b885ed11f619ac4f649718a66064c4b88c9c8a37146c4dac9850a66247228dc52f0a3524464da8309063a244429b8950936b26d4183891f0a6e261a4daca6b0a6627124a7c27104ee036c0bc8173071e01942d4894f125b24b418e830714cd253e2d4852f196609a42cd865f0a362b0455f866b1561146e28d870682a30544072492d9302253c184892c83a307444da49d184f20e7429783c11b72229a4e4c30904d1271e168839d00821ab24dbc485090622ea4dac1d70d5926ce30d8d3492e312142418aa2921f135c5f9477f923626cc18e89e68eab125c3aa877f0a6a25745188a9d14fa2a1c5058a9b09060d442c085cf121d1dfe54b895b150a2824241816900a62eea3aac77f12e2246c4d989e70eaa27624b8c9b71392244c4e889d3135a271c1a8858109021714487c31d1c4d1dfe4da891d13d6276c3aac31d00a605a45db447b8eaa363c1aa847b0efe0bb223dc3dd07c20f5423d490586aa0bba251c905094625b4253897a894712942518970920b241c48284a1121d367601e824100c9363e1688355053616d41774bcb979630026c1c07117fd360601e80649aeb0ecc2234cdb8c36044c2158968926724ac499847f12511b7616880d28d5b028435642e58396336a11ec34904b208f417286fd0db934de2c7824c9a6b0a3c5e74d0d976e01d45c94d05834a16c266dc1c70045026607d809899ab01dc5764cc98b6a16f468a84369987322c2808c78997312c46df45bb8b6a16ea2dfc5bf0b6e10c263dc0b718e312d40a64a1f89fe140c63d45bb8b76145227cc1d109f2063250bc197192d11ee17682ef010a11ec6384a15855e0aa40fb422d87e208b46f446239c3e0b9a246c537032e12322d8c2cf04a10de631185b10c4d0dd62a08e0885430de415083749337127c6c54993932628544ca84a7143d264e50b89930942266a50bc4a3094a285a65ac10b0206313a53bc67114ed2d0e1f68b428e570c143954921858624821ffc15507fd327e03e8de298d713946354c8f810a)) (q (ReplayFast.packedGroup 6 0x6942a881f881e7253407989788a470b44288cd8d01b51416383895c89f7242c030893a89b33924019c03300b112fe0bc8de4893b25dc4b98537122d107e02c8d2487e700cc02b418985a2146c0c44295852a12042418aa8852b2a842428ab283170a5404e80a10d5a062c1f083e31ca2107a0c4c1891b51004633f8e491c0a08bc008810b00b6068401183db07c213020c4ccc506b20584004847b031219fc72483f3006601641e883d517d203a4238c471093a12fc03b8c26897f01dc612449d9942313407c8c6488e311c403b8ca10226040461c4471984a2ffc07d8c0687e719fc0a780e501d2004c1ee862f021e0fcc08a81111b0632821f9cb9b02262f3a087cbd307e601c4650810f18990fce600810f184d0626662835902c2002423d82d10f26062414083f308d32c7456b80fd16d10fce68c83d117d20f9e5af83d980ee2bc2140c2811a320f445f482a302022c5c1c7c07715c50a8e66a8ca085030a0456980ff16310a0608a83e684e7275424289dc845f0f441ea84c083db2fac6564189887632f45f483f51a4905861ab8cc481e3092c637824c818b0d5c0e98cc480130314004838102c210ec168827704f20a041e380f10a8e125c5ee825082c3006400483d307b20b4435681610532062415a837f01b505860b08277050105861c0843b0bc6125c00480c501e303c41f9401185a20274008415182e61362004c00903d904961c787d481e70c244954009801209cc21d82d108f603cc13b85a70a3616742d182990b6a396c0a880db06fe197c092816112a2261c4e4893082c3058433a866f1315058665984590efd04964a68979139224aa045c7bb03821ed2004c43b08f60024079822f02a2022c4038c8d070204941ca82770546058449542a384ee063c151845908e10a8e498816198ba31842d189f4824b0e040458c8d01e61274092897708d210ec23d80f3011632341c08395100e1274092890b069625dc0b0818f00120954168827704e209e4498893b123a0c2403081c1130e08ec36f86e10da61b340f082a301b604b41bf849f094a37e44c4449d887611ec079808b191a0e041ca8807031e00244b3847192060d2c12a827104f224d448a81c100c2188424e823a88d3137c6594125887611ec079808b191a0e041ca880708b2241c1a5838f05a2006414a838b031e0274050800904aa036c1bf81e9198a245c0df81890592188401186d103a61b6c3778937024a08ea1cac94b12a211644a6438f8f9211643e7438b8f9639443e6844f089a1f5c35087d0845f11ec168822f07161e4a117c2d101ae0b4414d85e71c9211ec1bf817303d209dc1c740f381e607b61e380c4829f19fc08540f384ee053c062847b08760b440f685470b4e201c140838f045e12fc050809d01e605e41bf8497077e094402182b481e709dc140847b03da03142a385a7100e0e3c11785a304e210ec1ca835b0702125c65e85e30c962fa42de8471098207d426b846909f6264c5d680f3177913ee4fa80f3176512fe1688606871f1e4c0728c2b1c910a0610e805701423922117c5a7018a151c2ce85a303da09dc2fc810b06fe0284662838f045e12fc6598bdf195e2f8c1348280897f2b5c1f3c101159108be282822f18da0f9c08a80fd16390f9e659828116d10e3e0c481b683e30f4c1f0849483db09dc23d843b05a207c42d88e490a36028424b80570a2207b2085c10b071e15ac0888586871f042c4fc4151843a3454724414f84ee0f9c1ec804f0096013423d843b029e126c0a885f902f222e42a5414f85a210ec06283e707b2013c025851b092a17e41c7864d01e3168c1e340c5818a1f1406283e707b2012c23d843b04ee03c40bc838f092a12fc43c83b5106103c613b80c5009e012c026800908f60b4423480f102a2053c12844bf897e32cc26d85f0897f12fc27d810109be2dfa27dc04f009613545d544bf809e03f408a84df18e9031616880c501b5053e138859d043a12fc0a7821d097e359403d88430d4e2cba25fc1fd1aca10d45e086a7177101be6418bd500de307a062c2d1018a0a6410e817306fe09c45678e551b023312234c4691a1903162f387770032028413b8057052a09e4004847b097e03145f08cc709f6201c2d28d35195d13ee64b879318d203fc3ae40c5897e17742f3801904ee16d42dc827905a2169c2ce855501b632cc40380a100ae05e41bf8cc50cbe148c0e88d9d09be318c06287d0897f178c2ee85e70eee0064050827700ae02742da85b904f211ec16884fb0a22331429385f90eaa05e40b9838f0b3a1554291865f03a2318c25f8beb1336264c183887a8a4f1e4c07581730a4e13623aac5e30eee002423d82770eaa13ea3bbc43b0bc60b443bb477f9252252c18489688eef146c24b475d922625640c989268eab2de4590810116d9181e33f817901ad03c60788607175d03c60788c6902123162078c0fd01e2322a300c95312be11fc4ab45a99a8618822b8ce5517a900262978e5f0011149e1ee8c8889f7257c4a48309124d13661ac8148801314bc1e3800882a31edc41f8883060e1f6a045c38f1b5100261c08009043a11ec138827702a209e421d84d90ca2022c2b88667071e1a643aa408b8b52002421d852f0702022c27a82d10bce0a6c0d881a304ee054423d84fa89b30e04004808b0bce0874168829b0362) (q (ReplayFast.packedGroup 6 0xa5400840e580120cb4168827301ca015a139c12700120e1416880d9052232420ebc1cb024e00241968321065e0b4412a8da902f205cc06c80a105221e4c02b827303ae098c5d281d284e707441408273132a264422c8998850327f44fd845913fd0746499828103a22872140c4850906283a139cb1d01be24a449884591255074e13981d3090611fc48a427393ae2774240891e83af2efc0eb41eb870e036a0ebcbf504122f220e9c273122d07462408a12839f305464841cb870200241978e33092d049e09380091b520df4662412780120b44093838501b5049e004832f065a053c1ef832105a238c406c80a1013a072c0a8803d024d072e1ef80f31a49071e33a8263195105865d0807d1899049e1578126829f0f4c1f1857a824f013459b8d0681e700f403340e581420362008c98112ca11fc4b9400985a211ec0048161055e0e440bc81730022039406c843b092e07240e381cb05a2028404e879301e6049c140814f0046012c234414f87a634542344127824a0b943e587d108b21f5a079ce5b03d6397a072c16105a20024072401185a200240b0801101cb0abc021c69907250046168800902c20abc1c9869f05a200240b082af072205e421d849708f603cc072801114be1164536401180860b440048161055e0e4c1c8817302f211ec242812714ba220443f89c316be098c12e89ff145e1a340e981cf0d5a392414d844d035a16e452b801103e9049e02182d100120584157839102f211ec0938459137d049e24282d10012058415783930cce0e440b98179037e11ec093845910f621e45af826304ba27f45168dbd0d1a0f0c0e981cf14b2298452d86ad0a6e0fa41a98e4905361dc40d685b90e9a1e2400885211ce60eac253844b14a9049e22c899e81cb03cc168800902c20abc1c881790876125c02180e5090a0e52087c34b1af1039607982d10012058415783930cce0e440b98179037e039455b89dd11ba26a446d85c905920d2c00c81d1156a14d415287710ef21d3437786d501662abc0878299031e078a087c5b90bce111c55983ab0a41039607982d100120584157839102e6039422c89aa81cb010c07980df08f600241688161055e0e440b981790876125c24080e50f262c72072c47b00120b440b082af072205cc0bc843b092e3924072814f045601ac23840e589020394074800b00260f741ea806700b2043a079c04305a200240b082af0726199c1c8817302f211ec21d80f3154e2aac52889a713ae037c0938307142636f455483e90ee21e24144868d1559049e333868d155a0a243c8834c81e70b440048161055e0e440bc843b092e010c1c9866702e611ec07989d5154a268c52485c50696037c18585ff05ce328437f870304c61dd43c38a0f07d2049c6de829481e7010c168800902c20abc1c98667072205cc23d843b090603cc4d28a4f0696037c18585ff05ce319c38187930f0e0a6c2e1812681e7010c24182d10012058415783930cce0e440b9847b0876171407981d70a6e14d41c1839586162da21c1c43b05a221d44398a4b149a179c0e8829a83af1714241866702e60a943b887730f121d14093899d0d1a294c0c5c4a506a639ca093c30b0dd903ce4c689bd0696037c18585ff0c461bb2021c2d10012058415783930cce0e440b9817908f610ec021818b03ae03cc4a5890312c6259c48a85c5054a1dc43c482890d1a25aa079c2d100120584157839102f2075c0c58043072605cc0df847b0d1a199c21d83950c26148c21d82d10bfe0e0c483897712f6245c1a582c9054a1dc43a686fb0f121bbc32b812709460d340798dbd0a2217c41d58c0d12ea0ecc4ab43838bfe184c291843b05a211fc22c890b13122474144878d0f1e1d143a78cef0c3a11342c3896f1b7a25742888383088e106427e876087070eac1d98c0d1309075e0c582d100120584157839102f20e4c21d86990a01062e168800902c20abc34f8392808714bc72f804305a200240b082af072205cc0bc839308760e0c1e18d810d32127424b84d90892116448a40438a5e0b440048161055e0e4c1c8817908f610ec2f38c81034606c414d809d1cbe0494021868d0d32062c0eb83c50a0913ee3e287c70045112629b8981127224244b2847f00c2112226cc967130e24ec27d891d08fe112612e8c2287070e0c4da897e87070e0c48c853112350e0e29a853712f906261ed8e4c82c30e0c34c82d100120e0c2f186070aaa13640c48cc506b2058421d83970a9611244bb46078d2a17da2b5cc9f1595112621d89631a4a32943b68449089e25b22aac1790d360e5a2a5cd25194a2fa465e8d8a8a2325944bf845912e50e0e2888381070514062b589688707331416880db070610ec24b818906b20584280800908f60e5430385550a96261a303c43b092e0624662835902c21404004847b05a2036c1c1855508b2152c4bc45f1893e1124251451185a2177428885f68b0f25444c383091261148e2e485cf130d136629183ef07ea1362291c2d10a46094411586990c99148e0c48cc506b20584280800908f610ec1688523072e05e464683950aaa152c2b5c98708b225e22a5cc8d0ad625ec49b89770cd2255c6598ca906120974495854b122d15ae22c847f1216262427d866b094a30c46528cdc8aab258c49a896912d619ac6598ca912a61dfc12e89150a97) (ReplayFast.packedGroup 6 0x2a020fcc3e712c107de654867702c62a72051c6970aee07dc17b832b12c2291c1a080a283ef0c3c65041cf8ba60a0a09bca7504ce274c12f8a3304ca28340fb8137039e2a2c1b5866703f2153c2a48a9d0cee2a7c3fd8a47056e290416ec3331a090ade5498577056e2a042488d110c910ade2e3815508ba23f40ba89611342037c04a8425128107e653a826713a6097c5198265141a07dc09b866704aa058c54e8677153e15dc2d741f7856e13f209bc1370e1a1dd43738a7504be28cc13389d304ca283412a81f711fa07e416e8a9d08be11745458a8106bb115c5418c1d02f507e612581c903f2063c0d28a4106ba0a5452387fb153d092e297854f0a922a7454985c70bdd07de12f8a3304ce274c0e48265141a095416d824b148e07dc1aec2f906ba2a743b1854f153e07e40c7829483ef29040d281f686bb373c261852f031e07e2125c2db03920d74126824b0b2231fa09bca7504be28cc13389d304ca28340aa813705b613f425c84d9148d13f615c82c514822a740d2854f0b25136613389d305b6097c51981c904aa0d74126824b0b2202e415a413794ea097c519826713a607241328a0d04aa055447e82c30972291c1ae824d04961634449858302f60bd409d81370b7a112c15a8a8305ba115c54e44b986820dcc17b82f905fe29046828a9e891b097c1a183768737153c72f437184ee0e5a051c36f0e1a1b9c14283e7011a2a04248839a813f22d4459845908be114c54088fd15061eac57c80bb083a028c04f8041056a24fc492426186860dc20f3ca41032e2a7429b85c705920984187828303ce1ba450686d5071628cc13582671941098654e8a41091a2a7c0cb85370b8e0b2417b82830dd21b9436a870b071628cc0f38a0d0ff6291c4b0834104ce059c1b741e7953a14dc52081970592171c14186e90daa09840f3430f861e25821bac54106ea16dc684429b837e070414d8a32894f0ae472f8a4089470e2c24eca470ff628ca08ccced02321b243804497987a03dc5d5411b823203dc08d447b857a08c2224c48518790f7e04a80910f3d0c0e2e9819706050cb6166832d0725033e06780088413075415a41cf8cf219ec1338a9f153a1d8c4e94107820e04345cf41118222073c5eb4111839e0822081c1c9053503de08180f718a6044423d85a30891044607b808d0a7204440818c53092e191c6178b1f08f60e14111833d067216942cd8769186a2c9c592865300a60f7a24bc44908f701f458b4449801a2c8a20cc4e91cc9101633286a48223044407b8b1c87cf025414243df9456280433b8a28878b135469143c387a6003c02d4229872a08a40a743b38bc210c21d6c6290c6a21921cac6310c862192071c08308ca10ac6ad87150e3633c435d8d0101c50e3e3028d9a8717070412d81e080cb3854098801300c90e1e123800b0c9e37b4075849b06be3324177438384d6341a1c0c5ff021d0dee64f8ad086c726c40a64047808e10121a6c34519ea0a52183c2c505cf056c4e642e585b217d214dc3631a910a562e8831105050a0616985dd0c82396a0f5c5db1149074e2ee8e5c83a31774169829c839710fc1e683cb099e072c3a184a90afe388c39183ac83971ccc71141c7892210c20a8c5190b09049e0bb8066824b00fc2058dba818b103c272813b1b3d02862998a16813b1c2c150401189720d9c06086610b7a112a004c2d101b60044004832d05a202741138057014234c204ec009070a004416880d9052202742a481fa813b002419682d101b20274050837d198a0e141c38381065e38cc0e58173038e07ac0e881d304c632a40a88053024e0a4409280110bce0e2c0628d810f7e0a020e3c009065e0cb41c083851c66072c56b81d103a6098c5e64127921a242c48388ff038e2402092c1251172049c415883108b220ea144c39f07a6126421c4281926e24f433a893a84e709cc5cc807317f909ce03d8075171108363088864840f1b0c28a41fd86ae09c41cc412797a6328c1038c94818b0d5c0628b3681cb1afc0728bab174203bc5dd40f3881e03ca008ce330021034e6f0824e802300440508009041a049c196805704e607f4069806a84e700440508009065a015c093838503af01ac692401185a2004406b40e581ca34f45cc40e5820e03d45cb401185020834072812700120cb4190832f05a205e41c2817306fa09cc00881d703a200442b38289173a10ac53f428984c609645cd82b503a610ac0e48a34841332441048bc283af0744113805700ba002c00383d107aa03ac03381d704120e3c62180fb0c0109ce0048385050208340e5828917a6089c1394289801205cc1c2820d01ca072c19682891706280a144c05700ba001c1e8806707cd0a0607281cb024e002436e8179065e32ec3008281090a1204544428194fe120c53c42739946082464a420d87020024196820d02a203945028a0308b2282a106c0e500120cbc10680530c0108360e5812704e6072c0938281194608345bd41eb80fa2d7a0a8c5dd00120b440a840e580120b4407285dd02a307ac2fb40d380120e1416880d3013a0dec19081fd198a149c6ce8151029a103c644428180120e1416880d30522072c5a041d780d6141c6928227167903960e58009065a0cbc16881d701ca146c06d81d1070a2d7a072c1d701c909ce1098cba81cb0b4407280da8023))))) (q (q (q (ReplayFast.packedGroup 6 0x1b94385845112422a0c09b89a0817702ec53a88fd02be26840ae80bc82bf176c54085b908a22a0c09bc11708b62a2a08bc0c1088902f62ee8a410bb62a042eb8a9f1ae21bac35482bd012602bc06640bb8bba290447e82bd0bb62a0404985d91526175c54f85b51a2602ec23d86e90daa058c2a089d31532065c70640bb85ee0c144828a46813f057c4d0409d953a29d404e8a4101761de436a8117017a283404f8137153e0c5c4b0413785a20bdc6de8a93058a0b74128896113a6063c17e85370945027e05e8a0d013a290408b8a9d151604dc199843b013d04de05e8a0d153a027452080bb0ee61d1453a8a8b0cf62a7c35285c519660c9c523896109061bb205eca9d013a290405d877b1a7229d4545867b06ba25840b580bc822f2a2c47e845f153902f613282a081772a2c05d845f11f902ee53a8a8b0cf6116454088b511660b445c680a50176274c1f480bd152502ee22c8a81014a114c05d8a82813b2a74545809d013f1164540409d953a2a2c53a867b022e114c541845f11fa0c3c2e582c5013e04dc4e980bb011a0a144b086e502d6027205dc2db0176028c06b4137953a373c29785cb04fa0b140f3853515262a642f284f5184228cc130870d0dce0a0c0c78512813f2a7453a8a8b08be23f433d811708a62a0c6e7830f0b960b1409b86e50e1605c404f413785060a140ee808d19ce274a04fca75061e19ec162837314ea0cfc22f88fd026e099c04f82db13a5045e54e8a751516117c47e830f0cf60b143bd8d3912c205ac17382a106e6268419f8343016e28cc13389d303920b6c15a40b5951629d405189d3058204dc0aa8117141a02d4520819f153a079c33d85cb15260a8438686e70eea0a0c22c8dcf031e2a0429785350bca15d40d2419f85be02d45208a8b14ea028c4e9813702aa067c150870d0dce06843488d7c834329d41608a9f052a065c54985d90a8a34220cfc6670cf207da05ac117141a2a2c53a80a313a604dc0aa88b51166067c150870d0e161dd4369874503522a7405a8a8112c20684240818f1cb60ccc19381a3153d06862ee82d114ea028c4e982c1026e342429781e1053605fa05ac2d1171a02940d681a1016906a622c83e915022a4c0d78b8c8347291c2e786ec822f2a2c53a8117033f199c33c867b153e35f454e411794ea028c4e982c1026e0554150870d0dce1b4c08b8a4103221fac261828315262a742e18d090a5e14fc0f081c31531045e09b8a7502aa0a8438586c71516045c04680a512c22a0402984810239045e0518a7513a60b04545813702aa0a843868775022e2a742ee86d303a2063c684852f0716078451981c306ea2a6208bc2d113a622d4459845907d22a045498b8d014a02f60d181b10169028e09b8a7502aa22d445980a3141a092c54e80bd1516045c520818308b22a045c680a5033e06a424e41178cf60b142e5830d05421c3437387eb050a1164549808d1502114c2f2880d150502f608b8a7504962a7416280a3141a04dc0aa896107e60c4c02981ab05420dbc33b833f06860d141a08a9f14662684523826f02ea328447e83291482023c2f68b9d17b602f40da41ab8626063c38786d9042d045e1258a9d03562a4c2e380a3141a04dc53a8155060e290408b85e90bc62a0454f8677062a159c150870b0e8a0adc3134117860e2904167824b153a028c506813714ea055414c829d05ee02344b08053022e291c1948a9f0cee0a8438586c703f204742428a80822f028c506830714820b3c14c829d12c2014c04682f704962a7453a82c5026e05541a0836f0e161b1c0fc8117083a2a02183c1ab152629d41258a9d058a028c506813702aa0c343f581990dca1c2c1b78343068a28cc4d0826f02ea258447e8053011e2f146668c44835729d41258a9d026e028c506830707361c342a486e703562584029833d01ba32846d38be10bda1694659433d94ea1244520824b153a172c162813701462834183839b0e1a1b9c1428961012a2a04046870b0d8e055419e836b0865127616d80b5816a0362248c24b153a29d40518a0d060e04dc1cd870d0dce06ac38586c702aa0b3c6408e63011a2584029811d022e07e45408485153e0ca4523841d81be26840ba845d11f90f3e1fd83ce8357063c0d584c314810dae23e849112c22a0402985c9023a0f9c1b5439b858a0554150836f0cce19dc1a18a9f146615242b9826f0b5d0c1e18a8307153d0dae520808d1cc5092e125869d02c5092e051813702aa1d8c125435d86262582183c2f7061a29040d585b084972a2c5068a75153e19e418a82a10e161d1412585171525092e18a86790ace0de4241896083ef33dc54f41a58a1e2a62051c13714ea055413a80a31516069454e82c50cf632a435282dd148207dc38686e70eea092c22c845315022a0c2f0841d04ea07ec0c78c03011a10da0fbc48d097212720d2c0a3151609d409b8a7502aa1d8c2a78a9f0cf2129c1cd8a4106220a8438686e7052a063c0fd40a394ea028c15c82c5148207dc54e40a384ea04dc53a80a31482069416e8a9f03ee2a7433b81f91502117447e817512c2268418b830719421c2419386fb0702291a15bc48512c107e65c6835d11f907de34e8d5c8147028c2e885cb153e1d8c54e40a384ea04dc53a815501462a7c18881f70cce13a4150870d0dce0a1404681f90866) (ReplayFast.packedGroup 6 0x23418b800f003e02ac4608293090a22041a080df02310a9e007801f054e07ac64680aa854f003c00f8c10836308240d88b5b06060c9c1b08369011a0c5c33b83a1073e11f42178d2d11020d0412d80a50f5a0b0c0b2811901be1fe41898c1d0b1e233405d80b1038a0a9c17fc6a90199096e0468317001e007c43480a7057208c437186fb07021fe40fcc36702ea31ea0d8cb5b064e0c0c1b48677073e10c468885e9151a2fc443488cd01760ae41188343038a1b8c37780b30ff206b61b3883481af2d6c1b4839d0a22142c06b81b1077a07e206bcb5b0cee10cc06b81ad10d1035e5ad8303064e0d841b483170cee0e841cf839d057208c4371825b05fe2be446684370b6a17945f888e701760d0c28982171ada0b6c10480d7038a1bba12dc317057208c437586a916b619dc1818327073e059421b8a8d119a02c406641b196b60c0c1938361062e19dc1f083d3093623042428c4f03562e84072825b188e06c4628800d189a01c41f98c0084b72e845ad867704b631442d1816084b7063c5ad832706d2158c0068507189a239c248825b0b762fc405d450b8a1610cc28d8daf16b619e4451889f116a342c22287a50a431144450451b8a22142c219851b090a153444f451b8a162c22288c511191a2d6c28bc369073a0efc0fc41ad87c20f4c1cf81ac8a230c5c5ad867706d20f841e983a1073e0e74288847d0932126c285832710d20d8415c85d1011e0bfc57c88cd086e16d42f28bf111ce02ec1a18513042e35b416d8209038a035c37786f90dc61e043a982950a0e140c3128cdf0bfe15f46e3888081af02b405980d702ea1fe2289c3430572065c0e0825b052a1b8c37286ef0e1602b4059836f0ff205541b38c708a232d6c288843308a610a444f45118cee21a404a843311810f7e1ef8861011e1e9a287c0ab03d6029a285c3e107a60e7c24d85db086d12de25b8bee8a0b0d84199429387420e7c67482931a590d861f0801f01d60d840734327864e19dc33888f8835b06b424d45018bc20e7c21844fd919230d227ac7e9012a1fc226cc8c5012a21b225cc3a111d10ee61d083b8845300840078229037512de25b88df0ce2236225bc67b0ce623da253c80f0cf6205a251c80f0ce6206a24ec6731111124610b847f11d619dc473447f8a92037222fc8d30cf6239a229c39d0a9a0ef2222c39f073a0b9a21dc3650b1e1b02213c3a10322064c43588eb083b179c28a43f3802e0f6c0338d070b1e28e21d5c3a107550ee62ec85450a190eae2ec8514873707ac64685db014e10da1c5c5e1073e10da144c3e10bb60a221c1c32f1a050de6683823c86eb341c1b9c1ab04790dae3ee87d70cea1f421b0c4b518690bee1d0839d05f5095e427825710650d761ae836111be19a446e43618cde19d447c435d91ea23dc33588d8824f005c1ed8126869b0d5c078433f87420e742c68ce4867b185c0c8819310cd0cce1b08d5086070c0c47a867b11b90ca622788c6838f17840e3432791ee19b447a431396b60c0c33b866d147223da187cb5b113622643348675113a28e4448430780b63492181c6770cf2236217fc7ad0cee1e8a17dc58b0a49035616a8021001e03540dd859285cf12bc22142e58c062192163c85f052b0ae414a426d84da33040c442b7907a14c441b429d87c60f6c06d82d503fa1652128c251114d0a6e29a88ac851722b44588669116902ee05d8848842f085c40c4285874200840078e0b0bb2144a13ec3c1115109861de88a684a314c4456424b8042003c3b48229951e06ca104c20911e5085e4018677102d08264788677112d07e644588ad0cee22c20fbc8630ce621b20f3c01707b60e0a0e8c28b15bd06d60da82fb05fe21020dac8270612226a0d8c50b045106be72a8ade835b17a421b41ab87a6003c02c40e381f2038a0d4c8bb034a2302071c02d01c506961cf839d08be114c3d38c63116d068e3e1886f0616226a0d0cb491c4503ee23280fb084d042609a8e04817b0fe439f40b5817a02d4084810d020a2e820cfc6c50f1505ae34a82e482c7135453c415f8a26087c286410385b6040a0aec6030bae1a043254137858e17440c887111c69041e049847a81b70b5413c8d7a81ab0cbc34c82cd04e237c205ecc3f016a2e640898bba8177216433b8856816b02d465a810717bd02d661f8bb681470974595409f9afe0a82020c69f00820b642fb40418bae17742ec8a41152602ec04f89d30082342c29785411532070c15d8a9f12c20c6c181409f82c60106020869f14e9010605d85d91526177452085d7153e0da415c831100821af414a808d032e274c05180d4808302ec0208d0b013e153c4e9409f8dc61d3404f89a10176010468585d7153e177452082b90bb22a4c2dc81970a822a6460681c307560d3463180b31505027e05d85d7153e1774520831106d20b7c05b80db02ea02d2020c5dd1482176c5408041012a2582020c6670bae2a7c2ee8a4106220ae42e182850dca1c2c04f85c30bae2a7c2ee8a4106220ae414286ab0f0e1ba436a866701760b7c2ec8a930bb62a042dc80b7017a0de43958a4706be1a7427f85071516113454181f518c612dc02083b919d608244e9838b146502f62ed8a810bae2a7c23f869d151502ee2ee8a410bb62a042eb8a9f0b7223f405d8667026e02f453a41378d3e02ea05ec3111ae2)) (q (ReplayFast.packedGroup 6 0x33d2066cbcb174102c63e587b10f2a0d2c15e80af19ea041a049c01f001e05e405483d300b20f840bb80e70216074c3f087bd0f961e5467480930f820c14582407180c207841f0839f07b60e7403882b106b60d641aa820d06fa237c44487fd09821774225886d119e0c1462b407180e2018416c8393001e007c058832d0a1e06ac0308289003e0c8c1f080eb019a01c4010800f002e043c08d882309f5046e2418497104605841ef817309ea037c438410f9046228a066c3e107a61262058c1e100c201c40b2814f0162323419d40b18786007c09582290222211427e80cc80e30e1403082d903c20084007816504ee09e40a781b7078602c41f083d3001e007c24c8d9700e236b442287e1063a09a2038c3e1003e03ac08d8070816301840b28385004209dc13c82810786003c0db814f06fe05cc03083e107a6003c00f80e702fa126417681eb023602ac038c26902161ee2030c01707b62d6c058867500e201840878067070a0dfc1f0801f04ee0f0c07382ed03be046e08d87b90616209208dc31d06121f02087c38502ee1f440d5827710660c74470406180e22d6c058867503c202841d08017113a224408787a30596046c4378061061e0d9c25a81ad0afa163c2c5859d0b361df41b081530b6a02ec104850d015a0d240e288950dea1d447014061814202c45ad86751122043c3d1811b10de0b2c0f0889d00e209543f680af06960184096834b015e0b2c12a89230dea1bfc36a8137100609d413781b51a5202ea09bc2cb0bda0792030c57d0b1e162c05d820900c208fa08dc1e10142227461a84af08ae223a087cb5b016219d4050889103c222740aa817506c20ccc076407196b602c433a81e1014201c444e88910a0a2d6c0588675014201c444881e1113a0e74087801102ea223c22b87a2821f01c4058815501db007c1f080ed01421fb443785ff0f86068c08780df0dfe1c0437386c9023611f4242888d026e1e8c141885d08660afc0468230826f0d2c0f080a1113a2d6c0a5892280e32d6c058867500e204dc3e8407196b602c433a83e1003e01c409b835d050e039c0664137801e0f4c02c80f082570d541668321072501c61e9800f00b22d6c058867500e221ec078c1271a4901c600f83e101d603c418580b102aa07845ad801700e20d740bb81790ffa1ebc1a580df07020b2c05787010dfa1bc436681bf025601841a6885a80e32d6c0588675002e0f6c1ad832d00e20a1c03381371a8a213a143c39d02e600443d48457118d04de1e9800f00b21fd406f8061180a28845c5407187a6003c02c839f003e0e740bb8179024e029c6a28071011e1e5c22b82e70fe5023e06f8061171603dc5fd4071801e007c05387e70f3a211c06f808f172e2fec0388c3881e30c2c5ad80b10cea05540f08017026e20cc422817702f20d6c3f2879b0696037c1c082cb015e1bfc38086f30d9a06fc09580f100c2207209bc01f07c203ac5ad81e1050e0f4c007805900a6358c1ae885b02ee049c6b387fd026e206a143c3d3001e01640298d6316b602c433a828b04c60a9c093828701be01dc5c542a7909e10ec407428b87a6003c02c8b5b016219d41f08ba701be0a1c24c884f17b22fc468889b6850f05dc0938d450fcd04de06f8263162d02c60f080a1113223dc1ad80b1026e0cb441e83c30fae034e00b80531ac6215c2c780d30a8504de0508899070a078447b81ab0fae09dc41e8dad076a220208cc1c1026d02c643480b106361f5a058c0a1113221a414380b102321eb4145847a82332364050889903c223dc0aa83e107a6003c00f81730ff2039c3eb849900b2120c06688810696037c24b808d023103361ad8d508163028444c81e111ee0d6c1f0801f0dc61bec05887ad02e61fe407387d70702354444040b183c223dc1ce80cd015e02c43fc80111199033637586a910d20af40aa80cd0517023c3eb428782aa05dc0bc87f90f5a1f5c05782bd011e0c6c11882ff0dd508361f183e106aa0832141c39f0ecd07860f08b5b0ca20e741df828a83c30a4c41188b102ca078422988a683c30a4c41181e1014a227a0f0cb5b0cd60a4c1cf839d1146344c29785410a9e22a440281c3191a217c15d819703c222842238e51197202b43d287ef050e0d4c67a41e1832e0aec0e18b5b0cd6228c2e685fd08360a9c35586d708a20a0c0f087a505ee095425f42a789e216ca149c0a108a6222a050cb5b01421944336832708a622c2050cb5b0142145a142c39d077d096e29e82fa8143059405040a5801e0e7c00f839a81430294050824f8a9a22c2050c0a511f2093c47987691162154c43588eb0042003c40c81b90141093e2a082fa8473153442842178a9a228a0b2c1f9151e151414240a5814a059422987c683f315d41dc41b187420e744548d6d100905965ad86770fad056e033824e829704b42c5858f0412071405d412d837e2d6c1d0839d0a5a08240e281c30176085c1b286c081af0fcc0a540a596b619dc1b4800f003e0c5c06b808d054e0c0c1938361014a029c3d68da301520a4c0b28881068204b43fc8367096a273c0d8412d873e037c08c847d086102965ad82a706060c9c1b08369011a0c5c33b839d03f21fe40ad8313068a029457c886904b6233415c8231110202cc37186e50c1630d437786cb0e162fc424f812d06de08e405d431382b6) (q (ReplayFast.packedGroup 6 0x212c2b181c9029e040c0ad414f8ca21e940a78c8502da0b0c16788ad10be171418881cc82eb036c0b7804102ae222c1a386510022199c32a878d0dca07ec0a7818f059e0b1a0b7c04102ae036c32882d5029d05ae12888a8829f0e841ce8d6d07c6005c1ed81fb03fe072468385951a4a08ac2d640db8022055c1ce80db0d1a05aa06dc01102ae036c0a7868b1b5e222c0b888a2829f0e740b540db81b6055c1ce814f02d70ef445a414f82ae0e741de8d6100221a24333815703b601041e9800f1a4a06c4445884b115a016c12f8343034e09440a740db8082005c1ed8d070392057c06d88b482bf055c6d7415982b205b40b7889082b31e8c0b887a882af01040a9815700221684020806a82af1544458415387a6003c20f414f858a0ddc38687750bde17142e388ea8297352c1bb41378546392c6924041808209e405085a7008209e405085a50cce003c1e9827500b60f6c00b826f1a0e09541ce8137031e0f0411e8829111622c40aa831505421c3438786e70db20a5442f84b9114e159c26b8218826f010413c80a10b4a003c1e9827500b609bc1ed80171a0e11fc095c39d078204aa050c0a10022226a038c01103c223e2020c0410022169c038811b873a0f044024071808200442d2811b00e2063c1e9800f03ce0164096c39d07820374095c8a71c5204aa08dc071031e0374083c39d0782229c0c9882880e30f4c083852b008200441d085a500e212e468d8c930436079c08d812b1366135c56b412b89ae2b6a08dc3e107a604dc249407182360e741d080410022167c29281070cce0954010800f036e09ac038812d11c6239c2e2812a825b010400881070042003c0db81e7043616941e9852b07c202b409689b3121e126409bc4e90479046e1ce83a1008200442cf85250b4a0f4c083852b07c20084007869d0d3e1a241dc81b70436079c1358499023602b448789b3025b135c5fb411b8022199c469889511de238c429817105820d4424685811aed041e0208011073a325c05685a501ba0982056c53307420e742cf852504f901061d0839d1032041c475811b025a02b464b853311e614942cf8040815b04b408388eb015a23d440c81971cbe21aa096c0ad049e23d208dc107015a23d4010800f03720b4c2ee811b0b4e17da08dc0ad11ea0084083800f1cbe06e2083c0ad11ea0e842ec81070236057c28685a50495046e056854511e9041e05688f50bb20e8410340ad9032041c056811b10b20704333825507420e742cf85a50b4e390428680dd11e6170c0c7812b8a6a16a4152411b815a041c010800f0b4a09ac2d384b90366037208cc3bf116102b6050889b04e202b2087c18f084d02b6050889b03c223e41ad810710320b2412a83a10042005c42c80410382372432f88850b6a0d24103827704b6063c64981d911e6331429a80ad19e61882083c1070142226c13b881911d60f8c1e98021001e210402d81b70af6064c5e1828f1931041e1ce88b10b4e0f0207ac3e51b0d03b6089855a81b70d9469b40d78d160fca066c4590349030e2ea83e6817719ac0c540b38bae05aa058c35b1a3d00463098010814b118c0de40a3805e067203cc3d700f1000e07a800280c3138c32c404180220e742ce83c1116100460088b5b008202941ae806101460b5c6bd80b106e5028e0088061002e0f6c059801100c20e5c17b8b5b008202941ae8d7b059a0aac05d80db06b634dc06186750f5a205c42b816f0145030e40788630f5220cc4278257023102ee0088b5b008202941ae835b00c20f841e9800f003e09dc1968d7b072e0dac24c81ab05ae0c8c05380eb01c9029614280a4816709c41ba40b1802e0f6c16b8466814b078445a806103560fcc11e4093867a204c40081990ffd0106008806103c2024c411804081270b640fe83d3001e005c1ed8d7b04ee016c1bc40718382070c42a401185262d6c0508061113219d444884ed01422d6c44c86751122004442e82bf03c2227425784b5111e1fb403880b3014222645ad81e1113a0e841cf860b1a5a37245f8857d0b1602ec104834f038a1bd43a88e03089e22542f2888c80e31fb444c80930f8500460f080a1113a2d6c1d0839f191a226433a88910f8601c46968011111e029425a87ed01da055c3d18283089e2232052c0a103c222740308c8d11322d6c33a889106c2029406b87ec814b0e7c1d081e1014222740388d2d191a22643e1811f012705640764011873e0e840f080a1113a01c46968c8d11322d6c33a88910f860e74257801103ea1fb407681570f4501c60508061191a22645ad867511220f841e985e909dd0186050806100e2024c44880a5015f0b7c445854d0bf502963d180a508b62232052c2391115024e03880a100c2029444681e1113a111444783e107a6003c00b83db003e1f0c24d8485012632340ba885d0156019c02c80951caa2e82049c88d08a21e8a038c06103c20f841e9800f003e01c40528179024e126c0548093070a02bc1e9800f00b202941f0849b03c2323446287e110da121404a80cc815f0e141be82f7003e02940bc83e102ee039c09382d9002e111406182b5037e35440588c8d015d02c605287a110ea114443b40af803e003c05483e101ce02bc3f4879f0f7a218406f8091089102be00f800f01520f4c02c80b107be033424287a70fe20af4057847b0696) (ReplayFast.packedGroup 6 0x10e04983d3001e016400880430d3603c41cb404381260f4c00780590022010c1cb83ad03ad010e0498009002202e445d810f118a010c1c682d916b619bc460410f817207c400487cb0126004400b86871bf20e4c5f38de1026a035423840b981720044049804301ab003c00f8c8681730e2c00840b386620cbc16a839519260442058c3e1003e182431580eb0bf1024e008869907a6003c02c80110162178417282770166024c06a87e1108a02e444440d5812600445ad866f046a0352081c23d159a00345a240d58126004413b80b307a6003c02c87d7110220f405cc169076a014c1c28bb28127007c1f0801104ee02cc07580b907a6003c02c83a1073e1f44419809310f5033e008839f038d02e6008839f038e02c600f83e1002209dc05980eb07a6003c02c800907420e7c3e58875105a024e1da8053070a14ec6a7408b8a020042004c0110116355421083d3001e0f6c00f80590152002406780b90479022e04580b1084200440f880d50d3210ac0ed8021001e048c0ed8021001e0cc404940d581aa003c210801f01560f4c02c80110d32046413940d580221a64210808b03e2003c05881db004203542158103021e048e6a680938366024c64a410f83b600840078331070a06cc04987b904c6326a081c0d50856003c210801f011607c41e9805907c20f7c0b980e701ee2b5a06ac00f0842007c055808b03e20f4c02c80b10022005c1ed810f0fa20354033813102e6042c1988102821f00440078421003e02ac04581f107a6016405880d500221a645ad801707b6341c13884db02c103560ed8021001e349413b81b301262bfa05bc07315c1022e2108011001e007c0458d5501aa02a4158800881170f4c007805901621084008801f0156022c05b810f0207024c081410f8d360dc409382771a4902de008869b05ae05e460b408b801e108400f80ab07a60164008869b01620f8417b8325066203ac04981030d2605e404580e507420e7c29d408b81620044049810305ae00840ed800f0366005c1ed801f0f7a1f043dc87d703fa0aec13184c31a0e1eec04586e3016e0d2437786db0f6208ec0918c768207076c010800f0366108400f80ab02061ef46a387948207076c010800f03660f7c57f409383b6008400781b30742024c2ef85730a2903566aa869b001e007c1c181790151034e0c783a110d2065c0c888e7107a177c0cd40b38c120d5419282ee816302cc081866700220e841ce8d6d04f21d8c08788f101a602c40a488f7115a15442d58577107a035442b858104b2329a069c0110ec609e41d0839d1ada0b541ed826d053a06ac198837d0fae20f4069815f0311043e00880b307420e746b682d50206199c1ed810f05ca04dc136829d03120df40afc1c918fe359a09bc011020602cc13c8667026e05262a485730b5504de08180b30cce004409b832f029104de13c82d50cce0f4c007801707b637c4683830702de0042087c01104f2199c010800f0bbe178c08781370292057c0dd816f8aee06ac119415f84f2199c16a8a150725052613c80110042003c0d58331072a06ec2d581110aa220a209bc27907420e746b682d507b609b414e818906fa303a087c0110bc6177c3b1827907420e746b68021001e02c46608a950afa0bdc0d58331072a06ec0888839104220743dc8837056e0afc0e280c30af2337a059c01107420e7c059881b0c06043c40785c10bae116440b410f802202cc40d868f1016043c22788168167040c33380110166203c0878817026e05e422e8798826f06ac08c823c816f0d6405b81488233004400b83db1a0e09c41cb839500d5043e2298804816719bc40b80b30a9a2012081c0110d322d6a05dc0bb094a1f8a06dc8e70a6a238a05dc49f0942040c40540a18a9a222a038c39d0782222a020c06b02dd00461e9800f00b2004402081d68023043c06d804107420e742b180110cce16842cc811b078214941338263115222c444588290d1a1a8c34f8575116a228c45689cb114e17f42e283e909e21dc43bc87730f121d243a280bb0a12187c3f7818f032e0bdc0bb885e8023158c06d804100220284038881906b6098c12e884110b20cb42ba833f10d623ac47982bb032e174c29984f1038614243a586d703c5043e1ce810f00220462087c10f00820e841ce85a10b320f0429288a916ba062c5b0410f81b605f40c7810f026e204c7238804826f01045b1850702f9043e0be804116c6141c020813716c22d8c087866702fa063c0c98e470756057c29e885f115222b40c88dcf032a070c0f9877109e6156428f4193873a0efc453418b8a3a2d92087c17d031e036c0208011014201c440c810f06b62104196886b032e23ac72388b0826f14bc02083d30742003c1ce8b63078222c403584ff1a4a229c02d81f90972143406e829b10be16d409b8e4b11520c142948871055e0bba0bec04107a6003c5b18285116201ac6928b3d026e091c30d8b5e82ef0d64007801f059a0a6414b83910bd2033c054415782ae2caa0bac0291b3105be03b8af482bf0e8420e415b966a2dec5c088d11619055e03a8aea81b7057c06d88b0819b06a4066845d08b62362066c7a9019a1eb20a7c3e1073e0f6c1ce8443088e03042604103873e0e74060844a81b7055c1ce83bd02ae036c0b781db0082005c1ed81b1111605d42be85810b5a)))) (q (q (ReplayFast.packedGroup 6 0x26004838e812b002405f4093801237da048c00919f1023e00483ea80470024011408b884a0e8c26640718c3608442b7406f95ca01dc59540438c1e0bca010c42509aa384a00fc46d1bd5006e30d856d07921d6200bc03f1aca102c11b81510775004671b8b34801f0ea43ad88bc80130e7c1ce80110036010c00484530d2633dc04582ad0f4a111c29040098012010c5ad828500e201bc142804307a6003c008801b012201641d08021073e005c00f8685152a035c17283610a76178c67480ab0fde212c27d808f10e1024614288ad050a00240218b5b0ce222d4142806f0022022c172800f0bc6006c06b83d3003e01640558e551705022e037889e80e322b433888b480130e741df8009111501be067801a8087004434b801b80e200240378011003612dc44c82e50bc2022a00dc0110bae024c004806f01222264333801b1122010c00883e107a60e84010800f073e12543e181eb02d2060c29d8c8d0ec60ee442e81b9100622540cb8c788127002403780911132199c00d804300220f4c007801f05ee192c30480af02b201643e18de703062b2c07e8c528037010c00883e307a60e8400d83db08dd01be021800900220f8c1f083d30742003c1cf801b07b601c4333806f05ee11bc02c84950bc20b942e084b70c123234180823300360e841f1804300e20f6c1e9801100de0db423782f7073e175c0ae85c103ee182417c849d012501be008804307c20f4c24a85e100de0024038866707420e7c29d82e5096e07ac0c18b2c80e3010c00883a1073e2d6c31b862b0b8101be0b381710fa1010e1e9800f00b2010c00883a1073a029c04a80710b8617842ef85d70bc602845ad859f0b4e1a0c03740a183b6095400480110cce12dc54a827b1a9a0bdc19580a102e20b0433d8ce110d2034c69940a181162262038c095014e010c004801105ca01c45ad84b70152153445a867300220024021809500e22d6c17284b7014202a60048b5b0be612da038c01105ca0e841ce859f0b4a169c348850d00df149403780ad01b501be1ce83a10b3e169c292807100de070c13e407183b6008400781e7036e041c64b406f8b4e1694333825500120e74037815500e20f0409688b5031e132a04ac0430012004404a82e50162200c25180a88163004417280090742005c1ed839d04de1d8c6b68d07096e2d6c2d285a70a1a06241ce83c102d622d40d8884b1caa16045fc4095814e002400885e10bae030c00885e30bae1784053809510c2116443440958022175c0218095094e02a65ad85a70235025615c80a702e200442f185d70bbe010c12a827504de02a45ad867b08be20f404a88570fd60d0c6b540a98042010c13a826f07b6005c68380110bbe178c00781bb0b4a169c09540a78012224405381670fa1029e0218011014e218c04985e10bae022c46c40938012224415c825500220e841cf82e511be0d1c2e0860910f60be41b7870d0dce02a40498b5b096e1d8c0b2880f11a6065c0e740a98aee15cc41987eb11a5029e02180090022178c17280a70b4a168c5ad8769096d029e00885e305ca0024448804301262d6c25b82170ed1024e17288df068e09541d0839d0cce167c2d386910a1a149446c88d30126235204ac869061a20f2049c2c5029602e2048c5eb0165022e06681a91ca2116419440438022010c04585e10bae0332045c09300860044172808b0f2a053c22a87cc8117022c0048043030600441d0839f0121024e04580090086060c00883a1073e1f44048c0a701621702045c009008605640c1801107c20e841cf801f16b6022c44887d1012202cc2e086090ec603ac4078c5304ce2ed2048c7d10012060c008800f003e17842eb85e31b4602ec17b80b481172d6c004804303060564008800f003e024404580a90126175c2f18095096d024e339801101660b9406a87e1118a136404940d587c60f4c1d0839f07b6074c17285c105d603943f040918012010c0c18159002214043d187c3001e007c054888d09020244620409389023102021c0090022010c17b80930bc218e42eb85e316b612dc05d80950187223422c8898812b003c00f80ab0cf62a5446087d710d2215c240809504be313205dc009096e004444887d1117623644318167058a030c3728a950e16213c12f8d588173171c29885ee812700440498b5b1afa02ce004801105ca12da049c0a70087010c00f801107c237b2021c009008617e43e187d102e215aa021c011001205fc17883e1001e0f6c00f80430216394428080ab0bc60b9425d81ed012621ec43b84a11111024e00480110126224417e8ca104ce099440782dd1065024e004801101660bf40498ca08167223c250889c8127099c132809305ba20bc2508844812702ec40d40438fa2004472885010f9a11343e540098012005c1ed89b10126054a004c09307a6003c02c801107c20e841cf801f00860c9419880eb001202e41cc80d5016614ec07287b88173010c053c01107420e7c31640098022010c1988325065e024c1e9800f00b200241cf801707b6029c0b9806701720ecc00f83e101d6003c3e587f1015621d4416808f01be014c4268ba71ace098c40440b98022024c1e9800f00b203c2053c01100120f4c007805901260cbc19880b90bc2007c053839f087203c632381d68173007c00780a70f9620b41ef80531735) (ReplayFast.packedGroup 6 0x2d3a063cb0f0d4e2c1a018cb010cba2d62011c05f0062008c6e180a0818b02ec23c840f02861cec0a28dad17d21dac2628243196e0bba050c0a116e5008e01f8cfb043a008a05ccb51011200845a58da7017202ee0888ae881732d3405c80b3162a39145ab8b4f01760fdc6808733082d02e659484dd16b2031c5ab408980421912030cb3100f62b5a026cc5300ea2b8a010cb4b00420134030808907ea02e2044c089042a02fe26b8ace81130fb404480bf0189035e56c800d170103162398b43016e348402c802f021606ba05bc5a30ae101865a68b4b0042013403080b707ea08746d38b53162a2d5c5748129167633fc38a80f9160102de1238007199e080c10e8da70efa2d5c3598b5880c32d340268b4b159e395400680b716762d5c03080b181462d62030c0b100c22d4c6878b0080c3168c10f80a3006a018410083c112b62d5428e8b4e816f02c400680f116ae168c5aa40b181fa2c52026c021009a158c0588ccf07de091c635800904062fb401284210c262d641d2875b090d02c65a5804d001a2b3a042cc190e2a1c6c38c87210d761cc46e08416809b2d2c0268da716ad01360108b570146041c1f6804d1b5612f40628ca5081e05141b280ad0e3e251a02cc1391599011e05b8ac680432d3406b8021169601640718b51043a2d5c30d804716a6118c59d85070c36043c580404790fa08746668d15010a080c1ea8ded1b6e323c17785bb16a6011c5ac859d1c5202c2023c4630ab2121c3ab804715d1038e5a88b570226038c57d80ed163d016606b8021022a207c09a81091186002c02c8dad045e139c219864d16a204b466d8b00825b2c345c38619024d04560108b4b01ae2d445ab811301c62c52089c61b199a0874101856f1675038e0718b0081cb039457140d7959e00845a5800d16ad034e56b800d16f500865a58da70041030e58d80e3160d00865a58021020d01460178acc8043045402880d3026e008456b8ad315b22b1c08980d680432d4406980c30042118c5a9411580a2028c40f81610236395456b8ac71ab61c6439883c480a32b3c5a8811500a200a46978020822b2b3c5a88e551b56386c5a740bd9b121ce4244403d9bc20314652803d17a1010e051863b09d22d0c1ee80431362341c0ab824d03aa04b42d081250781029e1f78e1680db359405385a300d902be09883c7029a03046b4406d89ee0492030ce45026100ee03680bc803f359401d8c211126151c092400987de2fb4635804b081a002400f8060812b168c098407980f237d435a872f00921c5c0574079989201e462f40239aca0904205803f009600c404a813f007e00c40428727004616fc0c64095807e102c3b580670182045404a416f878e10cc53d40b1878e2a4203cce390161007e1f7804b012615842048c6b09ca2fb403c80090882007a0b6c44100f1024609283c7012235a20b5cac503422b620b4cb3100ea2bc20aec4cf16ed02461f6840b009a11b4220808f0aba13dc3b684b1012104c61e38945112635a415682ab1b2903fe1c284e50e6d027e2ea809e80ab345c18c863d0671009e122841117d204c4051802704363762013cb1501fe2d5c59d80270426057402a4097808a025a069c1311b222e5406940c7962a2d346c480c682cf10d4565416595b201ec59940fb95c603ec570407395ea01cc56d415f9ae6057a0b1c33505a2060a027c2ef0c1a013a0b0c13b1baa004c461415f87f21324255401b8c36135400d415d8d5e1ac2031c3fd00c61adc20b4159840618520abc29f1cb60a5c16685b50809054e21281628037006c1e483cd08ea105a0a8c3f711ca33fa077c13502fd00b6016808a81af132423180d6812f072c35a402b812e05b401540c987a20f7420c40c78e7202ea04dc3f51a1e2b82015c08301de141c13f802b012e0c7c0c281870192031c17182e101361bc20a7c42519ae1002099c43d002d03b6076873d1ab5043e089810e8257132409540e982660ba40744127884a135460c8113091d046e56e807315ed033669f838880db102c01f84d10806194c39a872d00da1d94394851918520eec1e6811a813700bc13f8083019a026a085c10b1abd02fe1158106809f049c176804f011d014602880be81871f4c061414b809232fa04fc2b9013d02765438a6f0ce20272075c0eb15a9052604e814914ee29ca0a4ca8b151219a45434137805a00a4563412d825a291451d830b147d04b64af8949060a250a00ec01d0f0904ae2698b3081f3020c07c8cf11b61049e30782ee80df055c03f806e824713742b2411b887a12a208ccad500e62bba033c36300cd045627c83ba822301d4594410f8856067a078c20f01e1028e051859b01d5028e051822b159d042e60d80bc81af10ac0168e128147028c71880d50b362d2a051c59b0b2e035c5a58b4d1c1e2cec1028b0116aa09fc0ee80a2820f395456740f18a0605d2075c07d169503960718ae081bf395456240db8ad601fc1bd40d79696035603e8ace81a704c43c940cf827a196a066c423085a1d82011c04f010a008a032c24500c9030e5828115161102fe58a80ff08d102ee232848a815b157c05640b9848e002c1f78bb1016b11cc66940b389ba2ca2058c0e31a560262057cd5b186d02b623b808e815731cc3be40a995c21a9c58140a787de012c236840f011d028657a86a71709)) (q (ReplayFast.packedGroup 6 0x2ba400280a30052007400c83f5048e2d4c00382551aca08dc01d822b169a00545ad402996a200c4014807715d20954051840b007e1dac08f8887077610f45a9803582be37d2018c0311b6600a2018c01d1b5600a41fd83f100ee0f6468a802d805a2b82015cc19161100a600e80279c620012011cb3115fa314c26a8d92803b0354001401987da012c203846d011e157405684e5168605b407a401590fa010a001c0131696000c0b38019047a028c00a8add15b235942d282370076074200ac23d014601ec0b288431aca08dc2d2803b1671000e0098b4b000600540b38019851e18ca00ac23d0b460242001cb4b0026005400c800301c208f200ccad7051e2dea001c23d0ed6059c08f828f166a000c591401580c208f40518407007e35943b585a3078e04941db8e070882045c2df8152802700145a58015001a16240128007044e1bdc5d88da7070a006400980471a4e00740438af516f6053c5c0401d96de2dc40008b728027088402e83d50b12009400582270dee2ec46d383851192008c009807907ee1c7438c875f0e6200740158035070a060c70e80cf01b20b440b18c13195500761c285591962105c02c84c70306387406c82d10b4e32ac7148ddc803321f46f080231a4e011c043401396de2c6c04c8b06801b00540028b4b004e0034009807309ae00a40b584d7158a00e41c284e5003a05fc70e8add023e04f42cf8adf09be018c0a881ef0205004e0518b75003100360028b4b002a009c1df80ff1a4e006406b802900260144006804519c60194064803080a3343c5634045801a2c3407b8429087e255440a895280272d2c00a8005004e03fc69380190052035c02f847d077e055417b808d1746004c56d8ac90102133c21f804908d61ae41e786c715ba04743b78dbf12a9004e5d18045001a2c8c0278b850efa01a41248c3b0026001c146404f899e11ac0e58dde80532b540068b728033088c3238cab005204dc1d387190e62006401ac4c7082d00661c28e3d1c3a0062014c6470446332c01a84c7082e1cbc38b83a70052014201ac2230c8e32ac71e8b8d1021009e01a80270232029426b816a804f00d402383bf009e00d406980d7004e000456d4027801a009c5c2809716e5013e1c280a3044601542d185a509d638f44ab8a051a16014c04e8ade806b0e1401a881f026a11e43a3812f01d204dc0bd81190566036416d83f7009e022c069404f8146088c1294035806a02fc01a81190146168c08d857100b61cb4390878301bd00d61c28de11bb600dc5ba8035026e01b44768b09163a2dbc04180f7010900d66528243048204ec1c28c7c8043012458a4015800a2d2c00a8589004a089c37b8bb11b4e0e140108035008e013c5ab808791ca01e2027c3fd009d011e26a815c806b2d2c0028385002a369c5d886f7044e16240128021001623240118035008e01e438d87191a021cc420b83fd01f62bc203cccff1c420e9202ccb7f164e02645884047882a137c0458b7e806b00145a58385002a1bdc5d88da70b12002c46480230866089c0aa82f70cce139c0c18e1d01b20b442d383c701ba38a45388a3d0ad2027c0b740219b5621f47228d650262008c01582370b4e156403c8088802b005401080be803b0e14272817f027a387471e80ef09ae2b141fe8adb003a011c06c866305a206bc31f8be5066e361417a401d870a13940bf813d1c3a01640d78c4b0e5e1c5c67f810304360a4401a81e9003a06ca02cc3851c3a38f431f8be5199638cc0818159095900866d58e451aca04c406b82370b4e00840068add00762b7a00ac223014600541c28c2f00aa191c65585a5012a168c646811b035e02dc1e38149098e348c39787171aae0e9c02c8ccb026d005611180a3002a374c04380a58446028c1c280550b460f1c2d281af09d6362c04e8d0b0305021e6e983850212232440f813505d2021c0bd82b301b20b6c129408996ee00ec5bf4015802a0e1404a80890446028c1c280550b460f1c2d281af09d6362c06885fb013902560518094802b36ac1c2801501133954036cad7159202645634015814636ac20382230b4615c41e3801500b61cbc38b8d5700b2332c2b98b0a80b7028c08d8cb10b4a06ba027c3f915e500ae5928b7d01322c3a011cb2316f602645864021970a00ec5c34005969600840118b4d00da2ca403a800508e619141f783f5048e14ac02e800b044a039c6f380a706be0bbc02785b50b7612cc14f802b01562ba2015c0a10826031c05281050fed0016594807515d22d3432283ef0a560fd4594808901461df4003805b04062cec5ab8b0104fe141c67f8cfd162a1c7438d80050d9e1c1435d802a814b2d1c3538b3e811319141fa80c71652038c0658b2480db0084011806d08e619141f7838680db2d345a58021004619141fa8b2900ea01b47228071009901b632283ef0a560fd40368b1301962bfa036c07515d219140368b57042218545ac406d881600fc4d8876b00da168c057407181962b82018cb85170e198c586402396a2022405c8021169602ec01180a3169a1df43b780691652004c003810d006201c410e8b3a8063050c0ad8b8102821c9c10e8421168a00bc66c4023818a02ec0918b4d0046186c0188b291ba22c02018cb4d0046186c68a8b2907aa043468e87d916a602945ac4023804600c459440e38d4e) (q (ReplayFast.packedGroup 5 0x34578800315ee2e44004806e801b001412a800700d6002c57a800d044e2b9c0178d6f0796022a006c007000a0954035806f15da001c002825500d62bd430d820b024e006c5708101103e2b8a005c007001a0016007800b000a2d2c57482211c861df2007c00316b1002e00986448007002c03b800f000e002c12a806b00062bcc008809b07b10046003800b04aa01ac0078af300020042007c00700160954035806f001601dc00580110ab2000c00a8c6b0842003c1f7800704aa01ac0198ae6802b002c03b80070016095403583fb15e20054571881f00590056003800b04aa01ac578801100060fec02484650e4a3344573822715d90046005800704aa0102005c00307f62d2c002801304422ec402b80250016022c0b4400b8026000c5a58005176200443a380150d4e005c1108057001601741ea80e7023e0fec20b8b5116a62d3c39a80350eca04ca00bc00716ad00460018b4b000a2ec437b801307f6001c00b805f00ea00440b4804d15fa15640a5401780062d2c0028bb10dee004c1fd857d0032156400f86a7003a005400b8b291636031c0908b70802f0fec3b5840b007e019c06080170eca315200fc01900062d2c0028bb10dee004c0b4804d15ca2b8426e80bc803b00640028b4b00061bdc009801d009a01c4572401d9696004c3538559000600145d886f707f615f401184e1082e1cbc38b8cff003a007c5b78b1b0296031a00fcd650ed6007c1208146803b2d04589814b15fd00660018b4b000a2ec437b80130afa001c59a8af501422c345bd8b2309ba033200ac12b02462dda001c007002a075c00c82550005003612a81d6800f028c5ac802707da001c00e8e3107ea091c002800b00fe02d45944007801a38c4002807715d200340138e31000a01fc5948b151b422d4c0038b4f0042028c5ba804e801b009c051800716ea0064006825500fa3494075803d15922b64024804e804f00740148b2900fe009a014c029003a004c43e807715d100a600e8029165201d403f8b4b000a08b401886a701522bc4015804c8063001c5b78b1b160e00ae0598d92805300741f880131c62345403b8b51005203945764029803a08ac1f88d150146001c5ba8029008e105c39787170056028c0038b75082e1cbc38b8d5b011600bc57f4029803a38c41f88d150052004c12a80a3000e2dd4207813b1bc232940a280f3006e008412682a906ae0d9468c8181098e139c20b80590e6a1cb43a0872107620ebc21e84c508c2377c2bf8b510cfa2d32014c00716de030c5b3401d800e005400ccb2901b608f41ff8712802b035400640078162007471880071b660012003c00500ee) (ReplayFast.packedGroup 2 0x201dc000801302210006003800504aa01ac0008af10016000c04d8af28003001c002825500d6000c579800115e9000e005804b000a001c12a806b15ea000c57b800d15e20fbc0498557001235bc57340098016001c002825500d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20655 : (runProg 6 (evenMask 217) (s20655,get4 s20655 0) p20655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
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
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h68 h78 h85 h98 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z5977 u4 4) u21 21) u68 68) u85 85)
  have u89 := (R (R (R (R Z5978 u4 4) u21 21) u68 68) u85 85)
  have u59 := (R (R (R (R Z5979 u4 4) u21 21) u68 68) u85 85)
  have u123 := (R (R (R (R Z5980 u4 4) u21 21) u68 68) u85 85)
  have u34 := (R (R (R (R (R Z6808 u4 4) u21 21) u68 68) u85 85) u98 98)
  have u40 := (R (R (R (R (R Z6810 u4 4) u21 21) u68 68) u85 85) u104 104)
  have u44 := (R (R (R (R (R Z6811 u4 4) u21 21) u68 68) u85 85) u108 108)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u36 := (R u44 (R u40 (R u34 Z1829 34) 40) 44)
  have u38 := (R u40 (R u37 (R u34 Z1906 34) 37) 40)
  have good : Claims4 f s20655 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4264,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1041 u68 68),Z5463,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u37 Z1971 37),Z7047,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z4504,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨(R Z1328 u25 25),(R Z5760 u36 36),(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2342,(R (R Z7417 u21 21) u85 85),Z2342,Z2342⟩,Z3291⟩,⟨⟨Z681,(R Z5058 u78 78),Z681,Z681⟩,⟨Z1505,(R (R (R (R Z6751 u4 4) u21 21) u68 68) u85 85),Z1505,Z1505⟩,Z2554,Z3595⟩,⟨⟨(R Z828 u72 72),(R Z5181 u78 78),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1641,(R (R Z6875 u4 4) u68 68),Z1641,Z1641⟩,Z2824,Z3873⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4320,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1135,Z5494,Z1135,Z1135⟩,⟨Z2117,(R (R Z7104 u21 21) u85 85),Z2117,Z2117⟩,Z3181⟩,⟨⟨Z499,(R Z4560 u36 36),Z499,Z499⟩,⟨(R u27 Z1363 27),Z5796,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2388,(R (R Z7567 u21 21) u85 85),Z2388,Z2388⟩,Z3309⟩,⟨⟨Z728,(R Z5089 u78 78),Z728,Z728⟩,⟨Z1527,(R (R Z6775 u4 4) u68 68),Z1527,Z1527⟩,(R Z2618 u59 59),Z3642⟩,⟨⟨Z914,(R Z5276 u36 36),Z914,Z914⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6911,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u120 Z2896 120),Z4076⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4364,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1180,(R Z5616 u36 36),Z1180,Z1180⟩,⟨Z2207,Z7196,Z2207,Z2207⟩,Z3201⟩,⟨⟨(R u91 Z557 91),Z4612,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1399 27),Z5861,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2432,Z7702,Z2432,Z2432⟩,Z3441⟩,⟨⟨Z764,(R Z5116 u78 78),Z764,Z764⟩,⟨(R u27 Z1554 27),(R (R Z6800 u4 4) u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u120 Z2678 120),Z3750⟩,⟨⟨(R u27 Z941 27),Z5357,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z6944,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4436,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1212,Z5692,Z1212,Z1212⟩,⟨Z2276,(R (R Z7328 u21 21) u85 85),Z2276,Z2276⟩,(R Z3260 u123 123)⟩,⟨⟨Z640,Z4674,Z640,Z640⟩,⟨Z1450,(R (R Z6731 u4 4) u68 68),Z1450,Z1450⟩,(R u44 (R u40 Z2453 40) 44),Z3542⟩,⟨⟨(R u8 Z786 8),(R (R Z5156 u36 36) u78 78),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u91 Z1592 91),(R (R Z6825 u4 4) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 Z2738 101),Z3818⟩,⟨⟨Z1011,Z5406,Z1011,Z1011⟩,⟨(R u101 Z1898 101),Z6988,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2978 121),(R Z4188 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4280,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,(R Z5468 u36 36),Z1108,Z1108⟩,⟨(R u101 Z1996 101),Z7062,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z450 65),Z4512,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1332 u25 25),(R Z5772 u36 36),(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨(R Z2351 u38 38),Z7438,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u120 Z3295 120)⟩,⟨⟨Z685,(R Z5067 u78 78),Z685,Z685⟩,⟨Z1509,(R (R Z6758 u4 4) u68 68),Z1509,Z1509⟩,Z2563,Z3614⟩,⟨⟨(R u65 Z859 65),(R Z5191 u78 78),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1649,Z6884,Z1649,Z1649⟩,(R Z2831 u56 56),Z3880⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z4332 u36 36),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1139,Z5507,Z1139,Z1139⟩,⟨(R u44 (R u34 Z2132 34) 44),Z7127,(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,Z3186⟩,⟨⟨(R Z507 u78 78),(R Z4572 u36 36),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1379 91),Z5805,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2403,(R (R Z7577 u21 21) u85 85),Z2403,Z2403⟩,Z3337⟩,⟨⟨Z739,(R Z5093 u78 78),Z739,Z739⟩,⟨Z1533,(R (R (R (R Z6780 u4 4) u21 21) u68 68) u85 85),Z1533,Z1533⟩,(R Z2644 u123 123),Z3666⟩,⟨⟨Z923,Z5296,Z923,Z923⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6921,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,(R u120 (R Z2906 u104 104) 120),Z4096⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4380,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1194,Z5673,Z1194,Z1194⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7222 u21 21) u85 85),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z3205⟩,⟨⟨Z577,Z4626,Z577,Z577⟩,⟨(R u27 Z1403 27),(R (R Z6715 u4 4) u68 68),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u40 Z2437 40),Z7720,(R u40 Z2437 40),(R u40 Z2437 40)⟩,Z3456⟩,⟨⟨Z771,(R (R Z5128 u36 36) u78 78),Z771,Z771⟩,⟨(R u27 Z1564 27),(R (R Z6805 u4 4) u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u120 Z2686 120),Z3780⟩,⟨⟨(R u91 Z967 91),(R Z5375 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1879 37),Z6953,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2949 57),(R Z4154 u78 78)⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4460,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1229,Z5697,Z1229,Z1229⟩,⟨(R u37 Z2290 37),Z7349,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3265⟩,⟨⟨(R Z668 u78 78),Z4686,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨Z1476,(R (R (R (R Z6735 u4 4) u21 21) u68 68) u85 85),Z1476,Z1476⟩,Z2477,Z3568⟩,⟨⟨(R u8 Z792 8),(R Z5163 u78 78),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1606,(R (R Z6833 u4 4) u68 68),Z1606,Z1606⟩,(R (R Z2774 u38 38) u56 56),Z3833⟩,⟨⟨Z1016,Z5411,Z1016,Z1016⟩,⟨(R u101 Z1903 101),Z7004,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2982 121),Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4290,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1113,Z5478,Z1113,Z1113⟩,⟨(R u101 Z2000 101),Z7071,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z3155⟩,⟨⟨Z472,Z4528,Z472,Z472⟩,⟨Z1350,(R Z5777 u36 36),Z1350,Z1350⟩,⟨Z2367,(R (R Z7489 u21 21) u85 85),Z2367,Z2367⟩,(R u120 Z3301 120)⟩,⟨⟨Z689,(R Z5076 u78 78),Z689,Z689⟩,⟨Z1513,(R (R Z6763 u4 4) u68 68),Z1513,Z1513⟩,(R Z2590 u98 98),Z3619⟩,⟨⟨Z894,Z5213,Z894,Z894⟩,⟨Z1653,Z6889,Z1653,Z1653⟩,(R u120 Z2842 120),Z3886⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4342,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1144 u85 85),(R Z5548 u36 36),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2164 u98 98) u108 108),Z7162,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,Z3193⟩,⟨⟨(R u27 Z522 27),(R Z4584 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1388 91),Z5840,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2415,(R (R Z7586 u21 21) u85 85),Z2415,Z2415⟩,Z3376⟩,⟨⟨Z752,(R Z5099 u78 78),Z752,Z752⟩,⟨Z1541,(R (R Z6787 u4 4) u68 68),Z1541,Z1541⟩,Z2649,Z3691⟩,⟨⟨Z929,Z5321,Z929,Z929⟩,⟨(R (R Z1788 u33 33) u36 36),Z6932,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R u57 Z2915 57),(R Z4124 u78 78)⟩⟩,⟨⟨⟨Z247,Z4398,Z247,Z247⟩,⟨(R Z1198 u85 85),Z5678,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2227 44),Z7280,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3211⟩,⟨⟨Z603,Z4650,Z603,Z603⟩,⟨(R u91 Z1423 91),(R (R Z6719 u4 4) u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u40 Z2443 40),Z7785,(R u40 Z2443 40),(R u40 Z2443 40)⟩,Z3508⟩,⟨⟨Z775,(R Z5135 u78 78),Z775,Z775⟩,⟨(R u27 Z1571 27),(R (R (R (R Z6812 u4 4) u21 21) u68 68) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u120 Z2692 120),Z3789⟩,⟨⟨(R u91 Z977 91),(R Z5380 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1889 101),(R (R Z6962 u21 21) u85 85),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2953 57),(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u8 Z356 8),(R Z4476 u36 36),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u120 Z1236 120),(R Z5711 u36 36),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u101 Z2310 101),Z7385,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3271⟩,⟨⟨Z673,Z4700,Z673,Z673⟩,⟨(R Z1496 u89 89),(R (R Z6742 u4 4) u68 68),(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u57 Z2490 57),Z3574⟩,⟨⟨(R u8 Z797 8),(R Z5171 u78 78),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1628,(R (R Z6851 u4 4) u68 68),Z1628,Z1628⟩,(R u120 Z2781 120),Z3858⟩,⟨⟨Z1028,Z5425,Z1028,Z1028⟩,⟨(R u101 Z1941 101),Z7022,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z3093,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4308,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1121,Z5488,Z1121,Z1121⟩,⟨Z2064,Z7092,Z2064,Z2064⟩,Z3174⟩,⟨⟨Z481,Z4544,Z481,Z481⟩,⟨(R Z1355 u89 89),(R Z5782 u36 36),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2379 u78 78),(R (R Z7498 u21 21) u85 85),(R Z2379 u78 78),(R Z2379 u78 78)⟩,(R u120 Z3305 120)⟩,⟨⟨Z694,(R Z5082 u78 78),Z694,Z694⟩,⟨Z1517,(R (R Z6768 u4 4) u68 68),Z1517,Z1517⟩,Z2594,Z3635⟩,⟨⟨Z901,Z5219,Z901,Z901⟩,⟨Z1657,Z6902,Z1657,Z1657⟩,(R u120 Z2887 120),Z4060⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4352,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1154,Z5587,Z1154,Z1154⟩,⟨(R Z2168 u98 98),Z7176,(R Z2168 u98 98),(R Z2168 u98 98)⟩,Z3197⟩,⟨⟨(R u91 Z546 91),Z4594,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1395 27),Z5854,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2427,(R (R Z7603 u21 21) u85 85),Z2427,Z2427⟩,Z3393⟩,⟨⟨Z758,(R Z5109 u78 78),Z758,Z758⟩,⟨(R Z1550 u78 78),(R (R Z6792 u4 4) u68 68),(R Z1550 u78 78),(R Z1550 u78 78)⟩,(R (R Z2670 u36 36) u56 56),Z3742⟩,⟨⟨Z933,Z5334,Z933,Z933⟩,⟨Z1814,Z6937,Z1814,Z1814⟩,(R u121 Z2933 121),(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),Z4416,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u8 Z1204 8),Z5687,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u44 Z2235 44),Z7303,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3245⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4664,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u91 Z1427 91),(R (R Z6726 u4 4) u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2448 44),Z7794,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3531⟩,⟨⟨(R u8 Z779 8),(R (R Z5151 u36 36) u78 78),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u91 Z1585 91),(R (R (R (R Z6816 u4 4) u21 21) u68 68) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u37 Z2703 37),Z3811⟩,⟨⟨Z985,Z5398,Z985,Z985⟩,⟨(R u101 Z1893 101),Z6976,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2974 121),(R Z4181 u78 78)⟩⟩,⟨⟨⟨(R u8 Z367 8),Z4486,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u120 Z1245 120),(R Z5754 u36 36),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u101 Z2317 101),Z7400,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3280⟩,⟨⟨Z677,Z4732,Z677,Z677⟩,⟨Z1501,(R (R Z6747 u4 4) u68 68),Z1501,Z1501⟩,(R u121 Z2529 121),Z3579⟩,⟨⟨Z822,(R Z5176 u78 78),Z822,Z822⟩,⟨Z1632,(R (R Z6870 u4 4) u68 68),Z1632,Z1632⟩,Z2797,Z3862⟩,⟨⟨Z1037,Z5443,Z1037,Z1037⟩,⟨(R u40 (R u37 Z1960 37) 40),Z7032,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,(R (R Z3102 u108 108) u123 123),Z4244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4272,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1095,(R Z5464 u36 36),Z1095,Z1095⟩,⟨(R u37 Z1972 37),Z7053,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u1 Z411 1),Z4506,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1329 u25 25),(R Z5767 u36 36),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2345,(R (R Z7419 u21 21) u85 85),Z2345,Z2345⟩,(R u120 Z3292 120)⟩,⟨⟨Z682,(R Z5064 u78 78),Z682,Z682⟩,⟨Z1506,(R (R Z6752 u4 4) u68 68),Z1506,Z1506⟩,(R u34 Z2557 34),Z3596⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z5182 u78 78),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1642,(R (R Z6876 u4 4) u68 68),Z1642,Z1642⟩,(R Z2827 u56 56),Z3874⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4322,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1136,Z5496,Z1136,Z1136⟩,⟨(R u34 Z2126 34),Z7112,(R u34 Z2126 34),(R u34 Z2126 34)⟩,Z3182⟩,⟨⟨Z500,(R Z4564 u36 36),Z500,Z500⟩,⟨(R u27 Z1365 27),Z5797,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2389,(R (R Z7572 u21 21) u85 85),Z2389,Z2389⟩,(R u120 Z3310 120)⟩,⟨⟨Z729,(R Z5090 u78 78),Z729,Z729⟩,⟨Z1528,(R (R Z6776 u4 4) u68 68),Z1528,Z1528⟩,Z2630,Z3645⟩,⟨⟨Z918,Z5278,Z918,Z918⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6917,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,(R u120 Z2898 120),Z4080⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4366,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1182,(R Z5667 u36 36),Z1182,Z1182⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7202 u21 21) u85 85),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z3202⟩,⟨⟨Z560,Z4614,Z560,Z560⟩,⟨(R u27 Z1400 27),Z5866,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2433,Z7703,Z2433,Z2433⟩,Z3446⟩,⟨⟨Z765,(R (R Z5117 u36 36) u78 78),Z765,Z765⟩,⟨(R u27 Z1558 27),(R (R Z6801 u4 4) u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u120 Z2680 120),Z3754⟩,⟨⟨(R u27 Z945 27),Z5360,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R Z6946 u21 21) u85 85),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,Z2946,(R Z4148 u78 78)⟩⟩,⟨⟨⟨Z326,Z4444,Z326,Z326⟩,⟨(R u8 Z1213 8),Z5693,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z2278 37),(R (R Z7329 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3262 u123 123)⟩,⟨⟨Z643,Z4676,Z643,Z643⟩,⟨Z1457,(R (R Z6732 u4 4) u68 68),Z1457,Z1457⟩,Z2464,Z3563⟩,⟨⟨(R u8 Z788 8),(R Z5158 u78 78),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u91 Z1596 91),(R (R Z6826 u4 4) u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2753,Z3823⟩,⟨⟨(R Z1013 u4 4),Z5407,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1899 101),Z6990,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2979 121),Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4284,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1110,(R Z5470 u36 36),Z1110,Z1110⟩,⟨(R u101 Z1997 101),Z7067,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z455 u89 89),(R Z4516 u36 36),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1344,(R Z5773 u36 36),Z1344,Z1344⟩,⟨(R Z2353 u38 38),Z7440,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u120 Z3298 120)⟩,⟨⟨Z686,(R Z5070 u78 78),Z686,Z686⟩,⟨Z1510,(R (R Z6759 u4 4) u68 68),Z1510,Z1510⟩,Z2580,Z3615⟩,⟨⟨(R u65 Z866 65),(R Z5192 u78 78),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1650,Z6885,Z1650,Z1650⟩,(R u120 Z2837 120),Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4334,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,Z5508,Z1140,Z1140⟩,⟨(R u34 Z2135 34),Z7139,(R u34 Z2135 34),(R u34 Z2135 34)⟩,Z3187⟩,⟨⟨(R Z510 u78 78),(R Z4578 u36 36),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1380 91),Z5814,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2404,(R (R Z7579 u21 21) u85 85),Z2404,Z2404⟩,Z3339⟩,⟨⟨Z745,(R Z5095 u78 78),Z745,Z745⟩,⟨Z1535,(R (R Z6781 u4 4) u68 68),Z1535,Z1535⟩,(R Z2645 u123 123),Z3668⟩,⟨⟨Z924,Z5310,Z924,Z924⟩,⟨Z1765,Z6926,Z1765,Z1765⟩,(R u120 Z2907 120),Z4098⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4384 u36 36),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1195 u85 85),Z5674,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2222 u123 123),(R (R Z7225 u21 21) u85 85),(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3206⟩,⟨⟨(R u44 Z578 44),Z4638,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u27 Z1404 27),(R (R Z6716 u4 4) u68 68),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2438,Z7721,Z2438,Z2438⟩,Z3460⟩,⟨⟨Z772,(R Z5129 u78 78),Z772,Z772⟩,⟨(R u27 Z1565 27),(R (R (R (R Z6806 u4 4) u21 21) u68 68) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2688,Z3783⟩,⟨⟨(R u91 Z970 91),(R Z5376 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1880 37),Z6956,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2950 57),(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4464,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u120 Z1231 120),Z5700,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u37 Z2291 37),Z7350,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3267⟩,⟨⟨(R Z669 u78 78),Z4688,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1483,(R (R Z6736 u4 4) u68 68),Z1483,Z1483⟩,(R (R Z2482 u104 104) u108 108),Z3569⟩,⟨⟨Z793,(R Z5164 u78 78),Z793,Z793⟩,⟨Z1621,(R (R Z6834 u4 4) u68 68),Z1621,Z1621⟩,(R (R Z2776 u38 38) u56 56),Z3835⟩,⟨⟨Z1019,Z5415,Z1019,Z1019⟩,⟨(R u101 Z1904 101),Z7006,(R u101 Z1904 101),(R u101 Z1904 101)⟩,Z3052,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4292,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,Z5479,Z1114,Z1114⟩,⟨(R Z2009 u104 104),(R (R Z7082 u21 21) u85 85),(R Z2009 u104 104),(R Z2009 u104 104)⟩,Z3158⟩,⟨⟨Z475,Z4530,Z475,Z475⟩,⟨Z1352,(R Z5778 u36 36),Z1352,Z1352⟩,⟨Z2376,(R (R Z7490 u21 21) u85 85),Z2376,Z2376⟩,Z3302⟩,⟨⟨Z690,(R (R Z5078 u36 36) u78 78),Z690,Z690⟩,⟨Z1514,(R (R Z6765 u4 4) u68 68),Z1514,Z1514⟩,(R Z2591 u98 98),Z3620⟩,⟨⟨Z896,Z5214,Z896,Z896⟩,⟨Z1654,Z6890,Z1654,Z1654⟩,Z2845,Z3891⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4344,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1145 u85 85),(R Z5550 u36 36),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2165 u98 98) u108 108),Z7167,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,Z3194⟩,⟨⟨(R u27 Z531 27),(R Z4586 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1390 91),Z5841,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2417,(R (R Z7587 u21 21) u85 85),Z2417,Z2417⟩,Z3378⟩,⟨⟨Z753,(R Z5100 u78 78),Z753,Z753⟩,⟨Z1544,(R (R Z6788 u4 4) u68 68),Z1544,Z1544⟩,Z2651,Z3692⟩,⟨⟨Z930,Z5322,Z930,Z930⟩,⟨Z1799,(R (R Z6933 u21 21) u85 85),Z1799,Z1799⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R Z4126 u78 78)⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4400,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1200 u85 85),Z5679,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2229 44),(R (R Z7294 u21 21) u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3219⟩,⟨⟨(R Z612 u68 68),Z4652,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1424 91),(R (R Z6720 u4 4) u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u40 Z2444 40),Z7786,(R u40 Z2444 40),(R u40 Z2444 40)⟩,Z3510⟩,⟨⟨Z776,(R (R Z5148 u36 36) u78 78),Z776,Z776⟩,⟨(R u27 Z1572 27),(R (R (R (R Z6813 u4 4) u21 21) u68 68) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2693,Z3792⟩,⟨⟨(R u91 Z979 91),(R Z5381 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1890 101),(R (R Z6965 u21 21) u85 85),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2955 57),(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u40 (R u8 Z357 8) 40),Z4478,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1238,(R Z5714 u36 36),Z1238,Z1238⟩,⟨(R u101 Z2311 101),Z7386,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3274⟩,⟨⟨Z674,Z4704,Z674,Z674⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z6743 u4 4) u68 68),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R u57 Z2499 57),Z3575⟩,⟨⟨Z809,(R Z5172 u78 78),Z809,Z809⟩,⟨Z1629,(R (R Z6853 u4 4) u68 68),Z1629,Z1629⟩,(R u120 Z2790 120),Z3859⟩,⟨⟨Z1030,Z5428,Z1030,Z1030⟩,⟨(R (R Z1957 u98 98) u104 104),Z7023,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,(R (R Z3099 u108 108) u123 123),Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4312,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1132,Z5491,Z1132,Z1132⟩,⟨(R u57 Z2067 57),(R (R Z7095 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3178⟩,⟨⟨Z484,Z4548,Z484,Z484⟩,⟨(R Z1356 u89 89),(R Z5786 u36 36),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2380 u78 78),Z7506,(R Z2380 u78 78),(R Z2380 u78 78)⟩,Z3306⟩,⟨⟨Z695,(R Z5083 u78 78),Z695,Z695⟩,⟨Z1519,(R (R Z6770 u4 4) u68 68),Z1519,Z1519⟩,Z2595,Z3637⟩,⟨⟨Z908,Z5221,Z908,Z908⟩,⟨Z1658,(R (R Z6904 u21 21) u85 85),Z1658,Z1658⟩,(R u120 Z2889 120),Z4064⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4358,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1169 u21 21),(R Z5588 u36 36),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z2169 u98 98) u108 108),Z7177,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,Z3198⟩,⟨⟨(R u91 Z548 91),Z4596,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1396 27),Z5855,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2429,(R (R Z7620 u21 21) u85 85),Z2429,Z2429⟩,Z3417⟩,⟨⟨Z759,(R Z5112 u78 78),Z759,Z759⟩,⟨(R Z1551 u78 78),(R (R (R (R Z6793 u4 4) u21 21) u68 68) u85 85),(R Z1551 u78 78),(R Z1551 u78 78)⟩,(R (R Z2673 u36 36) u56 56),Z3743⟩,⟨⟨Z934,(R Z5353 u36 36),Z934,Z934⟩,⟨Z1817,Z6940,Z1817,Z1817⟩,(R u121 Z2939 121),(R Z4136 u78 78)⟩⟩,⟨⟨⟨(R Z296 u72 72),Z4420,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1206,Z5688,Z1206,Z1206⟩,⟨(R u44 Z2236 44),Z7309,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3257⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4666,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1428 91),(R (R Z6728 u4 4) u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u40 Z2449 40),Z7795,(R u40 Z2449 40),(R u40 Z2449 40)⟩,Z3536⟩,⟨⟨Z780,(R (R Z5152 u36 36) u78 78),Z780,Z780⟩,⟨(R u91 Z1586 91),(R (R (R (R Z6817 u4 4) u21 21) u68 68) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 Z2714 37),Z3813⟩,⟨⟨Z989,Z5400,Z989,Z989⟩,⟨(R u101 Z1894 101),Z6978,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2975 121),(R Z4182 u78 78)⟩⟩,⟨⟨⟨(R u40 (R u8 Z368 8) 40),Z4488,(R u40 (R u8 Z368 8) 40),(R u40 (R u8 Z368 8) 40)⟩,⟨(R Z1248 u72 72),(R Z5755 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2322 101),Z7408,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3283⟩,⟨⟨Z678,Z4945,Z678,Z678⟩,⟨Z1502,(R (R Z6748 u4 4) u68 68),Z1502,Z1502⟩,Z2541,Z3589⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z5177 u78 78),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1634,(R (R Z6871 u4 4) u68 68),Z1634,Z1634⟩,Z2804,Z3864⟩,⟨⟨(R Z1038 u68 68),Z5445,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u40 (R u37 Z1961 37) 40),Z7037,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,(R (R Z3103 u108 108) u123 123),Z4250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4276 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1106,(R Z5466 u36 36),Z1106,Z1106⟩,⟨(R u37 Z1973 37),Z7056,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z437 65),Z4508,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1330 u25 25),(R Z5769 u36 36),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2348,Z7428,Z2348,Z2348⟩,Z3293⟩,⟨⟨Z683,(R Z5065 u78 78),Z683,Z683⟩,⟨Z1507,(R (R Z6753 u4 4) u68 68),Z1507,Z1507⟩,(R u34 Z2558 34),Z3603⟩,⟨⟨(R u1 Z833 1),(R Z5184 u78 78),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1646,(R (R Z6881 u4 4) u68 68),Z1646,Z1646⟩,(R Z2829 u56 56),Z3875⟩⟩,⟨⟨⟨Z35,Z4324,Z35,Z35⟩,⟨Z1137,Z5498,Z1137,Z1137⟩,⟨(R u44 (R u34 Z2128 34) 44),Z7119,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,Z3183⟩,⟨⟨Z501,(R Z4566 u36 36),Z501,Z501⟩,⟨(R u27 Z1374 27),Z5799,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2392,(R (R Z7575 u21 21) u85 85),Z2392,Z2392⟩,Z3313⟩,⟨⟨Z735,(R Z5091 u78 78),Z735,Z735⟩,⟨Z1530,(R (R Z6777 u4 4) u68 68),Z1530,Z1530⟩,(R Z2641 u123 123),Z3661⟩,⟨⟨Z920,Z5282,Z920,Z920⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R Z6919 u21 21) u85 85),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,(R u120 Z2900 120),(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4368,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1184,(R Z5670 u36 36),Z1184,Z1184⟩,⟨(R (R Z2219 u108 108) u123 123),Z7203,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z3203⟩,⟨⟨Z565,Z4620,Z565,Z565⟩,⟨(R u27 Z1401 27),(R (R Z6713 u4 4) u68 68),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2434,Z7704,Z2434,Z2434⟩,Z3449⟩,⟨⟨Z768,(R Z5121 u78 78),Z768,Z768⟩,⟨(R u27 Z1559 27),(R (R Z6803 u4 4) u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u120 Z2684 120),Z3756⟩,⟨⟨(R u27 Z954 27),Z5361,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z6947,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,(R u57 Z2947 57),(R (R Z4150 u36 36) u78 78)⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4446,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u8 Z1215 8),Z5695,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z2285 37),Z7337,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3263 u123 123)⟩,⟨⟨(R Z665 u78 78),Z4682,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z6733 u4 4) u68 68),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2465,Z3564⟩,⟨⟨Z789,(R Z5159 u78 78),Z789,Z789⟩,⟨(R u91 Z1597 91),(R (R Z6827 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2758,Z3824⟩,⟨⟨(R Z1014 u4 4),Z5409,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1901 101),Z6991,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2980 121),Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4286,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1111,(R Z5472 u36 36),Z1111,Z1111⟩,⟨(R u101 Z1998 101),(R (R Z7069 u21 21) u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z459,Z4520,Z459,Z459⟩,⟨Z1345,(R Z5774 u36 36),Z1345,Z1345⟩,⟨(R Z2354 u38 38),Z7455,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u120 Z3299 120)⟩,⟨⟨Z687,(R Z5071 u78 78),Z687,Z687⟩,⟨Z1511,(R (R Z6761 u4 4) u68 68),Z1511,Z1511⟩,(R Z2588 u98 98),Z3616⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5199,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1651,Z6887,Z1651,Z1651⟩,(R u120 Z2839 120),Z3882⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4336,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1141,Z5525,Z1141,Z1141⟩,⟨(R u34 Z2137 34),Z7140,(R u34 Z2137 34),(R u34 Z2137 34)⟩,Z3188⟩,⟨⟨Z512,(R Z4580 u36 36),Z512,Z512⟩,⟨(R u91 Z1381 91),Z5816,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2406,(R (R Z7583 u21 21) u85 85),Z2406,Z2406⟩,Z3341⟩,⟨⟨Z749,(R Z5096 u78 78),Z749,Z749⟩,⟨Z1537,(R (R Z6782 u4 4) u68 68),Z1537,Z1537⟩,(R Z2646 u123 123),Z3689⟩,⟨⟨Z926,(R Z5317 u36 36),Z926,Z926⟩,⟨(R (R Z1786 u33 33) u36 36),Z6927,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R u120 (R Z2908 u104 104) 120),Z4112⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4388,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1196 u85 85),Z5675,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2224 44),Z7232,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3208⟩,⟨⟨(R Z586 u4 4),Z4640,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u91 Z1421 91),(R (R Z6717 u4 4) u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2439,Z7782,Z2439,Z2439⟩,Z3465⟩,⟨⟨Z773,(R Z5131 u78 78),Z773,Z773⟩,⟨(R u27 Z1566 27),(R (R (R (R Z6807 u4 4) u21 21) u68 68) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u120 Z2690 120),Z3784⟩,⟨⟨(R u91 Z971 91),(R Z5377 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1885 37),(R (R Z6959 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2951 57),(R Z4160 u78 78)⟩⟩,⟨⟨⟨Z352,Z4468,Z352,Z352⟩,⟨Z1232,Z5705,Z1232,Z1232⟩,⟨(R u101 Z2304 101),Z7351,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3268⟩,⟨⟨Z670,Z4690,Z670,Z670⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z6737 u4 4) u68 68),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R (R Z2486 u104 104) u108 108),Z3570⟩,⟨⟨(R u8 Z794 8),(R Z5165 u78 78),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1622,(R (R Z6835 u4 4) u68 68),Z1622,Z1622⟩,(R (R Z2777 u38 38) u56 56),Z3841⟩,⟨⟨Z1022,Z5416,Z1022,Z1022⟩,⟨(R u101 Z1939 101),Z7007,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u44 Z3069 44),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4302,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1115,Z5481,Z1115,Z1115⟩,⟨(R u40 (R u8 Z2020 8) 40),Z7084,(R u40 (R u8 Z2020 8) 40),(R u40 (R u8 Z2020 8) 40)⟩,Z3172⟩,⟨⟨Z478,Z4532,Z478,Z478⟩,⟨Z1353,(R Z5780 u36 36),Z1353,Z1353⟩,⟨(R Z2377 u78 78),(R (R Z7495 u21 21) u85 85),(R Z2377 u78 78),(R Z2377 u78 78)⟩,Z3303⟩,⟨⟨Z691,(R Z5079 u78 78),Z691,Z691⟩,⟨Z1515,(R (R (R (R Z6766 u4 4) u21 21) u68 68) u85 85),Z1515,Z1515⟩,(R Z2592 u98 98),Z3632⟩,⟨⟨Z897,Z5215,Z897,Z897⟩,⟨Z1655,Z6892,Z1655,Z1655⟩,Z2858,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4346,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1146 u85 85),Z5557,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2166 u108 108),Z7173,(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z3195⟩,⟨⟨(R u91 Z541 91),(R Z4588 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5845,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2418,(R (R Z7600 u21 21) u85 85),Z2418,Z2418⟩,Z3380⟩,⟨⟨Z754,(R Z5106 u78 78),Z754,Z754⟩,⟨(R Z1547 u78 78),(R (R Z6790 u4 4) u68 68),(R Z1547 u78 78),(R Z1547 u78 78)⟩,Z2656,Z3694⟩,⟨⟨Z931,Z5324,Z931,Z931⟩,⟨Z1801,Z6934,Z1801,Z1801⟩,(R u121 Z2931 121),(R Z4128 u78 78)⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4404,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1201,Z5680,Z1201,Z1201⟩,⟨(R u44 Z2230 44),Z7296,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R Z3233 u59 59)⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4656,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u91 Z1425 91),(R (R Z6722 u4 4) u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 (R u40 Z2446 40) 44),Z7788,(R u44 (R u40 Z2446 40) 44),(R u44 (R u40 Z2446 40) 44)⟩,Z3512⟩,⟨⟨Z777,(R (R Z5149 u36 36) u78 78),Z777,Z777⟩,⟨(R u91 Z1580 91),(R (R (R (R Z6814 u4 4) u21 21) u68 68) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2697,Z3799⟩,⟨⟨(R u91 Z980 91),Z5383,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1891 101),(R (R Z6967 u21 21) u85 85),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2956 57),(R Z4178 u78 78)⟩⟩,⟨⟨⟨(R u40 (R u8 Z362 8) 40),Z4480,(R u40 (R u8 Z362 8) 40),(R u40 (R u8 Z362 8) 40)⟩,⟨(R u120 Z1240 120),(R Z5716 u36 36),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u101 Z2313 101),Z7387,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3276⟩,⟨⟨Z675,Z4724,Z675,Z675⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z6745 u4 4) u68 68),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R u121 Z2516 121),Z3577⟩,⟨⟨Z810,(R Z5173 u78 78),Z810,Z810⟩,⟨Z1630,(R (R Z6854 u4 4) u68 68),Z1630,Z1630⟩,(R u120 Z2792 120),Z3860⟩,⟨⟨Z1033,Z5431,Z1033,Z1033⟩,⟨Z1958,Z7024,Z1958,Z1958⟩,(R Z3100 u123 123),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4316,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1133,Z5492,Z1133,Z1133⟩,⟨(R u121 Z2093 121),(R (R Z7096 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3179⟩,⟨⟨Z488,Z4552,Z488,Z488⟩,⟨(R Z1357 u89 89),(R Z5787 u36 36),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R Z2381 u78 78),Z7516,(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u120 Z3307 120)⟩,⟨⟨Z697,(R Z5085 u78 78),Z697,Z697⟩,⟨Z1520,(R (R Z6773 u4 4) u68 68),Z1520,Z1520⟩,Z2600,Z3639⟩,⟨⟨Z909,Z5249,Z909,Z909⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6905,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u120 Z2892 120),Z4068⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4360,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1170 u21 21),(R Z5611 u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2170,Z7182,Z2170,Z2170⟩,Z3199⟩,⟨⟨(R u91 Z550 91),Z4598,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1397 27),Z5856,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2430,Z7699,Z2430,Z2430⟩,Z3432⟩,⟨⟨Z760,(R Z5113 u78 78),Z760,Z760⟩,⟨(R Z1552 u78 78),(R (R Z6794 u4 4) u68 68),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u120 Z2674 120),Z3746⟩,⟨⟨Z935,Z5354,Z935,Z935⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6941,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,(R u121 Z2940 121),(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),Z4428,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u8 Z1207 8),Z5690,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u44 Z2239 44),(R (R Z7321 u21 21) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R Z3258 u123 123)⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4668,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u91 Z1429 91),(R (R Z6729 u4 4) u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u40 Z2450 40),Z7836,(R u40 Z2450 40),(R u40 Z2450 40)⟩,Z3538⟩,⟨⟨Z783,(R (R Z5154 u36 36) u78 78),Z783,Z783⟩,⟨(R u91 Z1590 91),(R (R Z6820 u4 4) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u101 Z2732 101),Z3814⟩,⟨⟨Z1002,Z5401,Z1002,Z1002⟩,⟨(R u101 Z1895 101),Z6983,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2976 121),(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u40 (R u8 Z369 8) 40),Z4490,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1307,(R Z5758 u36 36),Z1307,Z1307⟩,⟨Z2329,(R (R Z7412 u21 21) u85 85),Z2329,Z2329⟩,(R Z3288 u56 56)⟩,⟨⟨Z679,(R Z5020 u36 36),Z679,Z679⟩,⟨Z1503,(R (R Z6749 u4 4) u68 68),Z1503,Z1503⟩,(R u34 Z2547 34),Z3591⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z5178 u78 78),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1635,(R (R Z6872 u4 4) u68 68),Z1635,Z1635⟩,Z2806,Z3866⟩,⟨⟨(R Z1039 u68 68),Z5447,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u40 (R u37 Z1962 37) 40),Z7038,(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,(R u57 Z3106 57),Z4252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4278,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1107,(R Z5467 u36 36),Z1107,Z1107⟩,⟨(R u101 Z1995 101),Z7057,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z443 65),Z4510,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1331 u25 25),(R Z5771 u36 36),(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R Z2350 u38 38),Z7435,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3294⟩,⟨⟨Z684,(R Z5066 u78 78),Z684,Z684⟩,⟨Z1508,(R (R Z6755 u4 4) u68 68),Z1508,Z1508⟩,(R u34 Z2560 34),Z3613⟩,⟨⟨(R u1 Z840 1),(R Z5190 u78 78),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1648,(R (R Z6882 u4 4) u68 68),Z1648,Z1648⟩,(R Z2830 u56 56),Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4328,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1138,Z5506,Z1138,Z1138⟩,⟨(R u44 Z2130 44),Z7122,(R u44 Z2130 44),(R u44 Z2130 44)⟩,Z3184⟩,⟨⟨(R Z506 u78 78),(R Z4568 u36 36),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5800,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2401,(R (R Z7576 u21 21) u85 85),Z2401,Z2401⟩,Z3326⟩,⟨⟨Z737,(R (R Z5092 u36 36) u78 78),Z737,Z737⟩,⟨Z1531,(R (R Z6778 u4 4) u68 68),Z1531,Z1531⟩,(R Z2642 u123 123),Z3663⟩,⟨⟨Z922,Z5283,Z922,Z922⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z6920,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,(R u120 Z2903 120),Z4088⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4372,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1193,(R Z5671 u36 36),Z1193,Z1193⟩,⟨(R (R Z2220 u108 108) u123 123),Z7209,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z3204⟩,⟨⟨Z566,Z4624,Z566,Z566⟩,⟨(R u27 Z1402 27),(R (R Z6714 u4 4) u68 68),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2435,Z7719,Z2435,Z2435⟩,Z3452⟩,⟨⟨Z770,(R Z5127 u78 78),Z770,Z770⟩,⟨(R u27 Z1560 27),(R (R Z6804 u4 4) u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u120 Z2685 120),Z3763⟩,⟨⟨(R u91 Z964 91),(R Z5373 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z6948,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,(R u57 Z2948 57),(R (R Z4152 u36 36) u78 78)⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4448,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u8 Z1218 8),Z5696,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z2287 37),Z7347,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3264⟩,⟨⟨(R Z666 u78 78),Z4684,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R Z1470 u25 25),(R (R Z6734 u4 4) u68 68),(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2471,Z3566⟩,⟨⟨(R u8 Z791 8),(R Z5162 u78 78),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1598 91),(R (R Z6830 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2771,Z3830⟩,⟨⟨(R Z1015 u4 4),Z5410,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1902 101),Z7003,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2981 121),Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4288,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1112,Z5474,Z1112,Z1112⟩,⟨(R u101 Z1999 101),Z7070,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z471,Z4524,Z471,Z471⟩,⟨Z1347,(R Z5776 u36 36),Z1347,Z1347⟩,⟨(R Z2355 u38 38),Z7458,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3300⟩,⟨⟨Z688,(R Z5072 u78 78),Z688,Z688⟩,⟨Z1512,(R (R Z6762 u4 4) u68 68),Z1512,Z1512⟩,Z2589,Z3617⟩,⟨⟨Z883,Z5205,Z883,Z883⟩,⟨Z1652,(R (R Z6888 u21 21) u85 85),Z1652,Z1652⟩,(R u120 Z2841 120),Z3883⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4340,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1143 u85 85),Z5529,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2162,Z7142,Z2162,Z2162⟩,Z3192⟩,⟨⟨(R u27 Z518 27),(R Z4582 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1387 91),Z5821,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2414,(R (R Z7585 u21 21) u85 85),Z2414,Z2414⟩,Z3373⟩,⟨⟨Z751,(R Z5097 u78 78),Z751,Z751⟩,⟨Z1539,(R (R Z6784 u4 4) u68 68),Z1539,Z1539⟩,Z2647,Z3690⟩,⟨⟨Z927,Z5320,Z927,Z927⟩,⟨(R (R Z1787 u33 33) u36 36),Z6928,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R u120 (R Z2911 u104 104) 120),Z4120⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4396,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1197 u85 85),Z5677,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2226 44),Z7242,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3210⟩,⟨⟨Z592,Z4648,Z592,Z592⟩,⟨(R u91 Z1422 91),(R (R (R (R Z6718 u4 4) u21 21) u68 68) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 (R u40 Z2440 40) 44),Z7784,(R u44 (R u40 Z2440 40) 44),(R u44 (R u40 Z2440 40) 44)⟩,Z3495⟩,⟨⟨Z774,(R Z5132 u78 78),Z774,Z774⟩,⟨(R u27 Z1570 27),(R (R (R (R Z6809 u4 4) u21 21) u68 68) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u120 Z2691 120),Z3787⟩,⟨⟨(R u91 Z973 91),(R Z5379 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R Z6960 u21 21) u85 85),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,(R u57 Z2952 57),(R Z4162 u78 78)⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4472,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u120 Z1234 120),(R Z5710 u36 36),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u101 Z2307 101),Z7383,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3270⟩,⟨⟨Z672,Z4692,Z672,Z672⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z6739 u4 4) u68 68),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R (R Z2487 u104 104) u108 108),Z3572⟩,⟨⟨(R u8 Z795 8),(R Z5169 u78 78),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1627,(R (R Z6850 u4 4) u68 68),Z1627,Z1627⟩,(R (R Z2779 u38 38) u56 56),Z3854⟩,⟨⟨Z1026,Z5417,Z1026,Z1026⟩,⟨(R u101 Z1940 101),Z7008,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R Z3074 u59 59),(R Z4216 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4304,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1116 u21 21),Z5487,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),Z7091,(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56)⟩,Z3173⟩,⟨⟨Z480,Z4536,Z480,Z480⟩,⟨(R Z1354 u89 89),(R Z5781 u36 36),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R Z2378 u78 78),(R (R Z7497 u21 21) u85 85),(R Z2378 u78 78),(R Z2378 u78 78)⟩,(R u120 Z3304 120)⟩,⟨⟨Z692,(R Z5081 u78 78),Z692,Z692⟩,⟨Z1516,(R (R Z6767 u4 4) u68 68),Z1516,Z1516⟩,(R Z2593 u98 98),Z3633⟩,⟨⟨Z898,Z5216,Z898,Z898⟩,⟨Z1656,Z6901,Z1656,Z1656⟩,(R u120 Z2886 120),Z4056⟩⟩,⟨⟨⟨Z88,Z4348,Z88,Z88⟩,⟨Z1148,Z5574,Z1148,Z1148⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z7175 u21 21) u85 85),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,Z3196⟩,⟨⟨(R u91 Z544 91),Z4592,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1394,Z5850,Z1394,Z1394⟩,⟨Z2426,(R (R Z7602 u21 21) u85 85),Z2426,Z2426⟩,Z3390⟩,⟨⟨Z755,(R Z5108 u78 78),Z755,Z755⟩,⟨(R Z1549 u78 78),(R (R Z6791 u4 4) u68 68),(R Z1549 u78 78),(R Z1549 u78 78)⟩,Z2662,Z3696⟩,⟨⟨Z932,(R Z5330 u36 36),Z932,Z932⟩,⟨Z1813,Z6935,Z1813,Z1813⟩,(R u121 Z2932 121),(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),Z4412,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1202,Z5684,Z1202,Z1202⟩,⟨(R u44 Z2233 44),Z7301,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R Z3234 u59 59)⟩,⟨⟨(R Z614 u108 108),Z4662,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1426 91),(R (R Z6725 u4 4) u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2447 44),Z7789,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3515⟩,⟨⟨Z778,(R (R Z5150 u36 36) u78 78),Z778,Z778⟩,⟨(R u91 Z1584 91),(R (R (R (R Z6815 u4 4) u21 21) u68 68) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2700,Z3810⟩,⟨⟨(R u91 Z982 91),Z5388,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1892 101),(R (R Z6968 u21 21) u85 85),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2973 121),(R Z4180 u78 78)⟩⟩,⟨⟨⟨(R u40 (R u8 Z363 8) 40),Z4484,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u120 Z1242 120),Z5736,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u101 Z2316 101),(R (R Z7398 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3277⟩,⟨⟨Z676,Z4728,Z676,Z676⟩,⟨Z1500,(R (R Z6746 u4 4) u68 68),Z1500,Z1500⟩,(R u121 Z2525 121),Z3578⟩,⟨⟨Z813,(R Z5175 u78 78),Z813,Z813⟩,⟨Z1631,(R (R Z6869 u4 4) u68 68),Z1631,Z1631⟩,(R u120 Z2794 120),Z3861⟩,⟨⟨(R Z1036 u68 68),Z5432,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u40 (R u37 Z1959 37) 40),Z7031,(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,(R (R Z3101 u108 108) u123 123),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1134,Z5493,Z1134,Z1134⟩,⟨Z2112,(R (R Z7103 u21 21) u85 85),Z2112,Z2112⟩,Z3180⟩,⟨⟨Z489,(R Z4556 u36 36),Z489,Z489⟩,⟨(R Z1358 u89 89),(R Z5788 u36 36),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2382,Z7554,Z2382,Z2382⟩,(R u120 Z3308 120)⟩,⟨⟨Z724,(R Z5086 u78 78),Z724,Z724⟩,⟨Z1521,(R (R Z6774 u4 4) u68 68),Z1521,Z1521⟩,(R Z2616 u59 59),Z3641⟩,⟨⟨Z911,Z5251,Z911,Z911⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6906,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u120 Z2894 120),Z4072⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4362,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1173,(R Z5615 u36 36),Z1173,Z1173⟩,⟨(R u44 Z2175 44),Z7191,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3200⟩,⟨⟨(R u91 Z555 91),Z4610,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1398 27),Z5860,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2431,Z7700,Z2431,Z2431⟩,Z3437⟩,⟨⟨Z761,(R Z5115 u78 78),Z761,Z761⟩,⟨Z1553,(R (R Z6797 u4 4) u68 68),Z1553,Z1553⟩,Z2675,Z3749⟩,⟨⟨Z936,Z5356,Z936,Z936⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z6942,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,(R u121 Z2942 121),(R Z4142 u78 78)⟩⟩,⟨⟨⟨Z300,(R Z4432 u36 36),Z300,Z300⟩,⟨(R u8 Z1209 8),Z5691,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u44 Z2242 44),(R (R Z7327 u21 21) u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R Z3259 u123 123)⟩,⟨⟨Z621,Z4672,Z621,Z621⟩,⟨(R u91 Z1430 91),(R (R Z6730 u4 4) u68 68),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u44 (R u40 Z2452 40) 44),Z3539⟩,⟨⟨(R u8 Z785 8),(R (R Z5155 u36 36) u78 78),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1591 91),(R (R Z6823 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 Z2734 101),Z3816⟩,⟨⟨(R Z1010 u4 4),Z5405,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u101 Z1896 101),Z6986,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2977 121),(R Z4186 u78 78)⟩⟩,⟨⟨⟨(R u40 (R u8 Z373 8) 40),Z4502,(R u40 (R u8 Z373 8) 40),(R u40 (R u8 Z373 8) 40)⟩,⟨Z1324,(R Z5759 u36 36),Z1324,Z1324⟩,⟨Z2341,(R (R Z7414 u21 21) u85 85),Z2341,Z2341⟩,(R Z3289 u56 56)⟩,⟨⟨Z680,(R Z5057 u78 78),Z680,Z680⟩,⟨Z1504,(R (R Z6750 u4 4) u68 68),Z1504,Z1504⟩,(R u34 Z2553 34),Z3593⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z5180 u78 78),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1640,(R (R Z6873 u4 4) u68 68),Z1640,Z1640⟩,Z2817,Z3868⟩,⟨⟨(R Z1040 u68 68),Z5451,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1970 37),Z7042,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z3112 57),Z4256⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20655 ok20655)
