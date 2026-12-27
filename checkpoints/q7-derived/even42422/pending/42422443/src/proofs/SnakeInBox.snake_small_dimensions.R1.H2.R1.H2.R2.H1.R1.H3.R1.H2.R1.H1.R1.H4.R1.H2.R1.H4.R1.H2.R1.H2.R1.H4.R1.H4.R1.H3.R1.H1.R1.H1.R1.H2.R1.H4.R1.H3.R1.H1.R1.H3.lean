import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s35317 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260687) (lf 9445732872617296904260) (lf 57349)) (node (lf 101166882300070) (lf 1080971124496269356) (lf 101166882300070) (lf 101166882300070)) (node (lf 98531217785703672605851654) (lf 9371954888128416448552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134156258156770) (lf 8117459179931387346952) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 7379454317793297612932) (lf 3293521) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132504104607919) (lf 1026927930309902400) (lf 132504104607919) (lf 132504104607919)) (node (lf 6375989263) (lf 891787497708085256) (lf 6375989263) (lf 6375989263)) (node (lf 1144046262184165550) (lf 1062971567246131212) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 10671546503) (lf 14228676692) (lf 10671546503) (lf 10671546503)) (node (lf 12953526441) (lf 1080987068958376032) (lf 12953526441) (lf 12953526441)) (node (lf 14430036119) (lf 129754385825818) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515448) (lf 7305703368091958116372) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14832345229) (lf 1116999920441557020) (lf 14832345229) (lf 14832345229)) (node (lf 9298010295745849426076) (lf 139649520484396) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8265136760400524181660) (lf 135805525344326) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023841377) (lf 120958090969136) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1204363) (lf 3408159) (lf 1204363) (lf 1204363)) (node (lf 1342130966965370924) (lf 1080959577409585198) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 44535120437257) (lf 8855274919476792344620) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584145449) (lf 6493920523659648335884) (lf 7584145449) (lf 7584145449))) (node (node (lf 7527046286980775231620) (lf 3318163) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482931) (lf 1008916280780783688) (lf 1482931) (lf 1482931)) (node (lf 1513271053890756680) (lf 806241099718197260) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1153054011597390000) (lf 8117261024846317568014) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1253525) (lf 878287699444989976) (lf 1253525) (lf 1253525)) (node (lf 9224227824150620029082) (lf 1144039662764933220) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14295834777) (lf 16577511494) (lf 14295834777) (lf 14295834777)) (node (lf 17114816747) (lf 9445624759837960749076) (lf 17114816747) (lf 17114816747))) (node (node (lf 12819095707) (lf 1008893187278503966) (lf 12819095707) (lf 12819095707)) (node (lf 12819325103) (lf 136352327729216) (lf 12819325103) (lf 12819325103)) (node (lf 140202833862815) (lf 76974940848136) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926620958785) (lf 140750642741316) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 13221568645) (lf 13221568645)) (node (lf 129754989961356) (lf 1026927929504596020) (lf 129754989961356) (lf 129754989961356)) (node (lf 1486246157188972610) (lf 8855446067257749012544) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 876643) (lf 96766418878476) (lf 876643) (lf 876643))) (node (node (lf 10403094675) (lf 3539321) (lf 10403094675) (lf 10403094675)) (node (lf 466967) (lf 1008922874092453972) (lf 466967) (lf 466967)) (node (lf 14698569875) (lf 891811142040076302) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 7305793436785970806798) (lf 1859795) (lf 1859795))) (node (node (lf 102815008792731) (lf 1026904287253135384) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311925) (lf 1135043458626453624) (lf 68723839311925) (lf 68723839311925)) (node (lf 6107586587) (lf 17181335680) (lf 6107586587) (lf 6107586587)) (node (lf 139105067049149) (lf 122056126218266) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12953297049) (lf 864783496760524840) (lf 12953297049) (lf 12953297049)) (node (lf 12953575601) (lf 139654620758136) (lf 12953575601) (lf 12953575601)) (node (lf 15101321437) (lf 8191020976244990836744) (lf 15101321437) (lf 15101321437)) (node (lf 141304224555201) (lf 7305757426680649449520) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622121) (lf 1035930178205564986) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027432133) (lf 9150666049822886068324) (lf 14027432133) (lf 14027432133)) (node (lf 9298240007368015970476) (lf 7231970430594467725324) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117108525703317) (lf 13087522846) (lf 117108525703317) (lf 117108525703317)) (node (lf 2023591) (lf 1026938372113596502) (lf 2023591) (lf 2023591)) (node (lf 16443416773) (lf 990873289868673044) (lf 16443416773) (lf 16443416773)) (node (lf 16980549861) (lf 7305604288900155785236) (lf 16980549861) (lf 16980549861))) (node (node (lf 51131384569877) (lf 878300893853155356) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021037) (lf 102265856147496) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725987057749) (lf 882808893070671932) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872510601273245884) (lf 1062957274534281242) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11745435815) (lf 1135014319756378152) (lf 11745435815) (lf 11745435815)) (node (lf 1859779) (lf 9371702681051725103134) (lf 1859779) (lf 1859779)) (node (lf 17248821457) (lf 15838806024) (lf 17248821457) (lf 17248821457)) (node (lf 3514795) (lf 8117450201319434911804) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286727) (lf 3375385) (lf 9445669823322025230406) (lf 286727)) (node (lf 101166882300040) (lf 1144008872681259052) (lf 101166882300040) (lf 101166882300040)) (node (lf 8486466157489772093634) (lf 8855473075661373751336) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892455) (lf 1062963870396186632) (lf 1892455) (lf 1892455))) (node (node (lf 1171595) (lf 3490133) (lf 1171595) (lf 1171595)) (node (lf 132504104607913) (lf 1080971125838446656) (lf 132504104607913) (lf 132504104607913)) (node (lf 14027448463) (lf 999873890375589896) (lf 14027448463) (lf 14027448463)) (node (lf 8657969201) (lf 81373390077966) (lf 8657969201) (lf 8657969201))) (node (node (lf 1253401) (lf 15301959780) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 1135030264486920288) (lf 16711622825) (lf 16711622825)) (node (lf 16711868629) (lf 1153057304628690970) (lf 16711868629) (lf 16711868629)) (node (lf 1153058410315284664) (lf 1062946279015186452) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121508719730837) (lf 1144021518205829148) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362592303) (lf 136351119769646) (lf 4362592303) (lf 4362592303)) (node (lf 9298167940976408625308) (lf 135805525426256) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70927023808577) (lf 107764756545596) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1597587) (lf 3440943) (lf 1597587) (lf 1597587)) (node (lf 4094042157) (lf 1135002772938129454) (lf 4094042157) (lf 4094042157)) (node (lf 110514274869385) (lf 9371810775139363586092) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121098341) (lf 7674512144379207122956) (lf 8121098341) (lf 8121098341))) (node (node (lf 1216014782356905990) (lf 3309929) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1482805) (lf 1035937878545055816) (lf 1482805) (lf 1482805)) (node (lf 1080978823360118984) (lf 891811141905858572) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1007699) (lf 96766553096206) (lf 1007699) (lf 1007699))) (node (node (lf 1253513) (lf 878296495538143256) (lf 1253513) (lf 1253513)) (node (lf 35738222026805) (lf 1117019164512288870) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711950489) (lf 16577593424) (lf 16711950489) (lf 16711950489)) (node (lf 16846119099) (lf 9445669795834234535956) (lf 16846119099) (lf 16846119099))) (node (node (lf 12819095695) (lf 1080950781316562974) (lf 12819095695) (lf 12819095695)) (node (lf 17114325167) (lf 126457259802696) (lf 17114325167) (lf 17114325167)) (node (lf 8265145767599913156766) (lf 1062926487000285192) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304359002361) (lf 15839313990) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1105927) (lf 3277117) (lf 1105927) (lf 1105927)) (node (lf 11142112670088899641358) (lf 1116991672963498036) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1925325) (lf 9371954905720602493000) (lf 1925325) (lf 1925325)) (node (lf 16846266603) (lf 114358605185036) (lf 16846266603) (lf 16846266603))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123072213014) (lf 1035944471856726100) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 51132995624981) (lf 135805524885518) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007157) (lf 8117504219226196017166) (lf 2007157) (lf 2007157))) (node (node (lf 8043618172539944263818) (lf 1080971123154092056) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570810925) (lf 1144052856904466556) (lf 68723570810925) (lf 68723570810925)) (node (lf 16846135515) (lf 846775148047990832) (lf 16846135515) (lf 16846135515)) (node (lf 141304224653533) (lf 7231916395095520575514) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 105563720745112) (lf 954855489308098600) (lf 105563720745112) (lf 105563720745112)) (node (lf 141300197728433) (lf 8855446045267516456984) (lf 141300197728433) (lf 141300197728433)) (node (lf 15101321425) (lf 6493947543058389352456) (lf 15101321425) (lf 15101321425)) (node (lf 9482770506747171700928) (lf 8117450194722365145136) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (node (lf 62125695672361) (lf 1116999922454822970) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832738501) (lf 135803645329459) (lf 14832738501) (lf 14832738501)) (node (lf 16175161519) (lf 7674728317161321299980) (lf 16175161519) (lf 16175161519))) (node (node (lf 7822122132367603810436) (lf 13087637548) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825639465) (lf 1080981571400237142) (lf 3825639465) (lf 3825639465)) (node (lf 121510330671253) (lf 1153002877057654804) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547829) (lf 9445426601454356086804) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537361549) (lf 900805696709787676) (lf 10537361549) (lf 10537361549)) (node (lf 139101174472885) (lf 125355600674856) (lf 139101174472885) (lf 139101174472885)) (node (lf 12839492374438441861204) (lf 990895278289027123) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 115457138711704186634616894) (lf 8191291202118238208026) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15503515811) (lf 878300894926897196) (lf 15503515811) (lf 15503515811)) (node (lf 11953940559313576148996) (lf 8855211866882985787432) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7181475939) (lf 7674638242969750470664) (lf 7181475939) (lf 7181475939)) (node (lf 3211529) (lf 1062958376327626812) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3522841) (lf 1062971571138445382) (lf 1138821)) (node (lf 3959791651) (lf 900815592314437678) (lf 3959791651) (lf 3959791651)) (node (lf 1646665) (lf 9298275998224501112872) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 1062971566977695752) (lf 15503777959) (lf 15503777959))) (node (node (lf 147337511018500) (lf 3539287) (lf 147337511018500) (lf 147337511018500)) (node (lf 1080969475564880044) (lf 1135014321366990912) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1827023) (lf 1153057303420731400) (lf 1827023) (lf 1827023)) (node (lf 16175177937) (lf 8117234003248553295886) (lf 16175177937) (lf 16175177937))) (node (node (lf 1261038683667218440) (lf 16107266160) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4228358203) (lf 1035953271707844708) (lf 4228358203) (lf 4228358203)) (node (lf 15101255833) (lf 16577331248) (lf 15101255833) (lf 15101255833)) (node (lf 8389615675) (lf 7305793440084505690132) (lf 8389615675) (lf 8389615675))) (node (node (lf 52228882915343) (lf 810734803673841694) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341883) (lf 138550545711156) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701855) (lf 1153042462899437660) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889590897) (lf 122058407919676) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 872488965) (lf 3309873) (lf 872488965) (lf 872488965)) (node (lf 103915728511117) (lf 864790093830291508) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 8855337970971087274030) (lf 14027399365) (lf 14027399365)) (node (lf 8120999977) (lf 6493947545257412608012) (lf 8120999977) (lf 8120999977))) (node (node (lf 927828394254614662) (lf 3506547) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103916265447573) (lf 1117002671837872200) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 1153019920293822476) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 114358739402766) (lf 2056437) (lf 2056437))) (node (node (lf 32437673631771) (lf 878307490654584856) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064504365) (lf 1144040762276560998) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117010369560772760) (lf 16577691740) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70926889361469) (lf 1062971567783002132) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122606218076303) (lf 1144001176099864606) (lf 122606218076303) (lf 122606218076303)) (node (lf 70922862567473) (lf 138552693194836) (lf 70922862567473) (lf 70922862567473)) (node (lf 9371950412022486253726) (lf 6493893499862860808200) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358969585) (lf 15839395920) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 4764803079) (lf 4764803079)) (node (lf 12819243183) (lf 1144013270727770164) (lf 12819243183) (lf 12819243183)) (node (lf 1925327) (lf 9371972920119112007752) (lf 1925327) (lf 1925327)) (node (lf 139104127639781) (lf 140746884644876) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 29139004497941) (lf 3383707) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515671) (lf 1117009265149542484) (lf 1515671) (lf 1515671)) (node (lf 12544308434414017740820) (lf 12013699092) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566565) (lf 1062970467868704782) (lf 8389566565) (lf 8389566565))) (node (node (lf 15944730714125) (lf 1135014318682636312) (lf 15944730714125) (lf 15944730714125)) (node (lf 95509714830349899919687724) (lf 109961632350236) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 14967070875) (lf 936845484885434416) (lf 14967070875) (lf 14967070875)) (node (lf 139104664527037) (lf 8191147086930162090010) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 123158188507288) (lf 1026913083346157608) (lf 123158188507288) (lf 123158188507288)) (node (lf 17248559281) (lf 9150449837458353291292) (lf 17248559281) (lf 17248559281)) (node (lf 15101321425) (lf 9445426594857286320136) (lf 15101321425) (lf 15101321425)) (node (lf 9482761497348356702400) (lf 8191246178216592326704) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 9740205152083657170950) (lf 3195211) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11216124826914795126824) (lf 900825487919087680) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14832738445) (lf 806225706286743560) (lf 14832738445) (lf 14832738445)) (node (lf 17114734767) (lf 8191246158425383026700) (lf 17114734767) (lf 17114734767))) (node (node (lf 7822230220957885309060) (lf 13087703092) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362543129) (lf 1135024766928781398) (lf 4362543129) (lf 4362543129)) (node (lf 52232641470535) (lf 12013748250) (lf 52232641470535) (lf 52232641470535)) (node (lf 974951) (lf 108861583835156) (lf 974951) (lf 974951))) (node (node (lf 103914386186389) (lf 1008892087766876188) (lf 103914386186389) (lf 103914386186389)) (node (lf 103915996946589) (lf 138549740404776) (lf 103915996946589) (lf 103915996946589)) (node (lf 12839492374438441811996) (lf 1153057307447263300) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17249067199) (lf 1062970468674011162) (lf 17249067199) (lf 17249067199))) (node (node (lf 8486285992611741450374) (lf 954857688331354156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7822338331541218279556) (lf 8412616109902717845544) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772442787) (lf 7231970428395444469768) (lf 15772442787) (lf 15772442787)) (node (lf 3195149) (lf 1062958376864497732) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138823) (lf 3277083) (lf 1153051260938616912) (lf 1138823)) (node (lf 7181131823) (lf 1008901983371526190) (lf 7181131823) (lf 7181131823)) (node (lf 5436416071) (lf 7084360466799689891884) (lf 5436416071) (lf 5436416071)) (node (lf 6913040457) (lf 7674485122781442850828) (lf 6913040457) (lf 6913040457))) (node (node (lf 774704907278172292) (lf 3342685) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 434227) (lf 954873085252239432) (lf 434227) (lf 434227)) (node (lf 12396716473473078771784) (lf 9395658764) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16174948529) (lf 84671925010446) (lf 16174948529) (lf 16174948529))) (node (node (lf 10268893321) (lf 16912572540) (lf 10268893321) (lf 10268893321)) (node (lf 105016045559963) (lf 1117018065000661092) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101239497) (lf 16577495108) (lf 15101239497) (lf 15101239497)) (node (lf 17114833147) (lf 7674737328758622568468) (lf 17114833147) (lf 17114833147))) (node (node (lf 10551960965571011592206) (lf 900827138461597726) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575611) (lf 139650460008506) (lf 12953575611) (lf 12953575611)) (node (lf 105785658228184424664121374) (lf 135805525540958) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889525313) (lf 114362363281476) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 4630618117) (lf 3506485) (lf 4630618117) (lf 4630618117)) (node (lf 103365905588364) (lf 963869285632622644) (lf 103365905588364) (lf 103365905588364)) (node (lf 936859236700815496) (lf 9371846811632964010042) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7583899689) (lf 7674539165976971395084) (lf 7583899689) (lf 7583899689))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 1144024264971190339) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698586323) (lf 12013649934) (lf 14698586323) (lf 14698586323)) (node (lf 2056439) (lf 140747018862606) (lf 2056439) (lf 2056439))) (node (node (lf 10404369013426501156891) (lf 954870333587488792) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723570860077) (lf 1135039060579942512) (lf 68723570860077) (lf 68723570860077)) (node (lf 6376104027) (lf 1933363) (lf 6376104027) (lf 6376104027)) (node (lf 141304224768221) (lf 107762474844186) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 15100797085) (lf 783718703467708456) (lf 15100797085) (lf 15100797085)) (node (lf 11806492703664705601584) (lf 139653010145376) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 70925010329681) (lf 6493920521460625080328) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224751857) (lf 140752253354076) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 10134560903) (lf 10134560903)) (node (lf 855780697969049742) (lf 900827140340645946) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1925339) (lf 9298239987019668127816) (lf 1925339) (lf 1925339)) (node (lf 139104127590573) (lf 7674638245168773726220) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83418980732527781374738436) (lf 13087473688) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564839) (lf 1144030862913814612) (lf 1564839) (lf 1564839)) (node (lf 121510330785989) (lf 891794094777851924) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980582645) (lf 84672327663636) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129237069837) (lf 878294296783290396) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557187757) (lf 139648446742556) (lf 106115557187757) (lf 106115557187757)) (node (lf 1810525) (lf 999895880608145456) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131196) (lf 8191201130125690634266) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3154452519) (lf 1080956278874701864) (lf 3154452519) (lf 3154452519)) (node (lf 581699) (lf 9150593952646429409308) (lf 581699) (lf 581699)) (node (lf 1843421) (lf 108860778528776) (lf 1843421) (lf 1843421)) (node (lf 3318163) (lf 1062970470150406192) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261243017) (lf 3178833) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524526761) (lf 963875882702389312) (lf 97318524526761) (lf 97318524526761)) (node (lf 6376005711) (lf 12013600776) (lf 6376005711) (lf 6376005711)) (node (lf 1144046262452797646) (lf 1062963870664622092) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 10671562903) (lf 13087801408) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 1026943873429831776) (lf 12953526453) (lf 12953526453)) (node (lf 14967038163) (lf 891797393312735258) (lf 14967038163) (lf 14967038163)) (node (lf 2023655) (lf 15838904340) (lf 2023655) (lf 2023655))) (node (node (lf 10537312397) (lf 1035913685531148316) (lf 10537312397) (lf 10537312397)) (node (lf 7084401006900703232156) (lf 109962706092076) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 139103322218709) (lf 999907980940656710) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445881521099733975230) (lf 103365904662576) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3825541129) (lf 1026927928967725100) (lf 3825541129) (lf 3825541129)) (node (lf 1630279) (lf 8855392010868080934952) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 8191237149027105013768) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 8191345268403510935620) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155653) (lf 3326223) (lf 1153051260133310532) (lf 155653)) (node (lf 96768366002312) (lf 1116987274916986924) (lf 96768366002312) (lf 96768366002312)) (node (lf 98531217821732469624815622) (lf 8486529186987256873000) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 129757741859012) (lf 8191246156226359771144) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 900812294652502150) (lf 3342673) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 106114751766697) (lf 1035933476740448320) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027448519) (lf 936823494652878856) (lf 14027448519) (lf 14027448519)) (node (lf 1144042963649282222) (lf 9445732841830971326476) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 14429708439) (lf 14362894422) (lf 14429708439) (lf 14429708439)) (node (lf 12953526425) (lf 1117015862219309152) (lf 12953526425) (lf 12953526425)) (node (lf 9076798001593970114710) (lf 135805524983834) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018101) (lf 7674638249566820237332) (lf 17249018101) (lf 17249018101))) (node (node (lf 14832607389) (lf 1134992877333479452) (lf 14832607389) (lf 14832607389)) (node (lf 9298023808193998979228) (lf 102266258800686) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9298167940976811344028) (lf 990906273405468723) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023841345) (lf 122057602613296) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1335435) (lf 3162411) (lf 1335435) (lf 1335435)) (node (lf 1342130966965354530) (lf 1080971124630487086) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 4899512329) (lf 9297996777246626889772) (lf 4899512329) (lf 4899512329)) (node (lf 8121016393) (lf 6936642381429482881036) (lf 8121016393) (lf 8121016393))) (node (node (lf 1171471) (lf 3375457) (lf 1171471) (lf 1171471)) (node (lf 1532083) (lf 1026930675532202056) (lf 1532083) (lf 1532083)) (node (lf 132506252353737) (lf 1112485874379390988) (lf 132506252353737) (lf 132506252353737)) (node (lf 1007733) (lf 8191048001141289992206) (lf 1007733) (lf 1007733))) (node (node (lf 101715094446217) (lf 756688309610414104) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126003273486450842) (lf 1080990363735162982) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16711852185) (lf 13959299123) (lf 16711852185) (lf 16711852185)) (node (lf 17114816731) (lf 8117504222524730900500) (lf 17114816731) (lf 17114816731))) (node (node (lf 14966579355) (lf 1008913529518686238) (lf 14966579355) (lf 14966579355)) (node (lf 12819325087) (lf 138551351017536) (lf 12819325087) (lf 12819325087)) (node (lf 140202699612319) (lf 7231754255613330292744) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926084087873) (lf 114362497499206) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 10000375941) (lf 3522871) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877965025420) (lf 1035926879670681652) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695949) (lf 9371900862525073948744) (lf 1695949) (lf 1695949)) (node (lf 1007723) (lf 103363488743436) (lf 1007723) (lf 1007723))) (node (node (lf 14161191059) (lf 3187075) (lf 14161191059) (lf 14161191059)) (node (lf 516147) (lf 1008922877850550356) (lf 516147) (lf 516147)) (node (lf 8043744303020015894674) (lf 990890333842407438) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859763) (lf 7674728318260832927758) (lf 1859763) (lf 1859763))) (node (node (lf 120407194837147) (lf 1026927927625547800) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723839311917) (lf 1144050654123114616) (lf 68723839311917) (lf 68723839311917)) (node (lf 8255135771) (lf 17180917879) (lf 8255135771) (lf 8255135771)) (node (lf 141304224719085) (lf 15838953498) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15100780697) (lf 878307491728326696) (lf 15100780697) (lf 15100780697)) (node (lf 17248559295) (lf 139654889193596) (lf 17248559295) (lf 17248559295)) (node (lf 123710025212113) (lf 1062930885046861832) (lf 123710025212113) (lf 123710025212113)) (node (lf 141303956250849) (lf 1062952877964099632) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688745) (lf 1080966174479351866) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832771277) (lf 9150666050922397696102) (lf 14832771277) (lf 14832771277)) (node (lf 9298226494919463764140) (lf 7305757406889440149516) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136316053) (lf 11275427880) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361316282518) (lf 1026938375871692886) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14295802005) (lf 999897533499818004) (lf 14295802005) (lf 14295802005)) (node (lf 16980549845) (lf 7674539170375017906196) (lf 16980549845) (lf 16980549845))) (node (node (lf 51131384569869) (lf 837755301926486044) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021021) (lf 105564391079976) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332555767837) (lf 891816085010481203) (lf 53332555767837) (lf 53332555767837)) (node (lf 2089087) (lf 9445615755937240875034) (lf 2089087) (lf 2089087))) (node (node (lf 11342766215) (lf 1144006673658003496) (lf 11342766215) (lf 11342766215)) (node (lf 1613893) (lf 9371846796239801221150) (lf 1613893) (lf 1613893)) (node (lf 1843409) (lf 140746616209416) (lf 1843409) (lf 1843409)) (node (lf 3547567) (lf 1062957276815982652) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3408153) (lf 8191345269503022563398) (lf 286739)) (node (lf 3154485283) (lf 1144021519279570988) (lf 3154485283) (lf 3154485283)) (node (lf 7896134315035445444742) (lf 9150620980841263448104) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6913024071) (lf 9445669789237164769288) (lf 6913024071) (lf 6913024071))) (node (node (lf 1269899) (lf 3359063) (lf 1269899) (lf 1269899)) (node (lf 864788446912544936) (lf 1116998270033264704) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14966972615) (lf 999897532694511624) (lf 14966972615) (lf 14966972615)) (node (lf 7583965233) (lf 6493920524759159963662) (lf 7583965233) (lf 7583965233))) (node (node (lf 1261021641035644936) (lf 15302418532) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16711622809) (lf 1144037459983581280) (lf 16711622809) (lf 16711622809)) (node (lf 14430150809) (lf 11811577904) (lf 14430150809) (lf 14430150809)) (node (lf 2056315) (lf 7231970434992514236436) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730829) (lf 756691608145297438) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592287) (lf 102266661453876) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 999920069864292403) (lf 1826911) (lf 1826911)) (node (lf 70927023743073) (lf 108864268189756) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1597603) (lf 3178801) (lf 1597603) (lf 1597603)) (node (lf 3288702989) (lf 1135014320159031342) (lf 3288702989) (lf 3288702989)) (node (lf 14027399367) (lf 9298276000423524368428) (lf 14027399367) (lf 14027399367)) (node (lf 7584129097) (lf 8117234002149041668108) (lf 7584129097) (lf 7584129097))) (node (node (lf 1216014783430647814) (lf 3285391) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 11363716799950966136882) (lf 1080973871060746312) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1080987069898670284) (lf 990890333708189708) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1007667) (lf 103363622961166) (lf 1007667) (lf 1007667))) (node (node (lf 1515673) (lf 810731505138958360) (lf 1515673) (lf 1515673)) (node (lf 35738222026797) (lf 1135033559263707238) (lf 35738222026797) (lf 35738222026797)) (node (lf 16711753881) (lf 14764703795) (lf 16711753881) (lf 16711753881)) (node (lf 9372081034554964132026) (lf 8191345242015231868948) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14966579343) (lf 1080971123556745246) (lf 14966579343) (lf 14966579343)) (node (lf 17114325151) (lf 131954818023496) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918371161194654) (lf 5460875831733246869512) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304359002353) (lf 140750776959046) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1006706695) (lf 3309885) (lf 1006706695) (lf 1006706695)) (node (lf 97318524477583) (lf 1116999922052169780) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679499) (lf 8486529204579442917448) (lf 1679499) (lf 1679499)) (node (lf 1925347) (lf 120955675049996) (lf 1925347) (lf 1925347))) (node (node (lf 15944596496403) (lf 3441021) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515699) (lf 1035944475614822484) (lf 1515699) (lf 1515699)) (node (lf 64327672045637) (lf 1153019920428040206) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389599349) (lf 8191291195521168441358) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043618171440365453450) (lf 1116976279800709144) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 131951596797976) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832853147) (lf 882803945067020336) (lf 14832853147) (lf 14832853147)) (node (lf 141304224653501) (lf 7305703371390492999706) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 123155906789528) (lf 954870334661230632) (lf 123155906789528) (lf 123155906789528)) (node (lf 17248559293) (lf 6862945485923151052828) (lf 17248559293) (lf 17248559293)) (node (lf 17248821471) (lf 7231817306008113594376) (lf 17248821471) (lf 17248821471)) (node (lf 9482770506747171569856) (lf 8191237171017337569328) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 40134926082057) (lf 3227975) (lf 40134926082057) (lf 40134926082057)) (node (lf 62126769446957) (lf 1135009370007896122) (lf 62126769446957) (lf 62126769446957)) (node (lf 15906480325) (lf 806221308240166920) (lf 15906480325) (lf 15906480325)) (node (lf 17114734823) (lf 8117450174931155845132) (lf 17114734823) (lf 17114734823))) (node (node (lf 7822230220957885309074) (lf 11678081070) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825639449) (lf 1117010364661170262) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206549) (lf 1153019920830693396) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443416757) (lf 96766955749396) (lf 16443416757) (lf 16443416757))) (node (node (lf 12684861595) (lf 900827138327379996) (lf 12684861595) (lf 12684861595)) (node (lf 106115557073053) (lf 126455112319016) (lf 106115557073053) (lf 106115557073053)) (node (lf 12839366271999406669852) (lf 999902477677985843) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 14093889002893308837950) (lf 1062963871604146202) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 11745419399) (lf 837764098019508268) (lf 11745419399) (lf 11745419399)) (node (lf 11953940565910645915652) (lf 9371720700947792756776) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15504023779) (lf 8117360100739585015816) (lf 15504023779) (lf 15504023779)) (node (lf 3227913) (lf 7674737355146901635140) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3162395) (lf 1153051260267528262) (lf 1204357)) (node (lf 7181017123) (lf 900827139535339566) (lf 7181017123) (lf 7181017123)) (node (lf 44535120453701) (lf 9372062974519473537064) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108012517094375590) (lf 1153051256106778632) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 147337511141389) (lf 3178845) (lf 147337511141389) (lf 147337511141389)) (node (lf 1080969475564880040) (lf 1144019867797536832) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14966972559) (lf 806222408020246540) (lf 14966972559) (lf 14966972559)) (node (lf 16175177905) (lf 8191020979543525720078) (lf 16175177905) (lf 16175177905))) (node (node (lf 1261038683667202056) (lf 16107724912) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 4094124059) (lf 1080989264223535204) (lf 4094124059) (lf 4094124059)) (node (lf 16711868617) (lf 12616958003) (lf 16711868617) (lf 16711868617)) (node (lf 8523833451) (lf 7674728321559367811092) (lf 8523833451) (lf 8523833451))) (node (node (lf 52231030431771) (lf 878300893987373086) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228243487) (lf 105565599039546) (lf 4228243487) (lf 4228243487)) (node (lf 69825364418591) (lf 129757271015475) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889590881) (lf 15839232060) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1409359877) (lf 3375413) (lf 1409359877) (lf 1409359877)) (node (lf 130304812916909) (lf 900818890849321012) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455598217) (lf 9371846808334429126708) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778593321) (lf 6936669403027247153164) (lf 6778593321) (lf 6778593321))) (node (node (lf 927837190347636870) (lf 3539315) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 134702859460757) (lf 1135017066589290568) (lf 134702859460757) (lf 134702859460757)) (node (lf 6107619411) (lf 806225706689396750) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 120955809267726) (lf 2007267) (lf 2007267))) (node (node (lf 50029859676187) (lf 900803497686532120) (lf 50029859676187) (lf 50029859676187)) (node (lf 33539064504349) (lf 1117024658312331376) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117015867253129368) (lf 14898937907) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 14020102025499227619420) (lf 1153051256912085012) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8191210140077751713934) (lf 1144021518340046878) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238779568176) (lf 131956428636256) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843297) (lf 1062927586511929352) (lf 1843297) (lf 1843297)) (node (lf 141304358904033) (lf 140751448047696) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4764852231) (lf 3408193) (lf 4764852231) (lf 4764852231)) (node (lf 11879702671) (lf 1144021519816441908) (lf 11879702671) (lf 11879702671)) (node (lf 1695883) (lf 8855473093253559795784) (lf 1695883) (lf 1695883)) (node (lf 139104396091621) (lf 6936768482219049484300) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46731190542357) (lf 3178881) (lf 46731190542357) (lf 46731190542357)) (node (lf 2023609) (lf 1117009268907638868) (lf 2023609) (lf 2023609)) (node (lf 14832804051) (lf 792714901700608020) (lf 14832804051) (lf 14832804051)) (node (lf 8389566549) (lf 9445723835731228196878) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537051025429) (lf 1143997877564981272) (lf 33537051025429) (lf 33537051025429)) (node (lf 95509714830349899919622172) (lf 116558702215196) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 14698569883) (lf 1112503468981616688) (lf 14698569883) (lf 14698569883)) (node (lf 139104664395965) (lf 1062946279417839642) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 123158188490904) (lf 1026927928699289640) (lf 123158188490904) (lf 123158188490904)) (node (lf 9445602264933595545776) (lf 9371810766343270563868) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248821471) (lf 96766150443016) (lf 17248821471) (lf 17248821471)) (node (lf 3162371) (lf 1062958375522320432) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205152083657170948) (lf 3244363) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11216124835161333678124) (lf 900827140743299136) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15906480269) (lf 666607519627640840) (lf 15906480269) (lf 15906480269)) (node (lf 17114685615) (lf 1062958373106401292) (lf 17114685615) (lf 17114685615))) (node (node (lf 2080579607) (lf 12483387450) (lf 2080579607) (lf 2080579607)) (node (lf 8120705081) (lf 1144031962425442390) (lf 8120705081) (lf 8120705081)) (node (lf 52232641372183) (lf 792718200235491354) (lf 52232641372183) (lf 52232641372183)) (node (lf 974935) (lf 114359142055956) (lf 974935) (lf 974935))) (node (node (lf 121506572230805) (lf 1008913529384468508) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100905971885) (lf 98967589650476) (lf 139100905971885) (lf 139100905971885)) (node (lf 139103322218715) (lf 990900775847247923) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114816735) (lf 9445723842328297963546) (lf 17114816735) (lf 17114816735))) (node (node (lf 1384489) (lf 954870334929666092) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 8486403086197690269736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8634112179769926238370) (lf 7305793433487435923464) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244301) (lf 9445624786226239815748) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3326235) (lf 1062971572614840412) (lf 1204359)) (node (lf 7181131811) (lf 1008913530592428078) (lf 7181131811) (lf 7181131811)) (node (lf 44535120453641) (lf 8855247897879028072492) (lf 44535120453641) (lf 44535120453641)) (node (lf 6913040425) (lf 1062927586780364812) (lf 6913040425) (lf 6913040425))) (node (node (lf 918820095354028164) (lf 3162463) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 483379) (lf 963880280748900424) (lf 483379) (lf 483379)) (node (lf 1513262256791076936) (lf 12013633548) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 141303419347153) (lf 6493947546356924235790) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1253527) (lf 16913031292) (lf 1253527) (lf 1253527)) (node (lf 138001394393243) (lf 1135032459752079460) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711950549) (lf 13288128563) (lf 16711950549) (lf 16711950549)) (node (lf 16980599019) (lf 8117459186528457113620) (lf 16980599019) (lf 16980599019))) (node (node (lf 10551960982613777367054) (lf 954849991749959710) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575599) (lf 109964048269376) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862875) (lf 140753327095859) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889394241) (lf 120959433146436) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4630683653) (lf 3522869) (lf 4630683653) (lf 4630683653)) (node (lf 129754989985965) (lf 1008905281906409524) (lf 129754989985965) (lf 129754989985965)) (node (lf 745551) (lf 9298167921729048674362) (lf 745551) (lf 745551)) (node (lf 8120770601) (lf 8117261023746805940236) (lf 8120770601) (lf 8120770601))) (node (node (lf 1812111379) (lf 3424633) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319124) (lf 1144024269602144328) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14295916691) (lf 16577052686) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 7674638246268285353998) (lf 2056419) (lf 2056419))) (node (node (lf 10404369013426366930962) (lf 963853892469833752) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723570860061) (lf 1144046256076603504) (lf 68723570860061) (lf 68723570860061)) (node (lf 8255152219) (lf 1933491) (lf 8255152219) (lf 8255152219)) (node (lf 141304224768189) (lf 108861986488346) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 12953313433) (lf 810740301231980584) (lf 12953313433) (lf 12953313433)) (node (lf 11806492703664705568816) (lf 138553766936676) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 70925010313297) (lf 7231790284410349322248) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224751809) (lf 15839510622) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 11208302727) (lf 11208302727)) (node (lf 1450033) (lf 954865384912748602) (lf 1450033) (lf 1450033)) (node (lf 1794187) (lf 9372081006510169096264) (lf 1794187) (lf 1794187)) (node (lf 9298240007368016167116) (lf 8117360102938608271372) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 83418980840616371454885892) (lf 10470121500) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564823) (lf 1144030866671910996) (lf 1564823) (lf 1564823)) (node (lf 14832804037) (lf 891811142442729492) (lf 14832804037) (lf 14832804037)) (node (lf 16712114405) (lf 6493947549655459119124) (lf 16712114405) (lf 16712114405))) (node (node (lf 51131384569883) (lf 774704907143184412) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187741) (lf 94569274638376) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555817045) (lf 999897535378866224) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445872513900345000124) (lf 7305793443383040573466) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6912548903) (lf 1080971124227833896) (lf 6912548903) (lf 6912548903)) (node (lf 1614019) (lf 9371954881531346681884) (lf 1614019) (lf 1614019)) (node (lf 141302345474257) (lf 114358336749576) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326211) (lf 1062971569662050352) (lf 3326211) (lf 3326211)))) (node (node (node (lf 756688309476966532) (lf 3211601) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 106114751783085) (lf 1008911878976176192) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465167) (lf 16577003528) (lf 5436465167) (lf 5436465167)) (node (lf 1144046262452797614) (lf 9445669791436188024844) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 14429659287) (lf 13422911560) (lf 14429659287) (lf 14429659287)) (node (lf 12416622761) (lf 1035951068926492768) (lf 12416622761) (lf 12416622761)) (node (lf 14430134471) (lf 891811142845382682) (lf 14430134471) (lf 14430134471)) (node (lf 2023639) (lf 140747421515796) (lf 2023639) (lf 2023639))) (node (node (lf 12684861589) (lf 1080949681804935196) (lf 12684861589) (lf 12684861589)) (node (lf 9298023808194401697964) (lf 123156845821996) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 139103322218701) (lf 129755660206131) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105473) (lf 107763951239216) (lf 2105473) (lf 2105473))) (node (node (lf 97318121824393) (lf 1035922481624170540) (lf 97318121824393) (lf 97318121824393)) (node (lf 56630687899719) (lf 8855446054063609479208) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307497681093) (lf 1062957273326321672) (lf 130307497681093) (lf 130307497681093)) (node (lf 3162383) (lf 1062970471492583492) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 286725) (lf 3227925) (lf 8191291226307494019142) (lf 286725)) (node (lf 101166412513416) (lf 1116999921515298860) (lf 101166412513416) (lf 101166412513416)) (node (lf 98531217821735768159698950) (lf 8855464068462118993960) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134155788370116) (lf 1062958372837965832) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 900812294652502148) (lf 3342675) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 132503030833321) (lf 1035935129564659776) (lf 132503030833321) (lf 132503030833321)) (node (lf 14966989007) (lf 990866690986631176) (lf 14966989007) (lf 14966989007)) (node (lf 1974385) (lf 1153051256375214092) (lf 1974385) (lf 1974385))) (node (node (lf 14429642887) (lf 15033524320) (lf 14429642887) (lf 14429642887)) (node (lf 16711688377) (lf 1117015865977405536) (lf 16711688377) (lf 16711688377)) (node (lf 15101255893) (lf 1153006175592538138) (lf 15101255893) (lf 15101255893)) (node (lf 16712114361) (lf 8117360107336654782484) (lf 16712114361) (lf 16712114361))) (node (node (lf 103914386137229) (lf 1135014318951071772) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 126455514972206) (lf 1564735) (lf 1564735)) (node (lf 9298167940976811278492) (lf 999913472794427443) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023808625) (lf 15839133744) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1597579) (lf 3195179) (lf 1597579) (lf 1597579)) (node (lf 1342130966965370914) (lf 1116988374428614702) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 5436416009) (lf 9150449846254446313516) (lf 5436416009) (lf 5436416009)) (node (lf 8121016361) (lf 7231790286609372577804) (lf 8121016361) (lf 8121016361))) (node (node (lf 25840603750407) (lf 3440993) (lf 25840603750407) (lf 25840603750407)) (node (lf 1466531) (lf 1026930679290298440) (lf 1466531) (lf 1466531)) (node (lf 8855446076609906966728) (lf 846775145632071692) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 958547) (lf 1062934183984447502) (lf 958547) (lf 958547))) (node (node (lf 10268876937) (lf 878294296514854936) (lf 10268876937) (lf 10268876937)) (node (lf 1126004372998078618) (lf 1080990367493259366) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711950537) (lf 13960110160) (lf 16711950537) (lf 16711950537)) (node (lf 17114816699) (lf 8191291198819703324692) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671546511) (lf 1026927928028200990) (lf 10671546511) (lf 10671546511)) (node (lf 17114325179) (lf 139650862661696) (lf 17114325179) (lf 17114325179)) (node (lf 140202699579551) (lf 7305541231908302716936) (lf 140202699579551) (lf 140202699579551)) (node (lf 116061638510497148659695712) (lf 120959567364166) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 13221601413) (lf 3440955) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 1080962875944468532) (lf 1433647) (lf 1433647)) (node (lf 1679555) (lf 9371909869724328706120) (lf 1679555) (lf 1679555)) (node (lf 1941739) (lf 107761535320076) (lf 1941739) (lf 1941739))) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (node (lf 417815) (lf 1026937272601968724) (lf 417815) (lf 417815)) (node (lf 1744981) (lf 999897533097164814) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 1062957273728974862) (lf 1728691) (lf 1728691))) (node (node (lf 6862900449933387776138) (lf 1035911486507892760) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311901) (lf 1144050657881211000) (lf 68723839311901) (lf 68723839311901)) (node (lf 14967087323) (lf 17181892736) (lf 14967087323) (lf 14967087323)) (node (lf 141304224719069) (lf 140747824168986) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15101075613) (lf 900812293779554344) (lf 15101075613) (lf 15101075613)) (node (lf 12953559225) (lf 6346436649659320827928) (lf 12953559225) (lf 12953559225)) (node (lf 141302345490653) (lf 9445399573259522048008) (lf 141302345490653) (lf 141302345490653)) (node (lf 141303956250817) (lf 7305793455477668479024) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 13355901063) (lf 13355901063)) (node (lf 62126769446959) (lf 1080971125435793466) (lf 62126769446959) (lf 62126769446959)) (node (lf 15906513101) (lf 135798813253640) (lf 15906513101) (lf 15906513101)) (node (lf 9298240007367613317292) (lf 8117414146134136815628) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117110136348821) (lf 13087604776) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515577) (lf 1035945571368353878) (lf 1515577) (lf 1515577)) (node (lf 16443416725) (lf 129754385776660) (lf 16443416725) (lf 16443416725)) (node (lf 16980549813) (lf 8117261028144852451348) (lf 16980549813) (lf 16980549813))) (node (node (lf 10478164998020038606868) (lf 878304192388087836) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115557138605) (lf 109962437656616) (lf 106115557138605) (lf 106115557138605)) (node (lf 68725987057693) (lf 891816092325429308) (lf 68725987057693) (lf 68725987057693)) (node (lf 70927023595583) (lf 1062958374045925402) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 15503532199) (lf 1144021519011135528) (lf 15503532199) (lf 15503532199)) (node (lf 55531042054213) (lf 6862963506918730334248) (lf 55531042054213) (lf 55531042054213)) (node (lf 2105569) (lf 7231916385199915925512) (lf 2105569) (lf 2105569)) (node (lf 3383707) (lf 8117459208518689669180) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 9518817198302440767492) (lf 3424537) (lf 1062970471626801222) (lf 9518817198302440767492)) (node (lf 3959808045) (lf 810743599766863918) (lf 3959808045) (lf 3959808045)) (node (lf 8486430125394151096454) (lf 9150666016837537234984) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6912794663) (lf 1062970467466051592) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 3408215) (lf 1155085) (lf 1155085)) (node (lf 8855301943827497320616) (lf 1116999922857476160) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1695943) (lf 129754385678344) (lf 1695943) (lf 1695943)) (node (lf 70926083956785) (lf 7231790287708884205582) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1261038683667218452) (lf 15436177510) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9150449853405299277976) (lf 1144037463741677664) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15101255881) (lf 12013928496) (lf 15101255881) (lf 15101255881)) (node (lf 8523849851) (lf 7305757411287486660628) (lf 8523849851) (lf 8523849851))) (node (node (lf 8117414155484147122316) (lf 774706006654812190) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523358271) (lf 105565196386356) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701911) (lf 129757137494108) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023743041) (lf 114361826410556) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094009357) (lf 1144009972192886830) (lf 4094009357) (lf 4094009357)) (node (lf 114912455614601) (lf 9372062976718496792620) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584129065) (lf 1062930885315297292) (lf 7584129065) (lf 7584129065))) (node (node (lf 1216014783430770703) (lf 3359091) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 93091568025198314593337364) (lf 1080973874818842696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080987069898670280) (lf 129754385711116) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 111830139851395718072385586) (lf 107761669537806) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269787) (lf 878300893584719896) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 1135033563021803622) (lf 35738222026781) (lf 35738222026781)) (node (lf 1008923978503880856) (lf 14765416540) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2072701) (lf 1062970468271357972) (lf 2072701) (lf 2072701))) (node (node (lf 14966841503) (lf 1116979578335592478) (lf 14966841503) (lf 14966841503)) (node (lf 9371810785588751483038) (lf 136352864600136) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9371954918371161129118) (lf 5682236760618164142088) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304359002337) (lf 120960238452816) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1543577607) (lf 3326269) (lf 1543577607) (lf 1543577607)) (node (lf 11879702695) (lf 1135006071473012788) (lf 11879702695) (lf 11879702695)) (node (lf 1695939) (lf 8855464086054305038408) (lf 1695939) (lf 1695939)) (node (lf 2056427) (lf 122055186694156) (lf 2056427) (lf 2056427))) (node (node (lf 46730922074131) (lf 3539325) (lf 46730922074131) (lf 46730922074131)) (node (lf 1564857) (lf 1080980468130512980) (lf 1564857) (lf 1564857)) (node (lf 51132995510293) (lf 693635709898276884) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131093) (lf 1062963870798839822) (lf 8121131093) (lf 8121131093))) (node (node (lf 8043618172539877081226) (lf 1116999920173121560) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570745373) (lf 92369446043676) (lf 68723570745373) (lf 68723570745373)) (node (lf 14967070931) (lf 891811144321777712) (lf 14967070931) (lf 14967070931)) (node (lf 141304224522429) (lf 7674638252865355120666) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1008911880251736216) (lf 1008898684836642856) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 12953526449) (lf 8855193845887406506012) (lf 12953526449) (lf 12953526449)) (node (lf 1843423) (lf 8191047997842755108872) (lf 1843423) (lf 1843423)) (node (lf 9482770506746634698944) (lf 1062957276010676272) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 9740205143286557491204) (lf 3342663) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11215908654132681343016) (lf 1144016569262653498) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 13758931085) (lf 806222407751811080) (lf 13758931085) (lf 13758931085)) (node (lf 16175128751) (lf 1062957273594757132) (lf 16175128751) (lf 16175128751))) (node (node (lf 7822230218758660702340) (lf 13087653934) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120639541) (lf 1117010368419266646) (lf 8120639541) (lf 8120639541)) (node (lf 9003002017000365523092) (lf 1153057304226037780) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 991351) (lf 103364025614356) (lf 991351) (lf 991351))) (node (node (lf 14832345243) (lf 954870333855924252) (lf 14832345243) (lf 14832345243)) (node (lf 139101174472877) (lf 131952670539816) (lf 139101174472877) (lf 139101174472877)) (node (lf 12839492374438441861148) (lf 936856486645727300) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249067259) (lf 9445669799132769419290) (lf 17249067259) (lf 17249067259))) (node (node (lf 15503581351) (lf 878304193461829676) (lf 15503581351) (lf 15503581351)) (node (lf 125908377215173) (lf 7379535391378320605224) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772459235) (lf 8191147077034557440008) (lf 15772459235) (lf 15772459235)) (node (lf 3326217) (lf 8117459212916736180292) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3195163) (lf 1062970472297889872) (lf 1335429)) (node (lf 7181131821) (lf 954858787842981934) (lf 7181131821) (lf 7181131821)) (node (lf 4899528773) (lf 9372080988917983051816) (lf 4899528773) (lf 4899528773)) (node (lf 7584145509) (lf 78074720927756) (lf 7584145509) (lf 7584145509))) (node (node (lf 1206988891270258692) (lf 3195229) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1080969475564863656) (lf 1144021520621748288) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1695887) (lf 806225706555179020) (lf 1695887) (lf 1695887)) (node (lf 17248952529) (lf 1062930885449515022) (lf 17248952529) (lf 17248952529))) (node (node (lf 10268893333) (lf 16644137080) (lf 10268893333) (lf 10268893333)) (node (lf 4228341787) (lf 1080989267981631588) (lf 4228341787) (lf 4228341787)) (node (lf 14430052505) (lf 12617932860) (lf 14430052505) (lf 14430052505)) (node (lf 8523833403) (lf 8117450179329202356244) (lf 8523833403) (lf 8523833403))) (node (node (lf 52228882882575) (lf 864777999202385950) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341871) (lf 109963645616186) (lf 8523341871) (lf 8523341871)) (node (lf 105785658228184424664186958) (lf 129757271711838) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889590849) (lf 140750105870396) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577741) (lf 900827139937992756) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490495625) (lf 8855446060660679245876) (lf 13490495625) (lf 13490495625)) (node (lf 8121098313) (lf 7231817308207136849932) (lf 8121098313) (lf 8121098313))) (node (node (lf 927837191354310794) (lf 3252619) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 846777897163571348) (lf 1135017070347386952) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 102157552558725185994768402) (lf 806229005224329230) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007251) (lf 122055320911886) (lf 2007251) (lf 2007251))) (node (node (lf 10404224882845128286226) (lf 900827138058944536) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723570860085) (lf 1117024662070427760) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117015867118911640) (lf 14899634270) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 14020088513050675216444) (lf 96767358402586) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10671595673) (lf 774711504212951080) (lf 10671595673) (lf 10671595673)) (node (lf 96718788228421268288241712) (lf 136354475212896) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 53332690051153) (lf 5682263782215928414216) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358904001) (lf 122060555403356) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4764917767) (lf 3440961) (lf 4764917767) (lf 4764917767)) (node (lf 11745419407) (lf 864793392365174842) (lf 11745419407) (lf 11745419407)) (node (lf 1794243) (lf 9150620998433449492552) (lf 1794243) (lf 1794243)) (node (lf 132507057823917) (lf 7231916387398939181068) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46732801155093) (lf 3309953) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564851) (lf 1135023663659057236) (lf 1564851) (lf 1564851)) (node (lf 14295916741) (lf 806241100255068180) (lf 14295916741) (lf 14295916741)) (node (lf 8389566517) (lf 1062971567380348942) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129237069845) (lf 878288799225069596) (lf 51129237069845) (lf 51129237069845)) (node (lf 95509714816837451367415836) (lf 123155772080156) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16846119067) (lf 990888681219186736) (lf 16846119067) (lf 16846119067)) (node (lf 139104127525053) (lf 7305757414586021543962) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 124256760676515) (lf 1035920282600914984) (lf 124256760676515) (lf 124256760676515)) (node (lf 1597507) (lf 8855337961075482624028) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 103363220307976) (lf 15101305041) (lf 15101305041)) (node (lf 3195139) (lf 8191291214212866113584) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110512261111943) (lf 3260747) (lf 110512261111943) (lf 110512261111943)) (node (lf 11216124835161333678120) (lf 954868683447631936) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1695823) (lf 693629112828510216) (lf 1695823) (lf 1695823)) (node (lf 17114652847) (lf 8117504218126684389388) (lf 17114652847) (lf 17114652847))) (node (node (lf 5838675991) (lf 13087752250) (lf 5838675991) (lf 5838675991)) (node (lf 3825541145) (lf 1144031966183538774) (lf 3825541145) (lf 3825541145)) (node (lf 12618104422856248672278) (lf 806241100657721370) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2040055) (lf 120956211920916) (lf 2040055) (lf 2040055))) (node (node (lf 121506572230797) (lf 1026906486276390940) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905971869) (lf 102266124582956) (lf 139100905971869) (lf 139100905971869)) (node (lf 139103053766869) (lf 990900781685899334) (lf 139103053766869) (lf 139103053766869)) (node (lf 17114816703) (lf 1062971568185655322) (lf 17114816703) (lf 17114816703))) (node (node (lf 2751782921) (lf 1008900883859898412) (lf 2751782921) (lf 2751782921)) (node (lf 8412670170696942895236) (lf 8855337967672552390696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 7674728314962298044424) (lf 1876069) (lf 1876069)) (node (lf 3260685) (lf 8191291225207982391364) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335431) (lf 3375389) (lf 1153051261743923292) (lf 1335431)) (node (lf 1342104577880981538) (lf 1026927929101942830) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 4899528713) (lf 9297969755648862617644) (lf 4899528713) (lf 4899528713)) (node (lf 8121098343) (lf 5682263784414951669772) (lf 8121098343) (lf 8121098343))) (node (node (lf 918828891447050372) (lf 3211615) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 417827) (lf 963880284506996808) (lf 417827) (lf 417827)) (node (lf 1513271052884099144) (lf 9396215820) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 141303419347121) (lf 6936669404126758780942) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268876937) (lf 17046790270) (lf 10268876937) (lf 10268876937)) (node (lf 855787295844221082) (lf 1135032463510175844) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101239449) (lf 13289021510) (lf 15101239449) (lf 15101239449)) (node (lf 16980599003) (lf 8191246162823429537812) (lf 16980599003) (lf 16980599003))) (node (node (lf 10671579287) (lf 954870333990141982) (lf 10671579287) (lf 10671579287)) (node (lf 12953575583) (lf 123158187999296) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862871) (lf 140754066178176) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926621089889) (lf 122058944790596) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 9463472261) (lf 9463472261)) (node (lf 129754184654988) (lf 1008913530995081268) (lf 129754184654988) (lf 129754184654988)) (node (lf 876623) (lf 8412616123096857378880) (lf 876623) (lf 876623)) (node (lf 13282196226605524254760) (lf 8191048000041778364428) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (node (lf 1098981675319574676) (lf 963886877818667092) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14698602707) (lf 806241099852414990) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 1062946278612533262) (lf 2056403) (lf 2056403))) (node (node (lf 10404369013426501148690) (lf 1008889888743620632) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738221977645) (lf 1144046259834699888) (lf 35738221977645) (lf 35738221977645)) (node (lf 6241869851) (lf 1933431) (lf 6241869851) (lf 6241869851)) (node (lf 139105067180253) (lf 114359544709146) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15100797081) (lf 878300894658461736) (lf 15100797081) (lf 15100797081)) (node (lf 11806492703664571351088) (lf 136355548954736) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1585337444088922204) (lf 7305577260705321746440) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304224686305) (lf 140752387571806) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 13355786375) (lf 13355786375)) (node (lf 26941189365801) (lf 963872584167505978) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925259) (lf 8855473108646722584676) (lf 1925259) (lf 1925259)) (node (lf 9298240007368016167084) (lf 8191147079233580695564) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117108525670547) (lf 13087506460) (lf 117108525670547) (lf 117108525670547)) (node (lf 2023615) (lf 1008923973604081750) (lf 2023615) (lf 2023615)) (node (lf 16443482325) (lf 936830091722645524) (lf 16443482325) (lf 16443482325)) (node (lf 16712114389) (lf 6936669407425293664276) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537050976269) (lf 878296495806578716) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472891) (lf 95668786282536) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555816989) (lf 129754386006064) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513899808129212) (lf 8117450182627737239578) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6912598055) (lf 1116999921246863400) (lf 6912598055) (lf 6912598055)) (node (lf 1630403) (lf 9372062967922403770396) (lf 1630403) (lf 1630403)) (node (lf 15101305041) (lf 120955406614536) (lf 15101305041) (lf 15101305041)) (node (lf 3416479) (lf 1153051258791133232) (lf 3416479) (lf 3416479)))) (node (node (node (lf 900803497552822404) (lf 3244369) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106114751783081) (lf 1008913531800387648) (lf 106114751783081) (lf 106114751783081)) (node (lf 6375989319) (lf 806241099449761800) (lf 6375989319) (lf 6375989319)) (node (lf 1080992568866095278) (lf 8191345237617185357836) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 10671546515) (lf 13423370312) (lf 10671546515) (lf 10671546515)) (node (lf 12416622745) (lf 1035951072684589152) (lf 12416622745) (lf 12416622745)) (node (lf 14967038151) (lf 936833390257528858) (lf 14967038151) (lf 14967038151)) (node (lf 2039929) (lf 6936768486617095995412) (lf 2039929) (lf 2039929))) (node (node (lf 14832345237) (lf 1080971123422527516) (lf 14832345237) (lf 14832345237)) (node (lf 9298023808194401697948) (lf 136350985551916) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139103053717661) (lf 129755661099078) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023841401) (lf 108863462883376) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 101716705222793) (lf 1035935128222482476) (lf 101716705222793) (lf 101716705222793)) (node (lf 98531217821735768226848834) (lf 9150593959243499175976) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 134706081079493) (lf 9445615746041636225032) (lf 134706081079493) (lf 134706081079493)) (node (lf 3211535) (lf 9445723865418042146884) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 155655) (lf 3277077) (lf 1062963874556936262) (lf 155655)) (node (lf 828759099802173576) (lf 1135001673426501676) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 127008023060679) (lf 9150611973642008690728) (lf 127008023060679) (lf 127008023060679)) (node (lf 134156258156740) (lf 9445624753240890982408) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 1155211) (lf 3391829) (lf 1155211) (lf 1155211)) (node (lf 132504104607917) (lf 1080969473014235200) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712335) (lf 990890333439754248) (lf 1712335) (lf 1712335)) (node (lf 8657969233) (lf 5682263785514463297550) (lf 8657969233) (lf 8657969233))) (node (node (lf 7895918115861830975622) (lf 15033983072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416524441) (lf 1135030260728823904) (lf 12416524441) (lf 12416524441)) (node (lf 14430150857) (lf 1153019921233346586) (lf 14430150857) (lf 14430150857)) (node (lf 17249018041) (lf 8191147083631627206676) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506572181645) (lf 1144000076588236828) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592315) (lf 131953073193006) (lf 4362592315) (lf 4362592315)) (node (lf 9298154428528259072156) (lf 129756332187728) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023808609) (lf 140749300564016) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1335443) (lf 3309867) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 1116999921649516590) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 9298023798844391161900) (lf 13490512069) (lf 13490512069)) (node (lf 6912811049) (lf 7305577262904345001996) (lf 6912811049) (lf 6912811049))) (node (node (lf 1215997190170861574) (lf 3514795) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1466515) (lf 1035937874786959432) (lf 1466515) (lf 1466515)) (node (lf 1008921229322191048) (lf 1112496869495832588) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958515) (lf 9445426598155821203470) (lf 958515) (lf 958515))) (node (node (lf 12416393353) (lf 774702708119928856) (lf 12416393353) (lf 12416393353)) (node (lf 1548349) (lf 1117019160754192486) (lf 1548349) (lf 1548349)) (node (lf 15101141145) (lf 13959618640) (lf 15101141145) (lf 15101141145)) (node (lf 16846250171) (lf 1062963871201493012) (lf 16846250171) (lf 16846250171))) (node (node (lf 14966579351) (lf 1035914785042776094) (lf 14966579351) (lf 14966579351)) (node (lf 12819226783) (lf 123158724870216) (lf 12819226783) (lf 12819226783)) (node (lf 9371954918371161194702) (lf 8117197971152999383048) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 116061638510494949099438144) (lf 122059079008326) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 13221666949) (lf 3178813) (lf 13221666949) (lf 13221666949)) (node (lf 3288719375) (lf 1080971125033140276) (lf 3288719375) (lf 3288719375)) (node (lf 1794253) (lf 8855446071655795523656) (lf 1794253) (lf 1794253)) (node (lf 15906726115) (lf 108861046964236) (lf 15906726115) (lf 15906726115))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516119) (lf 1026937276360065108) (lf 516119) (lf 516119)) (node (lf 51132995625029) (lf 129754385727502) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056518695862450) (lf 1062958373240619022) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043492070650799079562) (lf 1080947482781679640) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33538661785629) (lf 1144052853146370172) (lf 33538661785629) (lf 33538661785629)) (node (lf 14832853203) (lf 846773490995847216) (lf 14832853203) (lf 14832853203)) (node (lf 141304224719037) (lf 6936768489915630878746) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15101075609) (lf 900827139132686376) (lf 15101075609) (lf 15101075609)) (node (lf 12953559217) (lf 9371846792941266337816) (lf 12953559217) (lf 12953559217)) (node (lf 15101321437) (lf 84671522357256) (lf 15101321437) (lf 15101321437)) (node (lf 141303419248833) (lf 7674728336952530599984) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 13356032135) (lf 13356032135)) (node (lf 35737416605737) (lf 1116994971498381370) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027432077) (lf 1466487) (lf 14027432077) (lf 14027432077)) (node (lf 17114734827) (lf 7305793435686459179020) (lf 17114734827) (lf 17114734827))) (node (node (lf 6641530511650192507012) (lf 11543863340) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543157) (lf 1080981567642140758) (lf 4362543157) (lf 4362543157)) (node (lf 134705007206597) (lf 135805524934676) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547861) (lf 1062934184387100692) (lf 16443547861) (lf 16443547861))) (node (node (lf 10537361557) (lf 864776899690758172) (lf 10537361557) (lf 10537361557)) (node (lf 106115557138589) (lf 123156577386536) (lf 106115557138589) (lf 106115557138589)) (node (lf 68725718556701) (lf 936852081955274803) (lf 68725718556701) (lf 68725718556701)) (node (lf 14093889002893577470014) (lf 9445624763136495632410) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 11745419427) (lf 810742500255236140) (lf 11745419427) (lf 11745419427)) (node (lf 11953868501719538221060) (lf 8264916056523206393896) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 17248821457) (lf 7305703361494888349704) (lf 17248821457) (lf 17248821457)) (node (lf 3178761) (lf 8191246184813662093372) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 9445723866517553774662) (lf 1106053)) (node (lf 7181033517) (lf 878307492130979886) (lf 7181033517) (lf 7181033517)) (node (lf 8486466157489704943750) (lf 9298239969427482083368) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007367) (lf 9445723832432693313544) (lf 15504007367) (lf 15504007367))) (node (node (lf 147336437276676) (lf 3490135) (lf 147336437276676) (lf 147336437276676)) (node (lf 1080961229026328744) (lf 1135012668542779456) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 13893165199) (lf 1153019920025387016) (lf 13893165199) (lf 13893165199)) (node (lf 17248952557) (lf 7674512145478718750734) (lf 17248952557) (lf 17248952557))) (node (node (lf 10330428896601853558792) (lf 15436636262) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1531963) (lf 1035953267949748324) (lf 1531963) (lf 1531963)) (node (lf 16711950551) (lf 11812134960) (lf 16711950551) (lf 16711950551)) (node (lf 8389615723) (lf 8117414150532183326740) (lf 8389615723) (lf 8389615723))) (node (node (lf 1302559) (lf 878296495940796446) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 109963242962996) (lf 4228341791) (lf 4228341791)) (node (lf 53332690001951) (lf 1153042459476590643) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023611969) (lf 120958896275516) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1089541) (lf 3244337) (lf 1089541) (lf 1089541)) (node (lf 33538393350157) (lf 837768496066019380) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512009) (lf 9372080991117006307372) (lf 13490512009) (lf 13490512009)) (node (lf 8121000009) (lf 84671790792716) (lf 8121000009) (lf 8121000009))) (node (node (lf 9961593105864873598982) (lf 3391859) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11363716797751741530132) (lf 1117002668079775816) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1080987069898653896) (lf 135805524869132) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2023669) (lf 108861181181966) (lf 2023669) (lf 2023669))) (node (node (lf 17044376608787) (lf 864774700667502616) (lf 17044376608787) (lf 17044376608787)) (node (lf 68723839311931) (lf 1144040758518464614) (lf 68723839311931) (lf 68723839311931)) (node (lf 1117015867253227672) (lf 14764925020) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889607261) (lf 9445723839029763080212) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 105014032031887) (lf 1134993976845107230) (lf 105014032031887) (lf 105014032031887)) (node (lf 1581121) (lf 123159530176596) (lf 1581121) (lf 1581121)) (node (lf 9371954918370892693662) (lf 78074452492296) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304359002305) (lf 122059750096976) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 2617319431) (lf 2617319431)) (node (lf 105015240155279) (lf 1135014320561684532) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794255) (lf 9150611991234194735176) (lf 1794255) (lf 1794255)) (node (lf 139104396091627) (lf 15838838796) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46731190509587) (lf 3359103) (lf 46731190509587) (lf 46731190509587)) (node (lf 1515687) (lf 1080980471888609364) (lf 1515687) (lf 1515687)) (node (lf 12544308438262509879316) (lf 9932529684) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131061) (lf 8191345238716696985614) (lf 8121131061) (lf 8121131061))) (node (node (lf 1286173) (lf 1134990678310223896) (lf 1286173) (lf 1286173)) (node (lf 95507501207548606221221916) (lf 102265050841116) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16846151899) (lf 891809491229130800) (lf 16846151899) (lf 16846151899)) (node (lf 139104664527069) (lf 8117360110635189665818) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 123158188507292) (lf 1008913530189774888) (lf 123158188507292) (lf 123158188507292)) (node (lf 17248559289) (lf 8265006121918684200988) (lf 17248559289) (lf 17248559289)) (node (lf 141302345490641) (lf 1062934183581794312) (lf 141302345490641) (lf 141302345490641)) (node (lf 9482770504547611443392) (lf 8117459201921619902512) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 9740205152082650513412) (lf 3162443) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 91882494649641645491191848) (lf 1144021520219095098) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 15906611405) (lf 666607515064238088) (lf 15906611405) (lf 15906611405)) (node (lf 17114734799) (lf 8117459182130410602508) (lf 17114734799) (lf 17114734799))) (node (node (lf 7822230220957683957892) (lf 12080734260) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543145) (lf 1135024763170685014) (lf 4362543145) (lf 4362543145)) (node (lf 1761367) (lf 10335182874) (lf 1761367) (lf 1761367)) (node (lf 1040503) (lf 107762072190996) (lf 1040503) (lf 1040503))) (node (node (lf 86322065875085) (lf 963877533110681628) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472861) (lf 136350717116456) (lf 139101174472861) (lf 139101174472861)) (node (lf 12839492372788973043740) (lf 1153029268759904324) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249067231) (lf 8191345245313766752282) (lf 17249067231) (lf 17249067231))) (node (node (lf 15503515783) (lf 864785695783780396) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172896167502018) (lf 8265042157312772997160) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007331) (lf 1062946278209880072) (lf 15504007331) (lf 15504007331)) (node (lf 3178765) (lf 8191246189211708604484) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3244315) (lf 9445723872015111913552) (lf 1597573)) (node (lf 7181033507) (lf 963865987097739310) (lf 7181033507) (lf 7181033507)) (node (lf 40136939708425) (lf 6862999537914772619308) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121016421) (lf 6493893502061884063756) (lf 8121016421) (lf 8121016421))) (node (node (lf 95118293049477) (lf 3277149) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 954873081494143048) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 806229005090111500) (lf 1712209) (lf 1712209)) (node (lf 17248952497) (lf 9445399576558056931342) (lf 17248952497) (lf 17248952497))) (node (node (lf 84122774184073) (lf 16644595832) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550665754) (lf 1117018061242564708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711868569) (lf 13154803780) (lf 16711868569) (lf 16711868569)) (node (lf 8255266875) (lf 1062957274131628052) (lf 8255266875) (lf 8255266875))) (node (node (lf 52231030431759) (lf 900806796221415454) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523341855) (lf 138550948364346) (lf 8523341855) (lf 8523341855)) (node (lf 105784551419033653416149022) (lf 129757271220318) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889525345) (lf 108864805060676) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 1409392645) (lf 1409392645)) (node (lf 130304812884109) (lf 954870335466537012) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027399305) (lf 8855337977568157040698) (lf 14027399305) (lf 14027399305)) (node (lf 8121098281) (lf 7305604284502109274124) (lf 8121098281) (lf 8121098281))) (node (node (lf 7600842271574514024582) (lf 3375481) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1098981675520925874) (lf 1144024265844047944) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430150867) (lf 9529876494) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 15838855182) (lf 2007219) (lf 2007219))) (node (node (lf 10404368998033204142098) (lf 954846693215076376) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33539064438813) (lf 1135039056821846128) (lf 33539064438813) (lf 33539064438813)) (node (lf 1794139) (lf 14899142750) (lf 1794139) (lf 1794139)) (node (lf 141304224768237) (lf 103364428267546) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 12953313437) (lf 878296496611885096) (lf 12953313437) (lf 12953313437)) (node (lf 11806492703664705601592) (lf 138553498501216) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 70925010329693) (lf 81372987424776) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358772929) (lf 15839494236) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 9597689991) (lf 9597689991)) (node (lf 12819226767) (lf 900822189384204346) (lf 12819226767) (lf 12819226767)) (node (lf 1925315) (lf 9150666034429723279432) (lf 1925315) (lf 1925315)) (node (lf 139104396091565) (lf 7305703363693911605260) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801187861) (lf 10201686040) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466535) (lf 1135023667417153620) (lf 1466535) (lf 1466535)) (node (lf 14295916693) (lf 846758097833058324) (lf 14295916693) (lf 14295916693)) (node (lf 7852433461) (lf 1153051256509431822) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537051025421) (lf 756690508633669660) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187765) (lf 138548935098396) (lf 106115557187765) (lf 106115557187765)) (node (lf 9224371956933029675162) (lf 990890336124108848) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131228) (lf 8117414153830718210074) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368103) (lf 1035935127954047016) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 9371846795140289593372) (lf 565315) (lf 565315)) (node (lf 17248821469) (lf 107761266884616) (lf 17248821469) (lf 17248821469)) (node (lf 3227907) (lf 1062963873080541232) (lf 3227907) (lf 3227907)))) (node (node (node (lf 110512261111941) (lf 3342667) (lf 110512261111941) (lf 110512261111941)) (node (lf 11216124835161333661736) (lf 954870336271843392) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5436465223) (lf 9127223304) (lf 5436465223) (lf 5436465223)) (node (lf 17114456239) (lf 8191291194421656813580) (lf 17114456239) (lf 17114456239))) (node (node (lf 5838725143) (lf 12886040640) (lf 5838725143) (lf 5838725143)) (node (lf 8120639513) (lf 1026943869671735392) (lf 8120639513) (lf 8120639513)) (node (lf 12618104419007622332438) (lf 846761396367941658) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089207) (lf 122055723565076) (lf 2089207) (lf 2089207))) (node (node (lf 121508719730843) (lf 1026927927893983260) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905906333) (lf 105564659515436) (lf 139100905906333) (lf 139100905906333)) (node (lf 121510733455517) (lf 999907975236206643) (lf 121510733455517) (lf 121510733455517)) (node (lf 17114587327) (lf 1153051257314738202) (lf 17114587327) (lf 17114587327))) (node (node (lf 3288670217) (lf 1008913530458210348) (lf 3288670217) (lf 3288670217)) (node (lf 8412670172895966150788) (lf 9150485872852442087464) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778806341) (lf 8117450172732132589576) (lf 6778806341) (lf 6778806341)) (node (lf 3293453) (lf 1062963874422718532) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 1597575) (lf 1597575)) (node (lf 1342130966160048162) (lf 1035923581135798318) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5436416069) (lf 7084387488397454164012) (lf 5436416069) (lf 5436416069)) (node (lf 7584145481) (lf 81373255860236) (lf 7584145481) (lf 7584145481))) (node (node (lf 918828892453707914) (lf 3277151) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 417811) (lf 1008916277022687304) (lf 417811) (lf 417811)) (node (lf 1513271053890756686) (lf 16577036300) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507057660081) (lf 7231817309306648477710) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416393365) (lf 17047249022) (lf 12416393365) (lf 12416393365)) (node (lf 1126004373065261234) (lf 1144039659006836836) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711852233) (lf 13288529990) (lf 16711852233) (lf 16711852233)) (node (lf 16980598971) (lf 1062958373643272212) (lf 16980598971) (lf 16980598971))) (node (node (lf 10671579279) (lf 963857191004717086) (lf 10671579279) (lf 10671579279)) (node (lf 17114341567) (lf 131954281152576) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862863) (lf 5460866824533992112136) (lf 140202833862863) (lf 140202833862863)) (node (lf 70926621089857) (lf 15839297604) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 10000343173) (lf 3408183) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877965025420) (lf 1026919680415924276) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 876635) (lf 9371846814931498893376) (lf 876635) (lf 876635)) (node (lf 1925227) (lf 1062934183850229772) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 3506553) (lf 10134659219) (lf 10134659219)) (node (lf 516153) (lf 963886881576763476) (lf 516153) (lf 516153)) (node (lf 14430134419) (lf 882803942785318926) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 7305757407988951777294) (lf 2056371) (lf 2056371))) (node (node (lf 87421711769747) (lf 1008913529116033048) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738221977629) (lf 1135043454868357240) (lf 35738221977629) (lf 35738221977629)) (node (lf 6376087579) (lf 2023660) (lf 6376087579) (lf 6376087579)) (node (lf 139105067180221) (lf 120956614574106) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15101075615) (lf 837761898996252712) (lf 15101075615) (lf 15101075615)) (node (lf 12953575613) (lf 138555109113976) (lf 12953575613) (lf 12953575613)) (node (lf 1585337444088922192) (lf 8117233999950018412552) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141304224686273) (lf 17181802624) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 10134610055) (lf 10134610055)) (node (lf 62125695688749) (lf 1008908580441292858) (lf 62125695688749) (lf 62125695688749)) (node (lf 8634058124478226382986) (lf 9150621013826612281444) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8855504637150434525356) (lf 1062946278478315532) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516339658901) (lf 10604339230) (lf 99516339658901) (lf 99516339658901)) (node (lf 1368215) (lf 1008923977362178134) (lf 1368215) (lf 1368215)) (node (lf 14832803989) (lf 990873288056397844) (lf 14832803989) (lf 14832803989)) (node (lf 16712114357) (lf 7231817312605183361044) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129237020685) (lf 810733704162213916) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021045) (lf 98967321215016) (lf 139100906021045) (lf 139100906021045)) (node (lf 51133398294557) (lf 135805525164080) (lf 51133398294557) (lf 51133398294557)) (node (lf 9335178535360133824700) (lf 8191237158922709663770) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11342766243) (lf 1134999474403246120) (lf 11342766243) (lf 11342766243)) (node (lf 1728707) (lf 6346436652957855711262) (lf 1728707) (lf 1728707)) (node (lf 17248821469) (lf 122054918258696) (lf 17248821469) (lf 17248821469)) (node (lf 3449251) (lf 7305793462074738245692) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900812293645844612) (lf 3260753) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 132503030849705) (lf 1026926277485690944) (lf 132503030849705) (lf 132503030849705)) (node (lf 5302181903) (lf 846751500763291656) (lf 5302181903) (lf 5302181903)) (node (lf 1144046262452601006) (lf 1062970467734487052) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 14429642899) (lf 14228217940) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 1080987065200279648) (lf 16711622837) (lf 16711622837)) (node (lf 14967038103) (lf 990876586591281178) (lf 14967038103) (lf 14967038103)) (node (lf 8658034745) (lf 7231916391796985692180) (lf 8658034745) (lf 8658034745))) (node (node (lf 12684861581) (lf 1116978478823964700) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808194401632412) (lf 138550008840236) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9298167940976811344076) (lf 129755660607558) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70927023841393) (lf 114361021104176) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 828759099802173576) (lf 1080958477897957420) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 98530627489893313900199942) (lf 9298167911833444024360) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099008066820260036) (lf 7674737322161552801800) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244303) (lf 1062971571004227652) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p35317 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b416882cd011602243d1878f212a03cc4d3899b214e2b6284ac30b21b2189c49949a78116022407980d5134e2adc4d8806b15df06cc6dd89a989fa43424d3c7190ef216944cb89a90c4e19ac4d349af80420044076845b0896022c044909f0afe03cc5708dbf01aa2bbc54789af0f1e06cc2d28b4695df1e6c2b08aef14e136fe56a879b14e92b86526879b14611f8647186db0dbe1f8451c8a3f0a2618cc51947e18dbe004436d86dd0db2238c22d844b004200643f085130a1e145c040857f01da42545708c73958a18cc54b4aef80d636fa570cae1128218cc4994ae181aa3bd46db856100d62aca50bc9530f02253a506cef50b763bca406c02300321de4338866b09fe42ba3f0c6db0db2238c5708aef0fc22b743cb878115ce2bcc30d866b15c91f8636e8abd0dbe004401080190a521494076893b01022a6c06a806b1b6d1f7e47182e5060a0c2c50687e10a3e142428d8a9b14f224ec52e8add00d60e1c19487a30f1e2b9c5798111101a1f7c3388855126f31cc50b47e191c62834185830505ca0b34165808b0fc224dc55e8a750a26143c54b8ac100d61e8c3cd878f159a2b5456c81110e32203419287df14b619c442a838706522854639c2610765283617f830b060a0b9416682cb011624ac5188a390a26143c5198a3b00d61e8c3cd878f148a293452881110e32202419287e5145e19c4335883d05360e1c5068a4303b21bc416447e18042004417f830b01da0c1447180190dae432437890d901aa1f842898081213231ca3f0c29905ca29e43f08a5ca19720d43ee880b0219432618288e3219e432c53c8a5d2192076450b866d0cea2b9c3c68af2a197238c86780110e0a0c1422580250a260fc48658a710c6629fc86ac5eb0c09432e00880190616144c040850f11c6433c86590d901aa1b5c01082ff01da0b9416882cf059a1bd4229808b0112009486d86bb0c2622a40d990d50f461e6c86b87190cd62cda86aca9f21aa268286bc79b0f1e203c38f8b46a19f432c010801105fe0c2c07682d1059a022c04490cf0366435a86dc2cd0596022c192850f11c6432c86c80d50dae0b9486d880f1616297c3c690c915fe07643368a18901f0a643c78a6d0fc30434194880f055a1f8441c50db859a0b2c04583250022006418585130102143c38286f511c61de4335867509f21b1c2f590950f46298c51081d9219143661858305125e251449d850f219b24f43d1878f128e19ac4a950cb83b6432c86490cd14bb0b34165808b14ba0c94392871f15e61e0c57750d7803200444a28ae5134e03542898081154e43560358dc0a19f008400882ff061603b422580250032433c4a28ae501aa144c27e808107e22a9c869c06b1b76434620a8dbca19f076c86590c9219a0b34165845b08a6022c52e83250e4a17342d350cd859a0b2c04585130a1e189c54f8a570f1e0c943928ab6a1970c1453c85130c4e29c2864c6d705320b941c38329059220f43f288330555412608682c920922022863c80d117a2152862c6d90e11430e1cf8719218342ec3bc4a2d945a28241068a6ca17f23fc46b80210022236c07480d30b9a06fc6e088dea17b008400c84ff034e041a85dc45b08a606ec2d450b98dd20aea85bc8510765370604580891b5637040c88db4a12b112c008802507e624f45608af7153e0f9484a50b5a16a1e8c3cb8a8ea16b29ec3cc8b06a1671c643ab82330eb542c654587a3160542be0f882e2a15b1e6c57f50ab8fc2203a854cddb0826375a59fcb3f211a299a853c5a5036540a61519028a14b0a8c37b87250d8d428e1bb818ca1430a8415b42bb85420aea84fc93d129e1e6c497509d824a0202814c7252051426e3cd8b3ea13301ac47d509791a2222a84ac06b1bad424e2ec8121212305f40e948079156201a847c54b028d0ad615082b48ec31d84358875ca11b0a8c38f8322a1171aec300508985460c72843c6e30ebd0eee1c483bb210b0b24303d04910a1180e30186b30c0d420e16682d9040942060be84e90b0141fe0c08045013541f637385fe8f6f1edc1cf8778a0f705e483cc0870086026a454c4fd08151f663ec88a890c322d443050778602081c83ac2d907a540962388043030e026a414c0452049092612482c9105222f4420440d87ba1032839c087008a11b404e507196862c0c3c78a8aa0df0c0418381d08407080c167820893f7022405949b593f618944da506d812209c4835c7f1118a20b2834c089016202cc03f807d02060e9c183902aa0a310748285033810e40ca411c8c31045419e0fb8270a0cb15b4831c7f520c322ac44b48278fb2209a82fc64508bd417608e80e6a0b71a7c25550598a9a1b1a82bc6910c8a197a412c8c51049415624484a8a0a7154422f505180a201ba827c3070401413627a86ad111a232445748679186219a825c2c910664126468883ca08f0914342828ea08b208c46187eea087014c055504188ca1a4424384a8a05b0eac38c902ca07f10f410f503d8fde40ee46187faa073046417150379186204a81ac815118a1ff2819c467013940c624480b2895f112422884a6895b12b422184aea05f12c427a502d8dee16843d68778a0571be40f282e2a0530e941925027892a02da812c46d07e5408e1c583baa0434084631862d1815408630a861b1819407e28180fb0a690ed617383290769) (ReplayFast.packedGroup 6 0x186c407c66b12891f9614c86f301ea03541578ef5106616dc3f289a68fc3112c22d857f004a00441fb82e905520a64379802115822bdc58384b10c662a7c29580ed127a03541578ef51dde20cc39785f7101d0c561748299062a1f845608af7160e0d0415588350fba202c3198a9f0a56427c07a883d81aa04323f0c31505d21e6c6df8b1b0fc2427c295863315651f8614c80f501aa432c15746079192202a18ac44b08b615fc012801107ee0aa40108a7514f629fc54785611f360f94538852b01da427c06a8ef483b7238c17482a905ca1bcc37a802100220b2c16683050e0a0c2c30385250a3e03b43f081db14ea29ec49786d701aa03d441e8a55115a2a4c18a87190ef2162c81789a991161f9449bc80902190c5653a86d714f6116c225808b0afe2a3c2b08ee5062a24aa456c6f3072224aa41ec08b064a1c7c3928a8f0f022a4a0edc4ef004a008422d84c3059a0b2c379893701ea076c56086d701aa22b435d883d14be1c7c8528b070f062c2a41ec6d70de620f2456c08b064a297c41ec3871255203e3f288ad0d59076e07a82cf059a0b2c17486f309de022c3d1878f03b620f4192880f159a19ac56c480f81ea1bcc36b80d5021a203c40487790fca162c4d3c88b205d20f607a86f30d7620f430984b101aa0fe408684f71337425c40441db8f1e0094010845b09860ba44cd86bb107a1b5c06a81db214a435a41ecdbf0e322b620edc79b05d20a6436b80d5021a203c40487190fca2cac535883d03b6269a4cdc453004a0064207802108b6130c22e808b00460c9436385f30f3601a44cd8a6b1b7e0e1c36b80d51255266e229844b1352266c3ac49a988a6112c4ca8757133717ec32984ab0871265622d844b133524de012802108b6130c22e844b0046427c49e90cd13511f8617284ef004a008422d86070a3e130c292830b0e0a0c1416588e305d21bd422e844b00461f844ca8937213e24f44d4c7a30f1e251c4a987190d8e17cc32987570eb2266e0c18580926f0b3416582e905321bcc04580f513362b0449b8dbf0f1e044456c88090e321f94192883d14b6269e1c382c8933703d414c86f3011612c436b80d5021e202440587e50fba222c41a8887205e0ab42678327065216dc8448a5e932b1bcc53a8a7b125e12c436b80d501ea043c404880b0fca1f744458887205e16dc26747e18c0e147c292830b0e0a0c1416882cf059a0b2c47182e905320b9437a808b132a1f8421786130d760c944cd8a75125e1b5c06a80f5021e0abc4d0c9911015266e0108011055203b417484ef08b6114c0458089219a03d44cd866b0b4e06cc4d0878f15b21b5c06a880e9343116c27784530b4e2b0458589a101aa164c77b499b93362bfc3168af693370ba414c87a302222b3440586d701aa1f7441a82ae932b26bc2f584270c091f8627780250042116c2618011055203b416882cd05961f844ca90cd1336183c33586c70e3242d48568b369337116c229808b0112169c0d989a70f1e2b044cd89a0934f2b644d8899b81aa37024cac025089600441fb860900420aa407682cf059a0b2c045861308721aec19290cd05d21bcc07a8995158a2bdc36b80d50f46203c4cd8b12932b36dc31680d5159a1a446f047e18042004415480ed14ea24bc06a8db68c0f0c2c18282cf059a0b2c17286f309de1bd44718453004a006420587e10a36265407a86070c4e269c54189af0c6629fa4d3c06b08a60064012840b059e269c4cd89a9135e2bec3c78b2e935f17ac30949a98c662c7c3c78af6934f18e459186130bd618cc589499b859a0b2c1748299011619ac57d879b02222cac40487190fca0c9441e8a610ce20e1c50f81d90591181e1748299011629c454f879b0f461e3c5598aab156e1c641928a570cd619c41c38329154e28440ed82610592181c1d94995925e24f449987a30f1e251c4a9866b0c4e25123f0c2e509de0064008830b01020c1447182a90dea0084076852d0fc2235a4c8c8c910691f86008844b004a0fc416682e905321bcc07a87e1152e29d40358937022220243f2883d05920e341c3838b15b2296c4cd85a112771c943bc493783b607645648a150cda19d4566878d15b11f8607a84ef08a60064012840b05a20b3417486f30116022436b80d521a629c43f085cd0366265c1c5892b85d20a640fa904b055d214e3f2883d05911f8607a82d1059a1bcc0458089021e36ac6da88090fca222c817858b032206cc4cb42e58dea238c229844b004a008400c80110fc21c2418582ff05ca146c287852501da0fc455e8a391276102c54d80810fbf035486942e58dea1f8438487df058e0b1417f830b060a0b94471892b0a3e144c55e8a3914f224ec56e86d701aa29743d1878f06522b9c57982ad106a1f743388853126d24ae37a87e10e121f7c185830511c6006400880811256142453c8add15361e8c3c78ae715e619ac3138ae492571bd438482ff06160b44166844b011602240128021002203b429683f1125628ec560893d153e0354079806b1b7626a44d0492b8dea1c24185852d05fe0c1416882cd011602244d78995146224ac3c780f314a2429c4c849958022112c01283f100421bd438482ff061603b418282d1059a022c04489a714ea24bc53880d501e601ac5778994935326a40d949a78022112c01283f100421bd438482ff0616)) (q (ReplayFast.packedGroup 6 0x76c19b89b9101e260e54987a11615203e0ed8337101e27345178a7a924f215445dc8bd1175203e0ed879d0f422a1c1adca8313810cde1a381db066e249c5648a070f26264449e8ac90ce228a419b880f13060d6c1068a6a940f076c4938ac9127a281c526499186ae2642564ca1916161df45834a198f261e1c5a34991927a26443c98a6b0ce20834514499194be08343388a18928f008c00c866b0ce207c249ec93d15fe1e4c59b493d8f221e74583480f829e2934010801101ce2644407893c924f076c1a3833706de0da44938947127b004401080e714862b743c3893d159228ea56ec95314a22b260688956948725c43c38986928f004401080e7128e203c31b862512f619ac4bc494794761e74522866b0c4a290a407c6370c4a255c068880f128d255e04580871dea3b640ac8e1e924f076c1a3833706ba27343ce8787124d0cde0458087063a24143c987871592277c4df89e3158a06344ab833715992b2611389050f3a1e4c3c38aa3063a2b245358ae114d92b2611389050f3a1e4c3c38aa315922b745708918959b022c0438acc95c31d84329866b0c4a18c45874add8116021c4c38337159b3e3c79b81591c852b2648e80870116063448c8ac58042004438c875b0dc61b940764aa388ba112c59d8b370ec21c6432f8a9f8dc21d6a54bcaff0f0a2c2a491c20d14310d1e22d844b068e16040be892294eb1e743c38b3b050e2822491c1db0dfa0d1c297844b08b615fc2c08923132a29d4482879d11ce2b245624a75937229d458587df03a129d604387a114c227bc3a78240932b0dbc1bb8aa29247076c1a38922925703cc495492392461e1c48249238896116c2bf8995124624124afc111125f42ac45f4923811642343ce87a112461ac438c8953152629b45538a51066229d2491c08b211a257c3a78923125e0af615082bc9247248c553808b211a29d4477833111e529d677688ff01aa23ba491c923128e194c53a495f811642343ac86e50dc2257c4918a758c6225024afca55137e26ec4af89c894ab18c4484492f94ea24bc52a8a3112bf03541988eec868f076c26f84db09ba0d1c54b875512be2a6e4dc8a9b0f3a1e844e08a8715262a0e3358a829537076c4dc89cd14f62c2c517c79f15fe281e3358a9e93731e1c3c48a7a92bf076c1b6835d078e257c4fa879d0f0e27fc504866b1369257e0ed8f851372257c3c38a9b139926e6134879d1399257e49386250c62180c5878b1f0cd62c4a493c9bf13b2278c338820d13710d1e4938a07154e0d1c18e8acd0f2628bc4ef857d12be2b544ab4a2f810e29744af8f790456390a18ec08b05460c724afc08b0afa42344b18a2f12bd0d1e4938a0701160f048448a970afa2a9c46d8ad5068e28be19b8a2e95ab022c0438eed1e6e05447214acd939a24f452f8a3b06623bb452e80d10afa25c2503c08b14f215f48468acd14f6281c3cf878915fe2c2c38c86930eb12b363ce87870f422a4c4e08a870e321d64329863114fd281e0458087139a29ec4b88a5f04ce0cac77e8f4702a2394a493c90508b6112c3ce879314c22a9c503814f0b0a249c4738ac9850e2442493c08b211a2b1449389eb13ce03441998eec958b021c11c4abd810e2cec5608a08940f2af45034aa785420be415c4a61954e2982503c087140e15f44bd895b1583195c11f4a07810e08e45034abd957a15f45038287166d2af64bd828712b52a9e3ce87870f422a4c4f78a870e32195c3ac4963868e0cc44b14aa393de1e844fa4a9f8c4a2bea541c62515052a6e318860315ed2a5e52e8a4d939a1e4c4ef499194761e4c52648b9932222e253cca61160e1e5453d4a618f261e845474a5d8c4a18c452e879315ee435457d4a5d963643545954a5b8042004426f80ee94af1bdc8614a3f8dc2194c2ff86bb0ead1f7e1d587de947325fc524808b14720d2c1998b3e947325fc524808b010e0084008894b01ce03447118a1f9dba05647874a178dca1d6a50ac891076621663f188589423048407449a78bb21602499c12900f522b62ea85808fcb0ecc3f0d0c702210c761cc831c8fbf022c0448103214d0b9617c86eb05420b920edc1db12290b961b482b683b7238c37a81db05520b9428f86dd0a3628cc3848a3b060a189c5188a430f461e3c522866b14a10b9615481db05ca1bd447187df14761f8436d8709060a28c457087a30f1e291452886530e321d5c4ca87588fc30aa451d84ef004a008422d84c30dea11740118a3f0fc21c24165830514622b843d1878f148a294438c86c70cd617ca3f0c6d9149a1e5c3c08a4514a219ac30d8a428fbf0aa42778453004a0064292840b1466189c52183150c6628fa18ac6f50db626bc167870885531bd436f82ff0e11076e17284ef0dea238c229844b004a008400c80110552076c38486db0dba0fdc18a85290a4a03b4040840b18e61f844a087df15451f86319893301aa36dc31681f715563be43498eea862b1bd40ed87090db61b7436c86c911c60b943f0831515aa2b143cb8781159a2b64335861b15910c5647182e50dea076c38486c90db61b6436e80230fc20c5435b86b109de00643f28b1b0f2e1e045898b1f073e1de43358671217607c485e82e28fcb112c22d857f09de1bd431987e50a562acc3c08ab7073e43023f2c2e90552008400880ed0fca253c50b8797128e) (ReplayFast.packedGroup 6 0x263621b84a6931713f42d4498382520732491c92312cd25ee57b861715f525c626986c692cf076c4a9891492c70084008875c841b076c10682b785420bec37282b692af05f42c0420d83b608344a9c6f5129f0c24862493d8ef20c0e1d4867c841b24540ed830306ba0c0449e839f07a60a0c106435d86ba2bfc59987a1150d0d76858894f0f3a29ea106c30306ba022c84681db041a255c48a86e103b6117422d8453089624f44a7879d0dee1c6453d89530eb5255e39681db08ba116c229844b15fe2ccc3c387a1127a2a8c54386f712a71604180839f07a609f40e0867d0a6a14bc0f28407135d08364ab89530f3a1e841068a8706020f4c1cf893c92a7112c22e865f14ce29244a98a02841b255c4a7879d14c62a1c4ff827d041a28824abc44b08ba197c52f8a3b13ea254e1988f92929f1e7c3d08afe86070c0c0ed8709122a248e48287a111ed1c26180839f05120f4a181c1db06060c044a74303860641c21aec1db0dc60d742be875b0ec21ae438c870912460c0c180893d129f0a241e9894785b2080249eca970f3a1e1c59d47098e12076a491c08b211a116c2298b0314ce29245a190710f1606dc59989ad0b5a195c2c88a0311170cc47c8435d8dc6022c84681db06ba222c48a86f70e11222e0ed888b20e2247637a870986121c22445c1db0602222c486c6f50e11222e180845b08a6022c5818a67149225fc5a183330f162ccc14483d3073a26b42d6859102623d621aec02100220d743aec12101cd0d76371835d0eb61c64445435d83b61b8c1ae830101164234043875d0e321cf44868a5f16161e1457f828907a608fc1cd892313e9243618080870f3a1e1c59d828907a608fc1cd8a2c8ebb1b8c1ae808b211a1d643ae888b9486222c51d878714a1222e045908d121a1e1c4458a6c921b022c8468a5f11170ccc56a475d83b60c041cf83d304fa1a4c141875d101b1e74482435d86061c643ad8a5b06ba28ec3d08a3086bb022c846835d14be25c453d832915a90d76045908d0f4229844b3896315a90cde071858085cb0d6c44541db921a076c1728a9a860726e44c142e585ca0484181890d03b627040e081bb101a0d7446d83371239203e52880d715b10cde090845b0896142c28a8581066e203a406c2e5037607040958303121a076c22d844b127a25c4521879d14ae0e7c38c897b0a1620342c0875a927b0b94181890d03b624f448eca57120a1e1c48e493d85ca0704090890d08b6112c28585811279203e04589cd139226ec4c5880f137d24f6045808715aa255c0a9815d1257058471d4303921a0b940ed8a79149a24f45648303073e24ac0dd880d14b90ab614c8327055a035c47f492b873e1bdc181811b125642ec3bc86bf128e0b8a495c44b004a0044285851507e1203637b845b08a61ac435b8779101a16a241dc3a513191f8e3f1883a92330a64156490d85ca149c0ed88e3066f18ec47d431d9192221a172c1db063a0cdc172894f121a1df448c490d9256278c5a387951526243456c895301a607144c34953838a2b645a3845b0896022c0448587130e159c7728e910b9a06fc79581911361253e0ed833705ca0c740108011129e278c5a38795152624344a9494f83b60b9418e87890efa2a3c0108011129e254e0e280e8929f277c28c863b156524ae4a7877d12a50b9646b831d133e071419b81db0dda265c17289c1037e23bc36788e311b6247446f80d1072e24aa172c31d133e0714010801101ce267c18e80210022071417280e8932f267c18e80190022265c26281c500f642fa4e0c2a106d20be437282b8932f238c18e899f132e076a4dac7851239265e00c801100f606fc0e285cd004218ec47f851905ca28cc4cb896901ce03446e0499f866e076c47b89958f1224724c8c6f9135d243628c863b156d0cde18e85d903b60c7419b890d0b9a1c6437b87b70ef20e941d4899113821e7c4ec499193221b843ab8659132a1e7c3aeca630eba28824cac637150d264631b86311625243638c86f70b9a1de416a866b0bb22434370899113aa185c4e849918dc22952486c90d08ba116c012802300421d5c32985f30d8e130c28688fb11c618cc484490d8a3223ec471862712190d6e46888b6866f0cdc1ad475d841a27fa1adc1db06b61d743ca8791150d1d7659b879f151d0d6e48c81db0f2a0d6a19bc33711ce076c3ae89910ce223aa4c8c39f131a0834479498d8116256e151872506490cde46b8337063a076c4ad89110c6e238a4adc36506d6238c008802101ce0e7c37b8019078a17340df877900f61afc4a382e311b623bc46f810701a237042869098866f0cdc0ed47df81ea03cc4cf4337866e1d7648c879112210cde043828704710c76482833703b61e743c3875d063a29d450c8a0906da2af21a3c6570ec10c760ed879312321d740ed879d066e0d1c04580870e321f7c4ff836d063a2b143ad818d14c61b944bd8a4506662b323efc75d0e320cdc1a381db0dfa19ac3ef852f0dc61d6c1b689b48fbf1d7438c866b066e0d1c0ed87df131a256c371875b06da239a4c6c39f0dee0a8417c880c92b7008400880ed12b61d8432b89b492b7022c4ca835d06da27c44ad89eb131a279c407c0d70ac604c4772475d83b61e843c3879d066e0d1c37e8a7913de2a1c54986570e321d743ab83770dc614bc3ef81cc866f))) (q (q (ReplayFast.packedGroup 6 0x1ab256ac13b0016088a568c04302de03040774ac986263db2562c56b137f225443d44e788d2139a039c5cf137d01c6039800100e12af612289de8fd709dc3f588b5105d296e0258a5a89cf0f6c273857e956f0eac3bc44e789ce1364551480581b622d440248bb817604ea452c8bb1149204e40988c310b90c7e151831e94c311c45304ab380ae27ea4d7c545135d2abe2eb85849547117c54dc64d0c961b1a54bc1ab1429221e1ed8041086a0fca303c607110d29860438a609527118c2ee84a694c306045304a8f8052117a545c10901d128562e98a14950f1ddc2d64a838d661aec3af4a7f8bba263253dc76f0cfd29e636c875e94eb11a48404a718e3e0c7a536c3e10d8d29ae2db856c94cf0f0c0e84a638bce26fa530c23b013d297e262856e909322ac42447f9909e1fe252ec4db0b012256462889494b707dc0374a578a8a1dbc2e285ac94ab08a47f44a518dc61d62522c08714892936060908e94930224522c0570161290e2388089147f060404d4a3b8062024251cc27710622202519c6fb0dee16c2518c6fb0dee169a517c08f0fde1fc446188c510261fa409b800700dd28b60c181d2922b054448a4a29806201ba512c137017203a240cc8ab1031288634b867e943313f42d34a158ede16b2504c04101011cee39d87470d8d281e02e84290819280e12c868293ff04844fac4e301d127c6225844301610f0e1e183cf05c527be222844b13d70a9c152802c93cf07dc5b249e3824e01f24efc03103ee41b24ecc7d10ce21f2a4eac7070a5d20c6450883093a31dbc2d348df8072237a4e6c021002611cc05049c9808e11a427483f08cdf06940d482e28b5f11b405045ab8b5e113c2d546678cde199c22f493b8dee0e9449d47798dee1de206fc2a101be0bf415c49bf8d2a12aa4ddc5e503a526e603687fb8ff6230c3f349b58242074a4b1c96314f2426c58149b185a20b340d949af8b8e161243bc877088126b642f887a933f00e44cac091130f126c4bfc7f9109e220a4bdc5d90b0925e63f9806f119f22d43f5435b86b6233a104c77b041125d636e891c862f0a6c098831692cf2344467496394f22a2a4a7c53f032204da4a5c8d70121251e3fe885f918a217a48ac0bb011e23fe09b88f7a06e1fba46fc8df011d23be26f858091bf0f9c46bc7f9109e219241bc86b116a1ffa41ac1830b091f9644d88c310f11f7e81e80a888a7049403e42ad917a20da106c0d51231082615688fb03b6082410684530b9a17644a985270a1a20d44a5825b0dee1c6481687790d260e143b08327210601a446b88f705e21f7c3f248358412076c2e688350dee1c643bc883b859a251a41ac209041a076c22989531295202e0f08259059a0802229c5e30b9a1174229830105121a8410082d905c207840f283d30d061cfc3db42ad841217640ed8953055a24523eec1591dbd0ab610482ad05ee0bcc47b81c711ad0ab6208883b041a08240ed8021003200444b1851112ea253c0e2828901d227040df807d11fe23bc46f88db0d9a0344079810d10161f7441a82ad20ed253e41d80110896009420883f1041a253c51f896692eb08244b1851111ad258e0ed883b12a610442988209038e10442298019004a102c41d81db041a004422583f1129e258c37c81e5135e259e3178a7e929f20ec10687890022112c012841107e2253c3358963947e258a4a7c0110896009420883f1147e18bc58f483b8412178c0ed820d12a61b8c2bc85190a0a114c22e8019004a102c41d894e92c7188c3178b0e929f2454484862f11f5252e47b8995122924f60f286129077194c3ab86a10d721c6413f883b0d0508361068910901f00840088a10841b08240ed845d08a6112c044802500320834407851b0dc615e428c85050816252c49e4945873625124a5c6f70e320e7c3ad8757128a0db432f867d107707944d7480f841a082440786f70e3217343db480f83b6083410481c5004200444a9880f1382071c074480f8bb2071441d845d08a602240e3880f14720efc4a2867e901f178c0108011038a03bc22e84530f0a203c34386891e0609f433f493d936a245241dc97f0f0a261a106c20d0412076c4a98a8b0f0a2a4c41d86e10c5229fa41dc7190dee20ec16685cd0ef120ee4a98a8b107618d4538483b8b9a1464012802108b6143426187190dee1174225877912ce24f2106c20903b6116c01280210f3e083437b87191076253c533838712c61464293850d15a2252c57584c305e203d437984b10b9a1de449e82d9075228944ba82650d661b943098a4907f20ca450a84f692eb1bdc38c845d08961de449e82cd12cf0b5416c86c70bd6176438c89790ead258e37b894f0e321174225896303ca17642e68779059a0b544b3875712ea25e632f90b3040125d62298025003217ac4d786c709f6102a4b3caaf0dc218ac58b4963955e187c593493d8e321bdc22e84531279167637b859d0ef20b6c281435da1962462106c78d0f3e076c4a98b428413076c104820d12a60d724a2c1e104fa0962106c209041a076a4a0c0190022248e094807c841b0c04488820d101b1bd4862420d901a2452104c20d12460da41b781db05120c044b3899f0eaa194c3488201041207944b1812911de25ec506894112ea185c4bc494181a2251430b8940933f248c0ed82890d42080c4cbc4530896) (ReplayFast.packedGroup 6 0x44e626683e6a26f29343fe87f1012544d62fd9118a26708d483951318fde0252897c3e90d0a4482896d03f1b8144ae22184510cbd44a6058805f05c5449e27183f6a24b1914349865ea24700f404e51218bea197a88fc3d700a2105c3ed886507cd42b60fb842300de42b41f3511d892616b288dc6490c8e446626a84e10d8d445e29e813aa073049c81c51158ff2023a889c4111245444620883e8a21f0174217807ea21b11ac2fe86630dc60fda885c5fb0d8d442602084e321e938f671e8868a20f1b8c3ad51058476026225dc4bb018d440e214805d00f9440605d8155026d43fe81d80a8a1fb0604238809ea11b0114238908ca1f7006c03e50f990ba14f441f50538922414a842c2f1076e03cc84250f78dce180287ac43507e143ce02e802ca1e313f420450ef8fb621da876d0ad07d143ae07486e921d30bf485050e7882e0f9a872c1290105438e00780b0a1c3224c2b550679062419a86fc46d008a026a86ec3d10391436e1e881d0a1b318ac316806ea1af059c86250d58b9a16a2868c609080b13bc20250cf87a21a5c14948b182be00dc04a44f1808e0fda264c167160512d62a888b0817b132427880bd0969433636d85eb0c01046608c8a70a197010402e842900fd432637590a0a18f14f445d50c58182051a838c3c120e1430e018808e9617047458550c188d2011c27483f6a17f094c4fd50698a7e2312817c04b0151045608a811f05c5407e246840a9dbb094c24a80b49b83012c0554b07891e018c05b4b03818203a257fc00702791c9639283a5063d2bde0c8894f000e02a2543c5c70a8a12442d64a7183f607f41714a63891e018c058421f8156002410f4a57a07629361239042942b40ec02588ff848e02aa46ac2a31605234624a8af69193015c83446b98d722bfa463c6fb203d231601b88fe918711dc76e48bd88ee3702042c477010922d62438a6280e7124403948b3892a2c1a458c491142922be2488a869153122c45443e787ae0f9a1f5c3d707d50fa61eb83e889eb1bcc27a48a78de640ba380c6ed0e0113de37984f68ed31bbc3b4476b8dde1daa3b3c6ef0ecd10161ec840487fb0f641fe440387b2100a200c3d908010aae14c82aa855f0a6415743ff87b20ffa1dac387076922860b38a4c90b70a8c538484f8922295a408c85b10210b2645e82c88fb7213c3ed484d909e213240dc84f1035200e427880290832314420400d918a0032447c8a7111d222645388889137232445748859192231a40fc8d1103d21d645088d49097228442547d7916a1f5a435c8b510d520fe461883e8fa7230c3e948739186226a356c8b30d5921c645886ac896b221425a444190ea1102437c873088121064388440907f21bc22042c990820b223eac83f059100363ea800c8fb71f6c00647d78fae00323e9c7d3001942f60b4809b088e051a821c47f208542ee02083f2932f178c4cb45af810e16ba49ec6f912791c263da87088f6f1bdc3db508f8116423a0a4c08b0291051604581448297022c0a5414d81160532207c3dd081d10261ee8408a04f022481340b7811202da192c2a306490c8e1518322828f022c0a344c387be130a04fc087013d028604380a08133021c04c43f187b60fc2063c2a7018d0ae615082b88c271be4309440b87ba102a2f9c3e10be50fbe1ed83ee87ef0f6c1fb43f587b60fd21f9c3db07e5075615281d4816b022405a40b1811202c2818c08920610276043809c8137021c04d45038df6140a059c495016527261ed89c8a16b122452450b38f72254a0edc77b03b54096043902490530f6c41448ab898a160244fc8ab113d23fe0a880bb11fe0252858c05d023a00fc857c42f00f942b642f87e8a14f176452e509f891a117a60ac5491829426e1ee8427139129762348a5ca133122c4c54a4d8112293284ac443089e1602125c24b05c542361ed84db07ed420e24a908184a619f283fc12903a541de020846907b6136c21a83f09e5704747955071879a3dba836c7e90ffa01b40548109031e072a7b7c0591edd3fa61e0825105253dbe02d82e29e573cac0744a3f810e11c451f4f598212072a7a3c4910a8a171c2d44f2b803601ea787c08708e2060401e809a9dfb104c01c8e5309393b760188edc8fdb213c3f64edd9ca6021273ec469010e41fa729c87b1c7b1fc40474dc188321272042c41b0939020e041800f0109176e23185db095536fe0288a289b6b172c3e740b38112018412a80b29b571b843af4c7385f6039a60ac5470d8d210e164885b108529e63e68a790f9d2056462881498230f6c23083f097ff07dc0384b478fd21fc646287f096870f7c22f4b3f8fe223143f48b36967717242524b3780622b7244bc8971156218a599c5450b012cbe1d88b1e96570c040e94b27964e39f40ad8e3c964f055c0b18f6e949b067c5264b238e461de258fc03103ee02448358276945f00c45174b1b847640ca54bcc1117fe1e1c60a4073952e111c0394b1781da0632589c08903561744231854515ee12aa587c057161700fc03d4b078ee2095c33f4b0394e21612190c2a307460c8257fc6bb0c9a184c3414afb974a2e743c38ba095ef02d433885ac95e70a8c19048ef8b8e15144774aef82520742575cfa908ee3ec2573c03115cb024c3f888c50fd22b72570c4b70d8d2b760fb905095b31c1c3e548af915e)) (q (ReplayFast.packedGroup 6 0x14f4880527d892a292293dc8970add21364268898a4f317941e581d29037206c44c411f823e49de1e681d2a4eb0f9c939c8970ad5450e08e803f07820f1c1e690c91ede02fc8a15271833e02c2937c97f093d49b6091926b8562039a934c22b0439499e1af80eaa4cb00dc0af808ea4c701441ff5261935a0f9a92fc15924bb00e404751d1892a27ea559c47323a1199624a8ab28cbb197422486648e3b078410041e7805a27ac0f382e28e371c6c38e845ea4b7181430091ad808e109c8d64395872a1d9a92cc257035202d292bc413093549561ed846908bd494e23881810b01494623185dd0955493e031848f13f5083636982f106820832497c6cd021a24bc380524d871a0eda925c38b076d492623090ba81bf0dd406f524781e620f2922c1410641490e9218bf717e6185c5f85243a48618c43128c4aa487315430d8c4ea48311e424c87e50b2948fe3ca82f30e02249e49383b6a47b1914330523b8e321de291cc465094929ae29c8a6aa46f1514248845ea46b1a4c24a867ca467480482152318b6a12624ffc0c113fd48be9018084a40f175c903522d8c7e1cb4330521782d2485a915c6450cb5474e8e990c4a45306ac0e8522788b2197a912c16d0a961602911c2452085488602181870141487e0a7856c8c93134c26e8648a43b05bc862521b9d7e126a90cc1812329046e095811b05c5485e0d181ca93a312444e85215a1fe1f9a909c16703464312908c19f039545fe332865f0e3645fa8bec55122f9483e3eb87f2a41b124c0d580b0a417091405a520987a2074a902d0ff10f148064018882a3ff083c05551f5907e21e275fc7ed1105032e21c80cb1ef244cc7c94a5d831e3b72461c76f0b5515768fa8400819710e42088f8d019600bc0238e431baa3e2c8ff84b388ee480446140cb8872032c2088e431f1a375475f8f8b0062138c1ec805123f612cc52e92050fe621f4047849b029e1574090884101d2084c05c800c896747ec02883d90062138c06488c3117a053c43d887910fa219c46783ff1b7e01b40fc810901ea043407488090172425c0068213107e14dc25990a709ea14e47c752078e9215fa52ec47714b9032e20880cb1c86481c7c54ebf88f63afa903cf8d1baa47ee23b803123f6460490240cb8196390a901c86b10f945c6322869304a6125405991710cbd032e7c584390822032c6ea8f8d08ee00c490287f1011e47fe9018eed02a2057c7c7854b1e6d297602888cf10d647fa2aec5b3029e14dc2ae8a5d1f1d481602887e910d247fa065cdd51f1a11dc1ec84110062014446188bd10f621f4467806d240a2104109800d01963bb2902c4390a6e480e0a790a71f1e057c776520180a2023c3f787f310ce233c8ffc4010c4236fa8fec881093947ee01888bd1fcf25fc0484fc18a7a210275fc47708f23f0475f8fe723f306ac76e511d835644728fbc037012147d630d9050a3e740ec4154aa387ba2a8a8f8d03b23c547be00d8080a3db191433f50eb808a43aa579c71f15e52c3e0928b0ea3d707cc14751e98fda01ba8f3c5eb0d8d47962a7854d239d478e029847f01514786280840a951700d41f3806d098a2a2a875c0c121d62b428e5c4e32395477e52283a715652a8e2468aa2a3bb091c10e519f8296467c0a351db885e2326247805d081a232420551d980ba0f7421788a8a3af11c40ba809aa3ab0ebc14951d38746052a89cc03b2271474611a809c8aa715542a991cf8bf617f436351cd89b6472e21383f0a39307a42f781d4a38f17042bf51bb831e431288dc04107b611ac85d83f10bf6446c8dd9118a1c340dc87051c58dc21802125c0b1049627ea8e1c2fd057147068c18094a37f15148dec5c10b01092e1d3824aa377155422f51b9848a27ea8dbc7e90fe2430a8dac4950161150e02f806105c515062a08543099e46ce4448870911b192422f431d896213d4267831d111946c62359108a35f011c8d6c46b09c60fc28cbc3dd232d2c0e0928b02a13b00fc84e51ab80ce0b8a8d4c0c1007e137c09280e8a34f13e426151a5815240f404744eb88de1d3c2758586a3471914829c08b20a546862c3814b233f0e8c42d516fa2de1b1a8cec04b00d9466e8c1808ea33300f404d51978c8a427a8cac473046a027a8c9c191118946460f0918f860208028c6c481032202b28c5c0e70dd603a28c4c1ab092629228c3c495016619bc52450bf892a42fa8c2c0912307235c1f451818fe20242324c64922ff191c36351658072091c8b29042a193039c86480e8a2fb068c0a3517b817605444a75179880245de12286090cf92276420889ca2eb0f6c235845ea2e7454c59b5171932219f24d3c4c5134d27d602389f4a29712048a5516f8186130a8b6c20316c9295e59b8a570fcd03c62008837208503ae078801301d545ae3218220a2d328ec8b3cb47145145963fe91638fe245861158090a2bf04ac0e9515d833e02da328c46b0bf617f41f68c150b0e194422f515b8aa61b1a8a9c7e90fe2454a8acc46f0cb62d0e3a7873d182a2d0c3635157833e435a8aac3a110b545468a88b36a2a708ac51d5151968e28ea8a7c15f099a237a8a6c04713fd452e0c880a8a2931254522514786120802881c0412205451621a807ca28729c403d51418e861b1a89fc46f227b1d2432d421f8fee1fbc413903b043d44ee02081292205) (q (ReplayFast.packedGroup 6 0x4f5e2f184aaa7ab148c07353d381ea04329e8cedb02b238829e7c6d512314f3617c93cb8dca4282999c6cf266543be04590eea7931c343b4529fa53e430a411c9670ecd088641190370442087421f800b027548fe365923ea78f0ea491d53698a7a4da447b8092a78b1c543b451b78062012c8db806ea7870bec85c53c18bea466a896c7ef20761fdc413912ca77f1a2c24e53bd85fe0ae28bcc47f22f14eee1b98586a773055c1898849812a0d5442487f4a76f1de433c4aa78d32494222ec6eb01ca2a9a225c45d08964ed634e874b0cc1086610c883ea1df0e8484442118422085487751378eaa198285ec22b226d24164838905005927c60cf8169217a026c00d89f0a76710ac256506b84e641ac04a4453807e114a9d8c6db12394ebe0f28200a75b22f49a98878a757091c919d23311794ea613882ef04e54e9e11781630125458e8b1887aa6f711ec02581f726f54e963a986c6a747018c01653a18a021844171539f82de41e29cec8ff25bf40ec96f52f189024bc29cdc2272733091c8f9c8ff23e609c29cbc53f0b72165a9cac42509394db6233907aa41714f4189936d0016482a9c9c4570d05235646a814a86a70ec41a950f180a2106c8785391891e018c531840b031e13bc2cb537d88ce4c02878d37d0109122e24590f0a64313f4990538f8a7a4db24dfc9bf0ad94c6e6e081d9009602a4018806d01e60e4c98d538d84a6493a8fad1f509314e2e0c7810903993f8e1168fe2a713085c0065387890610b49c2c05d08194d2e241934aa70704242d981d0a70310949bfc47b009612749becebf00dd4dee2129379893a3afc51453778836021475f8dbea6eb015c8185373807a40ca1a9c73106a528b61e38a2ca6e306840e4536f82fe08c404c536d8626056c09d40c5818a06740a3536b85f60ad29b4c159026d4d9e9379264a6cb16d423c849ea44f111c913536380820fd23b5c3970ed54d8624a80630c1e10322aec03510f621e443e885f10ce233c2ae83e8a6bf1a2c2504a8f8116155418d8a8ea6a711fc9a9535d8bc62bba9adc64508de48dc591845ea2f3014c81d886722f202aa9acc473046e027a980c5c9260143d601e846d21e9482e81b8823027208740c7920aa6af00d421083e6a6ab00e41f3535390ce40ec029928101524a76277929ca6a3118c2ea84a4a69f11bc22c864f0b0d4d3624185d5269710ac253534980a210029a3c5c3094d4d1660a857e9157053c455534387ce225c2b453418d6613b299fd04b041944562f184a6913315b488a8898a67b111c25348a987ba109c454533b87ba22a299cc74b0cb94cde2a2920788de481a99ac1ab14c520f634589de85830bac41e411381ee229a085c1130582042a999c2ed0e014cc62339198a35700c498b406580ca46aa997c0eb265b1b7c995c2ff21414ca623683f0a64f00dc047897f25714c9657b87eea647120c2428502a643151424585a6a63f08b4048531d8842012c23d87ef0fe640ec46780ab015201bc97380f30726076498dc2f520914c6602283f6a62f012c23d921ba43601b298ac1250a694c4e028841700d94c4625884cea61f126c1138fe6a61b21fc24d4987930e023a985c68d0941427e1ee909ea05f012c23d902f0ff64b9a984c063091e102a983c68709412a3e547814aa60b109c1f753038842126a980c485094d22e645c82aea5ff11a41fb52f788f64bda97ec32b17194bee02083f6a5f311fc94052f7883e127297ac47b09354bce2a590d6a5e3064481752ef82ba023a976c6cd0e014b46238818b0141315637682f701e60b225fbcc5517ee18745f95215809648540374c23817600dc968813a983b4b3c7274c19982e08b47274c17982e309c60e83291845305e60b8c1f066a306260bc32f0682305a18ec58f06394bae0fb8d10a5d311e475a52e7884200d403652e580720242962c47b015526e623d804b137202aa7f5ccb9009631e26fad2c51fd637d2971c18325c31d342c152df90f2127296ec879093d2bde81b903b09022bda96dc81910fd4b663f8887b09394b5e347923ca33700e48cd52d581fe00b2969c60f081d4b4640c87f501294b3e7c2822f1f25029e02580a6a59b1f8c35652cb8b1a229a964c47b01594b1e029847f015d3fae211841d1fd54b1620f8419084a37ca961c47b09394b0601d83e6a557127401d9260989f4aac62752bf83ee378295ec459088e1a3c32d4c558c6e188462a52bb8c3e18d431c8c0a929700e44a583e6a57311dc24e52b788b2113c95ac6f90dee19e2959c04b00dd42b601a90aca3fb09cc575883123f94ac681d9042a55f4634956d035129d4aae95592ad0c7218ac60352ada55630343198c60a55718d431d862f1809313e9558c4f189a18c462b4c4f8c5a18dc62752ab97ea2fdc3148bf0a5531a2c45e52a78026003c08352a58fde0242951c503080e14d2950c4870d2a129294fc04b0fbd28863b78a20a53b063c2d4529b807a01f294cc15f24ca418c2b5529790f6217c89c52958a7211e4420507f87a241fa949c50908154a463f987f110c221ec1f3849b098a16cc2c1458980a610022c1c583088e1622947c46701354a3601e8ab2a51712242535289831608c404f52878026026a942c30704094a0e1e38290a503014c1ff527f8aa2068c2d448c9808210a446440dba18e036c19a856ea203) (ReplayFast.packedGroup 6 0x33f48ab8cdca6d34ffc43c5329845a4ee288fc035223d234604488d0a3871b5c8e1531f82b24da28c9c53f2325308e0a88c22896700c4259492f85ee24ba923c2eb248d43ae8758c7e817b0f6405e528188fe4a02977c68b26f54aee01d92ee97ef4aec5fb526d807e49b28fdc41d23f54c66184871ca46b094c91a514f87ae453a97bc473283d162623f858887230e449e2444b8466112a969c48d25a54b8e2ef92e2a51311c49445259892a49628d3c54d234d472e02391ca896b068c25a50c782aa431a910c471244111761b3845ca3ff0da49e651dd808a4ca263fc46d2631037e37280de98eb114433040a5814a31d468540a598fe191405291bb8eaa11bc11986930cc146a61198294a26f40d409e511797822e943ca8bc2a08b33e424e4d9b88de44da14ac3c70529361634592f69aef152c84f4d67812241141114cf9935a0fa2052cc7f19f211bc0528d1b19de022c2a5919699f3344c01c83d7053e0a7402987d30fde4c7a667c14f237523be14d829d045a088a2afc1732351029601c83d7053e0a6c05281570abe35ac24081910a7e04f440c87f510021104048820f2319157e2af80a502ae35a42378151199e053c4774225890a174482d40a587ae0a7c14d829d241e49743fb87ef104e40dc09a813b014a10fc1124cd9844e17d43314c838a9605b42c24c8182da152c4d3480580720a7c14c880524b931fe2af8d2a98ef08ac4a54c75807247743fb9160833b06740e44c658a72165a581c7e50b3112a621584a88abf0f5c2af920f009631dca1a83d70abe483c0248053199e512422948d382ce06849f083990399157e47b943516060a5c0a781630abe104420a842311a6333466c8cd718de50942f1812903a6072c04183bf078a067481548d391ee121c14b88d308a632046328c7518fe102c20680c10632178c09085010c220b8c634c3c503a5234e63b805d1a35157e0a7943500720f5c14f829d0abe333c634801b001e01243e9885d19060f9a437c6e90bfd157e581848700720f5c14f829d00a611fc3e987d7001a217446987ff10d20f9c1f490430802158c2b3855f048a182430a861710de18fc33e86830d221a543b187a51b3531a65818c6900720f5c14f829d18ee012c3e987ef0fce2174048806f07d2089c0fb85f51a72342c2329124990713145084c699a3610b62168452960723dc6779435199e320c6348b032886131467c804908a533e601c83d7053e0a743e9885d083e0f9a641cc6919f223dca1a8c6f190631d267cc47b00720f5c14f829d00961f4c907885d10f24d5c2b19302990731a401c83d7053e0a74a2087d3254a11ec1eb829f053a1f5c3ff80ab0152063c86b8537041e21ba634c8f7286a2c0c01c83d7053e0a7466e8cfd018233e40a781631ace508418c8d85090214e46348c8300961f4c3eb87ef0ffe21bc8ff809098d331a414b803f287533e6a1a8cdd16060f5c90780490096114c64148f782b2497c47b9116991300fc229811d02ce0464838937096073224a23816302b2057c0a7841100720f5c14f829d1a4635dc9aa84c50ac64bd443d800d00a6511467c803f160535de208829f053a217443087d310fa014ca05944519f203042178d63284235daa24c42f1a35511e208803907ae0a7c14e94410fa6217443c93550ac64bd46915441809631da644c41107ae5104907925d286a012c3f787f1190631bc81b887b2816445c644921318e95106a20841107ae237c92e9435098a1fbc81b911719f2510ca22c42f19b1510e01f811d099133e62178cf8a22f0a7c14d9116a8830f5c029920f853e0a7401c920f24b90c0e1818678a87f06841e081cea87b120c2168a92a87704749368f6f00f950e608a926aa86f17640948a2ca13b10bc84e543580720a7c14c9265099a50d28eec82704564772a1ac15f100b20143f948aba6aa22ac92e543387ae237aa18c03d013116be02285aea85f010c0bc8098a85b10a485d524988664922a15c549239d477614d829d23b950a602892e6a84f11dc20d9348a84b120c9c251c78a8a471aa11c9ad09310c660b583190342051208cd42300fa046403f542380b6016481c8a71010550860d1855102d6051aa0fc2370139507629c9298a69b118c9a644058c1210142d4541b91ae22c2a0cc03922c13cae01f8f2aa82f015c4915415847641caa09c059264614caa08c147089e02c2a07c2451b81416e232905aa0db012c83645738ae6117aa06d0d90939502e23c85b50935502601a931d0121501e262894aa80b08ac4ef521d88be29b61ef8a6c94b7108c52d51a188e2061c060854b23424872a01c425175550068bc87e6a7ff0f6429c847d107d4ff62d08778a24f011c89352138aa2484a9fdc54b02da429a9fcd03b11fd4fde1fb93f5a20e196a986c56b08f2418498644a9890612a29f9c04108520fc28e6c4692399098e42e886510c240ec3f6887d015601bc131849ca7e344e40865281882e4a029f7c4fd0a594fb624080a8a7d7010c05053e9848e40fc47f51e9a3d221929f3c48509554f962f184ac8d03015c85f436186c2455233dc68108a219ea9f1c4730141438e947848921c54f8606081448cef181423586008ce719cc33b845ea7bf163c08951c381ae158c98840e38dd6038c8e153dd85ee4bb29edc06904094f6608181b28fc303cc17887e12495))))) (q (q (q (ReplayFast.packedGroup 6 0x461c17d83011e8641347db88131df141360bc904c987716ec3988313187544a60319128a343224440893f0a2ab05f4074512989fa06ac2e686758b56103c33a80b6a22311e4918508fa84644e2831c17b078a0ac4826c1d30a3203aa7b4c39b07a537fe37a85329b6b4f2c0754d778996131c82644d789ae35da6c7c2450cf50c460ad920a84930c441244d8b8e4e0c8a6c1c611081d35de06191a69ae7053c0754d6b86e603aa2a0cce119be15047724d5988ee35626b4c4f913a1359e25891b32621358e3b9872a9ab301442ae80849aab00ec2668ccc9aa31dbc6da4d47830a026208bc03f022e02fc0744d1382e2052a07cc0f905c5321612b8b0686a3123c64241b1892606c41a8814c9a17091492745118b6214442d64d0595a205bc238854b24424eec8d04cff8a96052267ec415084637fa67bc4711aed1d4e67985810ea63052679c5850b06137460a4cefa0c6025266ec53d02b215b266bc6f70df606ac2d84cd387ba10e447e4cb7888e1164330424b80c2092a642c6f90df6018c2074c81833e052263ac46f0cba4d3c3314c6f899a49cc89c48d7812a235c1f34813a272204c880410184a648d492c8645092a1a4c33f810105221afc1e887789843506c89c4c1b80722af67f3849c934f1be4207498b8466366a4bdc46f0cb611642bf48f7888631d2477c0510ab9228634e849304a6191453d48858a7a14e47b445718ada15c421d83e509350b0e15382a30295029605282c3196d212e209849c9093216c0a54821883e4efa402c41325711cce2dc849a858700e41eb829d053e0b0c11380910fde1f4c02487f7104e0a6c10e824523a11aae02490be858702941618cb68d4f05b40cf908f06a3006c05842c3858612241a8869124a11a3620883558bc64a2a1a8ccef06a217d41618489053e0a7401c83d7033e02c402487d310ba4444820435199de0b0c0cf944721ae1a4491342c38586348a1a7c55522b50b1602b84528587107c16185f5069e00e416283e8869f44a468542c591ae4582161d129007225ec161846f069e0b147c6822f01221fdc413884b06a2228466e8c8102ba2012162d12912f60b0c1a7846f00721a34162822f01221fdc413884b06a30d44331863f11dd0d46117829b05321cb43a4835506a2055c1d88d04858b44a414f829d00720f5c67b82c50fee1fbc41390370fa6012461086a705360a74934821c8d4f0a7c14d818f035604f429f8d6a8d1b44a44bd82c3069e00e40b6854b033e051c014868d045e02443fb882708de0224477863f092a117a346c2c30a96067c0b68147005225ec237868d011200e416287f310c217642c285810c9e131422f83e7091e104c6b142c5a25200e4162434f88de0a7c14d80391a8e0d3c6798157011e1fdc3f78827206e04ec21f88ee869f04b40b6854b1ace05744d38804858b308404842c392f644a41618d511f1a360c42488f7286a1cb467e8cdd19d2455a161c97b0d1a1a14894898b058623dc1628cf710921cc43478d04858b50d434283d7033e0b1466b822f02c62124907872d0092114405b8a49048a277c63742c5a2ae111c22c86630e5a212468942c3814a0b1414f86ab05861a9c14d8299007235a411780910fee1fbc4259037157a33fc0ab813502760d541a7853f0762066c399888510412af601c83d7053a0a7c6b4822f01221fbc3e980490fee212c342829b0532067c60d8cdf02ba0d543968451149202dc55e8c849837067c01c83d7053a0a7c6b4822f01221fbc3e9804922ae059c227844708b24f8405b91550cc5262e01c8d471aaa363c66981632426306c047497b931611bc3aa81830cc611644bd4ccd87ce26b64d684a093171a343429129053e0a6c14e803907ae262c6a88d8311ee33f40cf937093173564a23898b11ee50d4666498b853e0a6c01c8cff19be054404787ef0fe240dc43d81350276063c21d85370a7e127c77e8d8b0b6635cc249898aa88f44a4669819f053e0a6c14e803907ae4dc611591610fee1fbc41387d3043a0124934c245204d334e66994351aa935666ac8cef9a5623dc6774d8f99e623dc6aa4d5982f644a414f829b053a00e41eb819f22ae484c9f0844f088e116429b86630e5a0d7c6ac94190fee1fbc41387d3009202dc12292689ab335546ac85b526ca21ec44a81210ad213140754ce9888e11643314c1b8fe2356443d93648d1b44a4913865d0e5a1a346748c1b11ee50d46b3884919ae455c67b484985360a6401c88489acf33cc8ab8cd2909308bc0b1884899d344a414d829d007211bc32f863f1ace3086115822d1a8d306e14d8299007235a46aa822f01221fdc425835502ba055c66f915719fd1a3632e92270eaa1a346c188f7286a4dc2346c65d0e96489c8948c2111ee50d43468d05183633ca346c74b053205ac0cf91570292334c674835f0d1a511a610c65d0e961d546aa8d8f18371a34115829b0532306c1af8c20a88f08ac60d544589064942894c0a5225232daa20d26f011d48d624981ab016944a6349912888a3110c2288662a2530a5c080466f8d621aec302428f8cde44a2080c253092a191491a90bf0cfe0a3c14880b502020eac180902aa8771bec08182e2a84b0dec0a08382a83f1d2c91d53cd851e0a441808204a78b1f4c3f353b988de1d540c189aea6f71b843024cf9807222f42098cf8a6e3) (ReplayFast.packedGroup 6 0x3cc8ce538382f6518a533d13910c6418440384cd102602ec533818f27060362a40c3e907ce31d62fa84c518e9495e0949473086e020c1428b7883d711dc92b41e783ce07ac171547f8bc6416aa3ec22d1dd951ee3a485df12f551e61168dd4a81f40eca0753c188de197465b93c10b0951de1168f8ca8eb370c8a78e0c801b082c00653c580962174432886120761fb443e93c4885b017421654738bc610dc256547182b22bdaa26c91d0a69120e241944ca8df0c4c21d50e981de43a407452e1890a170c970516f80724acc23f92810de6412617a804b1b8202a40ec904895ab012c6e080a903b20e4c42944eb8182059c0a5443d88de13ac2c3873d22dd10ee21d843d15a946f62a2817d237933be01c816319de51aaa36c17b078e074aa35c73114d54fbe2e693eea8d308cc99c504981e60e4c824504788f64bd482380a8a8cf3eec8ec8fa8a8b74ad4a2d53c1829e4f02599c5c3166551960b380e6a8c70f1c4da546186be03ba512c53d02b20f5c92f88df0fde131481b8a24a8bf1ff481d885f10f20f9c2b192f4935b26b41f4545d8e6e1b1a9e2d19d08f64bd40548109208f16cc8e848778eaa11bc331421380964acc23d92c3015607cc8234133809601bc3f69215278a04cc1098876804f009ca2e51f1831e47c29e2c04b242a01bc09793c4a8bb0054074509d80ba42726c7c6091b1d516e1719453052651661cf867ea8af32e48218d1ca8a70934a294d97854e365a862c171218951560c791e2a8a7094417154519f5a453c779544f90f64b0aa26c42b094934061508d0087930f24148544b8ec62bec3c4878f17695126a249009082e382aa24c4130842381aa23c4151c0d48a62ab845e849f48d412785cd0356413490680610926046c14783cd245150d623c8c1aa84716e424c509983464262a0dc28303a54cbe9978534a823007400a807c814f40ec46780a6a1f343e489c49b58bc626d29f8c5dd08c61612053c04b233a28a408481f30392029c14553bb8dee19ea2b4c5390ad14e8634c848727ad2a9e2438aa6a7233a5c6118ea6a6e316ec66e534f8bb22312056c47b258648040564db5824205f426f8db520cd21260098848a5c315149a952b78ba212b2953ca3b168e46728c2c5f5230949ce37a86f70f9d49a623d8abca4c312343e887cd0e0e1dc4032840b27421032918c34116e5488626292e2843f087c048520fa4c21272848c11d2121482e0ac91b6a3fb484c74c50ff831e43fa053c18f048a029a8e8c18f039908861898157044244c28d9c7f110be22aa8b1c44d088a12aa55bc3dd213e19fc91b8549156d25c626e897091af00e42bf8585098a053c46b41778a9605dc2c2516187961f328aac313044106260c492e0a22317943e64cff82da33fa833c5d909be160a7f3c1210bb205f42c181cd23fe03aa7eecfaf20d23cf27e1c16d0a963202708c12109be45526dfc4171b7d085610a8fb09b2f0a8407648c38b96230a6c9c54b029913fe27f92a6842b107c10a4bbd8bb2072a10ac2151f092d2e7f392b8918b060c2c146758092290a10acbbd042a2d2c01c86750d1608ac01c809118361fcc21d8479119e018c0fb8b1f13be28a4038838905e20914026804f14862c1c6cb8d93031e067c4298f751012231408646758d16458c2478063093a128423c85b31c2206ac27e86749abb00e46acd1630939340617c82e299cb14542074bbd9f0a08545a5842f011a2ef25a5c21500723ea423b8b4a987721ec4104bbd847a08ac5bc4b9f80722d2e8b0897f104128ce95b8a3293e30ac4075492f925e27c257fc44920f5085610a8fb09487124c0d580b6842b107c10a481b94ce206c88042159c9e08546724897a272225c53349ef89de063c63245218a42074a497c00f0026067c0b49410842b02cc92c8495042a003c021920d016227ec0c7819f048a24bc6af8d5d1ea63c2408d828f102634047ec492f925e1a2c7dd85b51aaa3be2497c92f0d163eec23c849d20ce2202497c22721fa3eda10ac0b324b212541eb89f1148608546af8d5d1fb23d4c08d828f0a7a24bc7ed84790b6a27bc42e886310c240dc4338873107e418443e863f09321a145338f0902f2026457f8227031e16643b186790c12509c7e9939120c60c447e14aff8162006c07382f90391299e29e84cd02aa15aa52ac5e514cd27be05984951aba49646af828f14863f649ab9139098a3c240bc80eb01320ac411d492f816612546ae92591abe0a3c08d8f531fb206ac2e681d1079e0f147ee87611f86422461d42158d1600d41eb8d59042a29547dd84790b6a44446668d5510f221f42628873119e24bc00d804900c601b478f810902f203a2497c539148627c424a80b1031e27bc6328fa909de1254058818f0b3227ec059925906a24e44207811b0cda2ecc5a581bf0a4a03d45cf8bbd0f1224ba52ac0b324b212540d593350b9a48d46be8d81048a0a3c08d81d1075e0f1452a91fc842b290c4f88f71201a4cd4531924f2036063c12281f708f214fc24e887b110221f440a88411062233c138806f042a2bfa672cce51c9d413637d86f70b5536360599259092a0a8417c828e99cb33946f04d01a1fa17640c081d3078a08ea672c057007a3c3c4f89149031e27bc69f904c93df34046c689ef102641ec672504da292063c02b8129007a01eca0b89f11e1e)) (q (ReplayFast.packedGroup 6 0x343405580a90c8a12341e88245031e411c33f814f0ede34d457b940b19e2364c696407583fe081405183db05420a9c4759133193601d41228693079243cc68e945724661ff434387f11a820f442258d15045a47dc0498cd1029e4172225c2a3054208cca4243c985460f2203ac2a30d2601d41e4c08b122223cc6788687062635042258d1480eb1a4c32286c30d7e0b5c16a82a505460a84153802d21e6184c68e867d0cf61064248877907a20f248678d1500ea2e545c78329173523ae05186c30d6e0b5c16a82cb0402343412c868b048e23ac5ae8b8721e6184c5c2862517121a3c48641ff999632e41028d3b03fe0f6c15282a7011200b403189eb294632d20ffc9eb05ae0b2c1518c9b125e52546788c7903fe343418981f716c1332e1028cb91a7644cc1ed82a5054e022401680630d0204041138c9b196b31e48fd8d1c97070a8c1508b82840b52841028cb8970708cc1e394a506f60de4661872d0e9605ac66593711969087e1e38378840b52847f5948d1a76010410f8245048e343416b82cb040a08cc1e386930519087e23d8041005e0b5c16a82a32352528c12c8b830122087c10d912d18f146a602082d70596081434991a8a91b011464d4feb808a326ca5494a1008e010465c8feb19a2345423d815d21861fbc3f8903b206e21ec054818f045a47ec0238cd1001e3474213948d084a45eca058cf1291234b2a55c6330c5a49a2a50d4a12953010463c54a785460a9c0cf816b0289529615182a10eaa060c1c054a1808a528464d534d85460a9c9a654a1a942003c85f94a384563432a50c02f001e02443f8887b293e1094a5091fb1a9a1a2c41e849d048a11e45218d78a943123ca4f800f1a1a46e441e541d8b6a5072a4fc00f217d27ae04489eaa93b08ac656549b8c261a0a948c039233602440a79290994b08ac1148ca4a93311dc5269497a07621e44105495a5ee3452a49c03329231a2c0fb90f0971b2e345c9833517454eae34593aaa91f107c0065487810e521aa46cd1d267634d2a45c4130019522615182a71b25521e01e90f2a90b1d2c1bd5483808a4732a3ac46f232d519e1168d14a8c71dbc2e587cca8bf094c24a86450d2619f24c3c037130d43ce15282a707ba43ca0d8c551036127ae02b89ea9b2f00fc0928d96a85708dc9f14d138a960b0a672cce508190c6e060831b1a2550a620891ae9a8f010c6a345b18b5a14142d843eb87d61fcaa0bc03100da2d1c8fb497b90f621f43f8885f119e430c9ab80d3285119262eb874908de25ec324865aa81b17d44bd53c589b6175c34e8749240e25ec9d2c54728554e0e0608d12a6f7010421a941693d70f6c02089eaa69b067c058844f02994c9e0208435207201f295cc419264d4a561168f88a4df391492bc0371ddd351e1188d46a2df107c20a90069eaf0f8422284570cc24dec32f43eb90c20faa63ac8131a05315e0a88f5695ab04a42f290da944b1bec2974a1f87a2177c0e949b5943e055c0b18ee492af00e43f8885f011e0fa41f3814f18e9235e23785450eaa170446b43c984661a741e441778eaa05da3a0c7412749237e9378090915b05340c6481d883e10547d147d797ee315c629862517e910fe237895684471ff43ff903b10be233c43c940d07d1033e0bd875520cd003600687d724ae033a09ac1350272002c21f8222819f1f5c75b800d115a237c00680cf1d6e1f5c456803901221fcc43083e90fe221ec3f788671f263be440e815d07f210bca338b51232605b47a148ad807202443f9886107d21fc443d87ef10ce42c440ecfa91f624ae430a85888faf3adc00687d7007202443f988cf10c20fa44568aa728ea4acc30d803901221fbc43385890bc626d4610881d201926d640e8f1e91bf3be46108fb6915b032401c80910fe6233c3f788672076378469c92a722de3ea42f1881d8d324eca3ebc00d0fad0dc61b880ec819f3adc067800d078e22b446f8fb71842207477c48dfa86e033a456c0390122252c3f787f30fe21314433886110f60fa47d892690d0e18547df858925c63edca059466819f00343eb93831df23084067481d82f626d23ebceb71f6200e493480910fe6233c43083e90c5a4acc6f040a788c64b842e187ef10ba22aa006c00d014e3be48a7812f286e3eda006c0a71d6e00346f08ef91f26453c95d815d1f6e1fbc3f8919b236e219c43d862d0c364b0c2c48fb1269a3ea2006c039001a466c04787f30fe23be46f088cf10f6453c02590d91f6e4b0c5538fb0801b0f1c6f0800d1df23ec48a780cf954e3eda006c14f00720f5c02593c51df20f9c06780d31372467400687e88313137c0c4420b89be22b2053c0a7025d04ce21593ee825f08b47c940a79d6e0f5c0bd83c7014e00fc08e81c9031e04bc0998a2511be059626294431e8504ce01c812f078e05ec08e81c9031e0594a2f91e321623ea2097c3c721263eda053c3c702f63adc1138039025e023c3f787f3014e3782097ceb7025e37840ac83c702f63d0c9098fbb026605964da8fb08267120401c83d72816517c43d8dc1041e4a52097cfb702f63adc0648de1078e0c9c01c83d700962a9c7d8847b278a2b541f4881d02ca04cc31692c310f221f481d8dc10152082c09787d695ab34f469c804b007211ec9e283e7098a4b8c7df8687093a4dfc43c887d03f240ec46780a915aa) (q (ReplayFast.packedGroup 6 0x11c27492f314ea06f426450fb808e048427184c8a1e7151492950cf80861322849c47b0096481498150798b1e3e42832c0530ede1244078c67f0cf2091430480f09b0b3614025847b27f221e282ec5d1097d411e67a90c8a07f12540599259051d3fae1e7915e944312445104fc38e6e1db41e8911093c7015c4f191869ed31fbc3f9886710c2162430a83e8969700e42098b4a9ccb015c24a80b323be4c9a719c12919f5388e122822704e1365e3109426827f183c09f4d93893a3afc8ce4d91a49e35e61228d649aeb42fc03191709acb1a2ca024d5b88ee106c90d46018d8218026abc30304b1353633c8303164535262f392a09a83105c8bc4cc5808e3312668c46119a134d6180871c9a5b493c68ec24528092ffe2118bfe9a2b122435348ef882e23ba67dc0412289299e01d8a6699eb004c87d48b182be41944584cf1888e110c963929d25f1338e1cd83a703a1336e1d3943a84fb09f41808f6884ff04a421b85e3010612b467182d1061214d429984b7264609fc8c480570a0619b4206427f8bc610dc0948083095a09fc0f08cdb04b10fae01c83eb0129338e09484370106178c38e84ac99b70e6c1d3935c8e3b09fc38e4cd588e607fa662c43119893346218911499970644880903523c533162718c1082e7152c0b985808637155418d4cc3982a10f248ac03712292abe3a48aae9983424c0be86c523fe419a65ecc7f0b5e19642c3464989b619242fe85fb182a481a65cc253219d17b602090bb07e21b9c2f68600996b17ac88c4cb3846e4b42658c08b223532ae27491bc9953061483c4ca5890a4d1a650c8a9001e473264bc0310fe22fe264ac54d0a9e1164248876f0d1e4b5c32f86790e86479a649c23719171d2c96b4c878d2212aa63ec159218517be018809483d307a42f78612855f0bac06a82ae98e33dec1178f8898db399471181551c65191e3be8ba28977512c5dc413f8c8e17ca07ec51f2525037607e813f01ba12ea635c05108ee10842ae882098cf0f6c23492368b3f27ec1d380b08b37167c2cd845e987711bc3a492d6983705e48cc4bf982b2023a5cdc157045e025225fc46727cd03fe25f80ff018d21260ba854b08e2176451f8585287e21225c7c4710baa2e2624484aa970b012c9f64b83888e4f5a5b1d22f284d235e031848f08191b160be812106f115c640a8136852f00fc14b444b88da41ea14bc2a1054e0474a324075852e01d468b443b88f637021e4c03f20b90de626f80ea852f34ec03a829707921b141bc841f0876453c22594671296131465c8c6719a250246cb8c7888970f2403a8d3b083e1b1421d83790072519c04887f110f6502c8fc8d34887701d469d83c906f2345403a8d3b0792235c362822d1a5a107c362803901222e243f790370fee209c678831302ae1914349843b227e306c3438d4086f31b1420f803906f2053c04787f110f61fd4830817b04660a8c15083c706f61cb45b1844b0ae2364434392c302022e0a2b8c039011e1fcc43083e90fe221ec3fa9061229e15c42dd8cea91af01d446b437985460a841bc46c58d861adc30286c486f30f1c119837896c708cca524b5d82d24652362c6c5046a326a475c49114f51b1664d847322490f261e4868b1a1919d63aa88c487930f2469d86c50cea23ac4178c9a91d7107c01c94a324d232e246bc6c30d6e181233ac82f083e343464d8c79294607dc4ef943522d2091433a8d34905f11cc83d46c5879234ec03a8d0d0d8a0b5c165820705aa23cc63c81f716da1a3c6a083d31a2a0ec45b146c591d6107c36288d719aa20bc8a78cbd1aae49a4113822d294a352246bc41f170a2d7416b82cb040e4bbc0fb88d7171e32cc583822b035650d46714b8f91ae0f74322914f249e330c11588e308de48dca1a8cc491af08ac46b4b8591d631f411588d7157a49a4246847918da44a46454b5d8c8a107c47582d705aa091412c8089105e5014638914f0456321c46b8abd08de0f7423c9237191520be24a841f054633548a78d571f8633d40a8808f25721fc46a6887b093a44a423c8d5a8d8b23ac20f82d70596081c35b86c518d6328464a81f721e24dfc6548c93091a018c4fd8245105e089c65294a5294e32ac2768c97099a225c2dd8bf90d1e32c2417c271105a20bc4188825119e2204037849d001240fa479c17f26b123ae01a803b18e1235e01c8091157a49a45a587f70fde11e46608cdb104e40dc6bc914f035635d4a4488d716b90a9604482a5054e0f749d143c99a7623cc007802f007e2e1465c88eb07912e260b68d12970f1914237923687930f2464d4b858792343464d934d2312528c04887f110f62e14524818f19a233c48348d34970b11d441048f391e60b5c16582011972015c4994b5d9aca33ec0ab946e91e734ec1e48c9b007223aea5180910fe221ec23d88211a190f267878473290e41ec68e84131a1a34b423b8c3b10be44e4668421f8d020852102c46d03ff05a48cc40759a7607fc03a8c79009611ec102821f1a1a23fc81d8879084a4efa10fd1331935081663c82a30542109497782051a1a34748fd84b3044e08b40a7821f1a29081623d82a3054210941028227294608b468a83c7294a0de40bd844b1a5a053c6688d410b76261a102d2ef084a00c4025847b05460a9c51d92a7157a1fbc3f881090d0a1a1c81d887b1a82) (ReplayFast.packedGroup 6 0x44607a8110a77b1ebc1b483d2a5ab1b7c9de42bb8dbe0bfc15d4105820a4b52579c3690f760f4a087c0f5021d266e07a84b101aa13dc4cd810e86c70d8c57954b387a2518a68bcd25294a345aa58c6050cb534ee20b93489a4b01d469d8d24a8f713142fa947a9a773434a4286c305ae178c9d984ad0c26104469d94b1240a003424484ab08924202a58d205195934ee68694a5290a1b0c35b84670c0a12ac69d8235225552be24384aaa95b45e43f754a980ea35b2a53d3a328e75214a394b3b890a2cea9f3c5d127cd29e63b78a7894bf1cb452f4a198b962862a52d485294a4e8a82ac46108624152a52c5e3086212b2a51c1bf01615216a428d3aa9431e0454b54958856235a1e4c031079202426dfc50b07e10f265a38dbe854f0a8415383c8a91b247ca44c789122d2e5e23d8425172d521e23c8abca90b1a449d151b9a37209c29d1c0751a494e4e48593758c2e245a5b5cb6f16d6185c5b4524382fe437a8dac47b23e51f9623c85b9093e1f942cb4b9780622af25c8cb9106522e5a8adc5a50756040c3bc86bd0a0540861c980f310a522362fe888c976b2ed45db877d177138761ef83db088a16142764df58e5629b233bc6770c09364e725822b1f01360e1cf87789a0338d473581551c4931b667e8df498c705547184c618f8e1a82050c4670141317e23d8d9286374e0c18d915a88b7116c22a802c96a708ac7c2498d88ca2632125c2e1049518ae3158b5298bb111422b866287ef11ac1fb4317871e0c5a62bc591072e4f22452c8a50b7924264bb8909005925a64b4896b0059314e226939297773e4c1148e5e87232eec5df863116e10d6e1ad839096af11cc32d462b829e18ac5ab4c4d8886111c2d64b27964e3e42604d1b504b10886116822097ef019c2468d82936b0484495c92b17ee26d40af8c5697ef24ac63641138b26044a5f9cf930e623fea3ebcbf30fae2fdc311863b1811312e1ed8c0d8ca617fa605c3dd0c252fce3eb8bf718c6189c6064bf18bea2fcc5f8492b981624ac70e815b1c5524ae0a9892a981705744da4c078efa3002317c62f2485301630889330871300e1e08d008c5f300c30c86330c5e302a601cc030c46189c6034c03980618ec62f4bf38c6218a44ed4bf193ba2cd43168b1897634dd48108c612746317a5d7c5670aca2b0a31cc031254d18ae2b38565175d187e30f862b0c72302430c8bf48c73186c3198c528c57187c6028c4d0c4e317230fc62b0c3e188431c8c4a8c3f18ac5f8861f180518ae30a862d0c562fca5a9cb5716aa15845a94b5796ae2ec42b18bb683c71454206850283bf078c0ef531b806a12048db914f011e1fcc46787ef20764c6aa34c15f0965486e20c88bd24064be2870c159243542be09484350105411e02e8129215d19de33b83f0929f14f44a785b521c131ce0418cf518e6411aa33c12900ba10bc94d54658aa210549a95457808605e49f1543f891249428d0c47f25f24194277845913a1029e2a280a69ab701bc9a4862101090bd623b8035082e01440f58d5b10f621e443e885f10ce233c1f3926300de131c07a82f5234213d22aec0510aba502aa1dc48719a150d63109050a30700d48c18a3aa8271914059825328be264405a867f205a196a078c05308fe03c2a02c48920b54fe623d885d10c240ec433887d23c64be42c7849a83bf077c016533788de15143a493370b0a13140a79432a62b138c98a53ed899a4a6291cc6912471417e044849520bd299e0aa8a66a0e3177c3a4858289ff04a487281fd03f613fc0d681a7287637fc53844ffa1ca04a482681d120e20f0403e84ff14e14fae7c081f71bb94efe7c483131e71422e358908aa4531b0435d85568be300ac0ea86c10d7617c491453a38c42301a9bad3752746301430b8c08a74718c43128c5ca6eb18dc30e8629180547de0c291f6a6e3064490a488d87b64794446521b88ee00e490d8bf8a43b478c90081ea8c9f1cf4327874f243946f626f91bca6b3108ca194e3d806238f42c4534d8c8a12448ba534b8cfe19e40f68612a68f067c5244d0589be3412993c44f0ca149260b381ca98234ec429a4433886630449245035a2f640d497852b982be261a84cc5cd0aa2426210dc21b218d4abe3429178a5431184218930098cf2a6c633529d88b245e2949c04b084211ec42e886510c240ec3f6887d01524b9c97a818f021216cc0e5525780da46cc3f44bbd82522ef2917c08f24373da477e5207882a4d52902c465190d137626e91c69823010460884d50bc604a4668808319f64ec4a0951f788e608dc9f54cdb8ce216aa1dec1e119b50ee615082fb05c50afe1de82bf0771479e0978e42a3b7018c5214cab88d232aa8e9c041085201740404feb8bca3faa557c46f155d21269448848990f121c64342a5854a476a7abc3db1ead3f9e26f8fe699fb107c67e4cf7811633da875c16f21d502f629c80bca1e7171c87946d78182474a157c6d7055d32962318ca4992711cc64949eb8072495a464c9eb11911a7634e946894671244519506782fa419a66bc49319ad361e03a8d868ca30f6c328455d88461572390c72108bd477e13f9374a353108c00651718846453a8afc7ef24b945169d9866b0b4d44b62f1934aa2531054006511b82d24a3a88ac04b2159444605d8155255d29d60b490de8967106c25941bd8a96)))) (q (q (ReplayFast.packedGroup 6 0x30ca07bc0f301ee2f1c28b8c4486170c2c294880d18921e6c62d43a38cb236aa1b1c57d210d05060a083a306c51f0e3e182a886e70dcc15b4b53807e31ca549c30105060f4a504c5450b09160e26d8582932f10d450446a5a5b2024a27ac2f70f0e03d49e988091022425c46084f50d4a1c024c6c6dd124d25d677282631c75150e2a180b690770bac9e747578ace3b92257c0d701a624b2229c6f103ba40821b2c2f906ca0f4a228c6f903da0b8a219c67903da19fa1f8c46b07e107a60f4861307c200b2105c46304150ee61238f7a84ff20ac13741df877204a421b80830bc6077c83784ad03a20a246ff948504fe4cf47b7820105be33ec0e58465131a1a6c980897507a6140c1b5836f0d6a1b043028450877304a421b80830bc6077c83784ad03a20a246ff948504fe4cf47b7929b0396053c8ef8eb71c9e3ea485e8f8484ff178c21b84ad0252020c0ef81d1051241bc9d7938683bf178c21b84ad0252020c0ef869512e9077e2f18437095e04a4041827f0206077c35a86b3264610cc09484370106040c2f184ad290a077c35a875710764c8c4c684a708ce08f454986b1270e42c4229902b26d630741dc8f930d2a0c043b08c168eaf178c21b85a58d3212b2229c1030bc610dc25694850252020c8ef938723b240ac9ec830102d6074a219c503127a169434143b9a14e0c7a0efc5e3086e12b434a81de84872d4c72741df8206178c21b84ad290a04a40418cf51bfe09fc4cb8433123a14d425b9323131a4d7454984a722b6140c276844508ce13fc0d181ad007e114c0ef8f6f07720c0435c80e70eae05ec1908243183230747ca8c25984a30a29aed43d216213b299ec5e31d3e0b6416a82dd05b6074452a839f12ea4cf435a84b728994cf628193230b5925d629689750a65429e1cc83a326b937fe37d8dfe9d3f113c99e48df8c8a11bc24a92b514da305482f40f983c203e2355c47b11bd098e13181511b8e1d4c3558e9e9a0710bc30793848d571aac0a889b902ba50dc79b46ab82a21aac68190a70ea6085401b8ea50d16107c9bcc47b1ab14a9e23d920ea14f1aac4dc8151214d43fe33587caa14f41dc7b04d038d5605447a948ab8796518a355c14f02ba05444dc86ab20ee054479c46ab806e22ac3558f78915722ac01b86ab883e1aaa455c037083e1a2c4558f9108f23562455d1891156513c74e475382a2057c3a98f3e98d3121c5494a7f81660a3a3a9c15104c6371c231848714fd098e0a8815d029e26e43a982630bba118c6348c871f2531a68368ea50bba1224a1f948524b202cc681828f851e046c634506d8bba118c643426384c63a7e0a88f3c985b108c4a5475384c605446168f3c89a733cc3a984d30e8130b64dc846302a217740a78c2d1e72429c218844f094d30b62118151009626e45538f350456252c069941688131bec37c8408945b4e9467449b982be054479f426382a2057c79f815102ba3cdc0a8826309b64d3c3aa8f4284c7109413148c58b723d8a131c151006e053c1318f390d574ee43aa846f0bb223142c284c508b2366c342920f08f23d02131c5d90d56054401b8a2d029e30b47a9803702a23d84752826326ae034c62f825f137130b651680910fe241b47524a2d892e08547b046ab82a200dc0a783c714f630b411380910fe6233c21285d921fe3a7c51681090d5601b274fc00d1d3d43fe04887ef207611ec02592a7271602a2616ca7b2972109434283c70bb230b40068e9f08f6012c62f92c3021221e487f81cc985b1a141e380a304b6094c85f828b009207cc9bc8479185952e653d8425078e52e41298290a97300347b0534d8eaa30be349923c985b3dd475291f91ea522ae42f87f108de171c2a288aa9857035c48c4c27860e0c242994c259856309c3be8c2498571e243c18c2a985330bc614879518590dc61b880e8a3cb47949a654b7a8261982a5ad413046e31720f1c03903c551ee39b874314d9504e39f875114d946163488660a25f1084131912f26fd0ae637282b881b702ec29e84cd227221744319037100e418406d4a518e362942890c2272241366e01c87551b36196c0f1c227230903ee07d81e2a47f0e2491f45e98da21c3c2f486ac8427218443e88650fda217481d8212a0db11ec836522d912a2104916856ca80b1a145e85381890a172434c84aaa66f48647c9530da93e28fa6cbc03500a2365c03744ff8b9a13fa94ec5b50a724c325e8c49110ba4a745e853078b6a4d9a89bc599048a1d8c33f4ebf9d7e4aca5eec7492782089c4a5947b2521098e025847b006a10841314bdb83224bc429f913697b307dc9c04bd384523e4a2b8d2f1032214fc05d85710ff92f46209885d10c24d4c43e85b303d52f3e5ec8bd117a61e1c5e74bd997b62f743c78bd897b71e243d08bdaa5db171499b52a5a52e20822edc6950bb546ee01c91baa0af119482b50ed806a43b4959406780ce1844206508da0be15242a391cf211946ee8bc92a494f719148dd469f890e1a7c232940504a6493ca0949a180a2500403746cd8b764c1a2bdc4910d1e29ea155c2990716412c15545738af615ca172c3a90e3248ec3ad8b870eb1044e366811305ca1c021d3c7a1074d249e182890c8d530e7c59143a785e6249c97640f9874e03e2155c6d506820aaa351c2af13420b022d3c54f0b4d133e35186a9099d) (ReplayFast.packedGroup 6 0x26163cf8799168126064c287910f3226040e28a8c930b26145a081c50f3e2a42425c47711de212a669c457088a504c8c24135862604d2648c7731231323e49e890e990f189448b451188aa11342884c738c3a18844ee4c638d0a115c226867d165209e462dc63713ad314636d8604989324f44e14c43962a274c31b8b1895cf186c5544a8f86560ca44f44a038c6e245a170c6f905ba0b8437b8a02947f111400b809d06d6026a4afc68b2031248e8db8e3d0c36466a12fc41308fe00e41f3894b241e217412f92b08ea7104c23f8039245d0fae1ed8fa10ea63e1c00b83eb15663efa1f5ce5112be248c3a98f8707d6007c85f800d147e113422b869307c2005c00f83dd126624f45474ae588ae111411994b6951f19f413c8f5692bf0fac7d9492387d60f6c1ee892328923fcc20d8dfc9247005c00f91128ea70fac00b801f0ea61f7c4918017003e24cc03480790a4a143428c88d9122e240c48093dd05ee03d44af47df87b60f7446a475387d60f6c1ee87530fbe23566368cd28fbf1f7c1f5844507ba2a3c73d90091e1e07fc8cc8c1b082a405c7b6814f02fe23547944a8f8fbe0fac12d841f0d16244c3508445002e394478781ff2332306c04e82371f723d140a788d51df51d4e1ed8fa107d60f8400b801f07ba28fc4998753127a244c48786150c3a242c9d88916947f0f6c1ee944919a51d4e1f5825b0d421a1400b801f12663ecc00b8029003e00ac482825b07ba107c47e807911b23eac01c8017005211dc5a5920f1dfa2274262814f0ac6034c33a80e91e5d0fae0ef85e307d611146438e1287d72a3c7c387df147e178c222844d094e10441f5802b002e007c01483dd1202241464387530fd22cdc8094a8f888a4e8251fc445089a178c25583eb002e321c7428a3f20661d041a3802b002e007c0148901120a246c2b0901c8ea7115422287f1236649742b1901c8c9f40f451d43eb8bc611141f593a11f0d0fae1f58445002e321c3278f951d0a1d060bf928e8c9f1f7c1f58445089a129c64384110c9e3a149b68f328c9f0fac26281df002e3a1488d8a3f0c9e036c7bb464f87ba403c70780512159036e0a980da87d7131400b802907d638443a08f950ea6193c5538f868c9f077c1ed8dfd07ba3fcc327822f15cd1d4e01480171c221d047ca864f03be0f7401c8aa7113a4d6404a8e070fe62184903464f829e193a3a0c45503064fc43aa83e107be1d4c6ce87408ea711540c193f1151e077c6898c8f19d61d4c9ac4a8f87c20f6c1ef8d6f1ae21d021f5c3eb0fbf0f6c7d043eb87d6077c3ef8ae51f72053c0af81591e8a131422b8455088a007c226802907ba0b0c0a39271151e063c6218f211d2e105c8f1894726a9310e2728d4514d92b960a78457088a11347078c91191e057c0ac8dc51ba213945478a6c8fbf13149ac8c4328650fae1f587df1f290fae0a785e3098a1134572803907d61d8482d889d012a1fcc430935918864d52572c5e303be0f6c22683dd1fe637f4018900320b63e1c44e8ae4988b233c56e43eb8bc613141f083db089a31142fa83eb113a416c83e4c458072077c9ac8c4326aa21943fc8095044e31747094c4383be0f74a2348d59f2a036e01d80da8fbf2374327c32708aa0f6c226802907ba05740ab81630c9e23546218147031e31147fe900f00a611fc3ef8f8728fe40723efc039045e1f7c0484c45805211540ae815702c6310c0a582c3088a005c9f885dd0e3e16043718a6d1c2233b2621c01700523dcc7088ee88c9f058c0ab8455088a009400f844d24e234247b98d0727e249443278f7691ab115422280291da63a5c75385dd0dae2352446c46b111930fe24a9259016602d491a819f164648a4a4d45ed889217b261cc46909b64c12619c08b0a9651d260bc4650d36305a615d22d10f530a62da8f90983307dc8db4c178bce2e225f1c5390b6e4d0a5ebc47928451cce23c8732978f08ac78149b98d0e3e1a3eec9b90fba3c5255cc487123310cc4c88678810b10946cb80848817003c00984fb0986113c20548cd92e2469a44ecf95045e3e1a448c2d90c260c0a444d1e508d60fca1b8c0ed06e24cb20f7c05d03de184a419c25114411f8e45e8fa726ca3e923acc033099a108c93a47038cae1ee43b040f9860e03e2380c7190db21ea43ac42c78b1a259c84b93c9058e4b2a365c9b918c6396a303c57d220d17a606a883a8a2f1c7c3af44d18db617fa267ca2b0f2a289a1dbc39d073602d21c5c0f30716214a087c4b1021e181c268435d8d961e4c380434b85d6034436a834b06b90c2e3dd8926858303d416040f78dbe30cc36e8c430db2316c358830b178e133c1938335069630e45eb924517c603dc351430b8e061b7c61986dd18861b6462d85290a2e312462285e917c64f7c44888590fc630fc173838b06820c2c1db47e38dba310c36f8c330bd22f8c36c8c5b0a5231242b08517188a1b2407b831d01ae07045eb45e98bd206ec61f45e98dba310c3f186d918b61b7c61986c905ce0d0461585e88fc7145c622852918921b7c61988391112470c2f4c1b517ad133e36f8c3305321b6c6288c5b0da62f1c06a82eb123220cc41c87e3212e42ac44488cd182e17a42878c490ac2133c39a45e9978e1b4c2628ab9188a14b437984b101ea229c27b93110b6617a423e8539113a166260bc6df248e)) (q (ReplayFast.packedGroup 6 0x2a1231dc653290a0fac1f083dd16221be4309866b28260b3c16c8b2107a61e24540437181ee0ba405b83eb07b60f741b881f30d9219ac348871d0c761c14507463b8c6618ec58c471d85d20f7413c80b701ee0dc436486910cda07cc1ed86550efa289c502825d1f8a3f1c20c871d15611df605b82e901ee0dc436486910cd607cc1f5863b141e1c761ed83dd0e0b10e400b801f12651b260f983eb07b6005c00f83dd16522cb431d879315522bf42518dc486e303dc17480b707d60dc4487461787c20f74588893d13a50dc61f083dd127a19ac4ee89e10efa279207bc2e9290a1a1413c83eb08ae115422283e107b6005c01483dd0dea0aa41b8893d0c2619b433583150d220b3c16c880d121a198c36486dd01ee185c1e9934f296a0d641b5814b01de1e3438289bd13961c744ac470587ba0f6c3198705156a293c56b852b0872381c4a8478d802e00a407783db158e29044bb871d8fba035c7124705802e0f841ee8613127a0f6c00f8633180a0f6c54c896b0ace3e6a30bca9113862a0454a86330f0229cc2928a7c81ef0fac1ed861701ee28ac1308f7a81ef0fac3cd8783161a2c84292863301ed185e4f0878313c90dc605b890e85d302dc13c83eb08ae0f841ed844d07ba249448986891a960ba463182cf060a1c143098a6d0cf22a1438c879916590ba61ed827907d6244c3448d4b124a02dc1f083dd06e226143c694131ae2185c49e8bf105d22a0230bcb290c522c421b8c27907b60fac48986890c2e1a1c7e38925016e0f841ee8371059e0c043098c5b1651185e22b83e1089a0f74448437187b609e46a583eb08aa005c01483d30e82504c6698e551a0e0d941ac836b1302071c2ee814b01ce1f7205bc0b706e2185c38e860904f2115c2268a890c3a2a348c8867c951302dc1b886170e3a182413c8a890602115c226820103c219f2492c457089a4ad238ecc731b3a2cd230bcc630e3a0c14544862113850dc605b83eb06e21bd45728c630e3a1c146b08617124a18843cc89d30cb22782492c617162a276c32c862716722ab43cd85251601185e30a861b13b50dc605b82e90c2e185459a42e9875e0fac1b882e88e3b0c2463142e9930a0ba458c4371875e0fac37e879f130a2c54174c6591ead09f637b871914d9043e502861713f102de13e939304f20ba4101827d08ae1114859866303be0c2438e891d0dba1b24154820300d21a143048017003e113401483dd18a630946e88e0f148204a41b88943124a043c8ad80b69c1f186451a8e07025224d2703c069002e00a408483710cca043a6e8ca990c322b1a612c91d0dba1b24154820300d2005c00f844d005201e44fd837111b223c4480810f87b60f7417580d51e223c4c746810f243524965208ac712862b8c1758c2485d309f41ed83dd1ba2195c492861b0c4a189c58e8b19154a0aa428f8a41158e0ba436a8e070872144c295806915c630944a14e078c362b1c3138aa5163a115422283db09462be42bf85611f3524964e986190c2e271c4ee851f055226f44e589e108aa11141ed801700521494295857f139e0dc4492856101aa3c526e8c27d290a09e41ed8c5d1ba2381c4e9861713ba1bd4154880d282626f418289c3067a3e22703c3db0c36189458c880d060a2a041338f7a9ba327e430d89b684fb09f46288c86984b035408746e992361df448b427d84f24ec432986550c120fac22b844507b6005c22686e91ba21a0c13e8c251bfb0274638cc711c893746384891b122e1e5447c46e987b60f8430286e90cde09e49d886530caa18246e883eb0056005c00f80291236245c3ca879311f224142e68d829ba3115c00f844d0d06202c0f0871d04ae0c041bd8325284a3022507cab1156a1df455d44cf899e283a643cc8711c9371621c852700f531461f083db18a136ae295807a9b3b18944ed427984f2113422b8693256a11141f083db07ba2b9463182cf0e0a184c53686790e3252c26b0c44507c20f6c1ef860522fd318e22b8445101a243436d865a95cb0b2c35b890c84f3113422b8693256a2b9422283db18c6182433e90810cf21c946ce86210c3a185458c89dd14d209e44a28c2f140a35845464d9d889a1a4c631860915ca115c33c8725210219f495a844507b62cd453286170c4a2c544ed8279128a30bc5008a891ac335c41958d6098c7113422b8693256a2b941f5844507c20f6c1ee8d9d18c62c9449e861317e20b5c2198dc51629318e6ce8ae504b6345c22684570d264ad41f5844507c20f6c1ee8c63127a184c5f884331b562c646e2cd71130a19bc9f38d8298c7113422b8693256a111433c8c63185e35c48924dab87d61e4431b89d31ae227826cec3eb15ca096c68b8d9d0d0e0f6c7cc4d9d889a115c34992b507d60f841ed83dd164a24f43098bf108662c546b88d07130a19bc3dbc5cd0f6d35c622b844507c200942268b430e322a7a572c457089a2b9434992b495cb1a4c5724d139a262cb26b7ca0513fa18944db4d1396521e545424d0994e62ac43ca8ab495cb096c68b8ae4930b261459c8b350f2a2a22683cd07160a2c243c88b00915b115401481b51159341e6838b390f3a2d02683c7970f262cd2676caa1156a1e5c5564ceb824203b23c6cceb0f1a1e7c5a24b3d967a1e343cc8b48967b2cf43c18b3899d72a543c28a8c930b261454887911519) (q (ReplayFast.packedGroup 6 0x20622b845505ba0e646fa406b8ec60fac0ec80810386146c13082ab04f2293c05b83dd0a1e14942948af1156a25441f282eb163a4ec418a89e100d62cb2155c51b05420aaa13cc3eb0efe02040e1851b04c202dc1ee8a470a1e14942948ae9155a25241a282eb27620c544ed8b2500d701ac1fd899a84c32b5c3bf8ace8387070c3bf87811601070e59c878b1611020604081c30a56149428f89510a262c241548ad715e2293c2c680f501aa0bac4d488a68387314404081c315690206628948503b21d8c1f5878104c22be428d82ab0a52314452085250a36005c01480ed0a362b1c4a180d505d62a9405b850f15c6020430b83fb0846266a040c3db002e007c1ee81f30102434a130c70d07d61e0437780b70da209e429585250a3e24fc28982a915862b7c1308a3c84f30fac3c081d904f20abc160898d15850b0628d83e107ba18cc4e5893d0c322b2a157caa10a362a6213cc70d07d61e0437780b707ca09e455042ab8dea115c22a8017005214a436f8a6d0e560d5c0e280e925a909e605b83e50da214a4154850f126a28d454e826189620a642fb92cd055d07663b180f7016e0fac4eb851b14ee31442928a8107ca29ca07bc0b707d60ebc07b87630f06275c13c85250a36314455a8ad707ca2c7207bc0f71235070e58e80b708220f9456b86dd123a1c1207bc3eb01ee070c1b886711301070e07b8925016e146c62881c30a4a19c410641c398a20fac3cc80b7068a070a07bc925016e03dc0ec851b04c20aac2928c5104190aae1f58799016e149462882ab155a271c1608aa485570d1433582ab07ca274c3138b10855737445654261816e4ec4292820d06961ac448e420d95762c841f28ada83b30fac3cd80b707c20f741b88a1b22b60e2456f86f303b24ec4154891d127a2be451e86dd15fa0a641738ac303ba0f94550852b127e03d499f41d987d62604106837081ef24941f5879b01ee0dc44c08a1b13460764106c20d18a22be2106c9cf0cd6186c57e41d987120fac3cd80b707c20f749d882a9123a24f457c8a3d0dba2bf414c82e715861bc40ee83e5154214ac106893e81ef24941d780b707c20f740ec852501ee089c1a18c5118ba146c13082a9127a14a41778f9306f60aac1f2916f15b6172449d42ab942626645548a35126a1bc40ee82e701e60aaa177cac7143a26945888a4112860e2437881dd05320b9c106c20d01e6412a130c1d901ee089c4928c5118ba0d0c29283af016e111400b801f07ba14a4154851b010209847c9837b05de0f9467e8adb260224ea177cabb138e0b063358ae684c32b1c4d28943148203cc35141d9924a0fac3cc83e107be2cf451189ab0a36143c1c48acf15d21bcc1608b1527621b6c4ed8529214a0bbc0ec82611292299414d832f071642da160c3eb0f3202dc1f281c38a4a2ab207bc0f7124a02dc0158017003e00a429281c312ba25ac160890907ca146c4b642c18caa13420e1c9250a4a005c00f81c300fa02dc1ee88fd0bc633f212ec2f107c20f741c5845303b2243c49e88e481ef03dc0a7801700520b0412e82a927a9097616080c907d61e541d783e107be261412e82790cd6344c37884e50a3a1414852894d15da29a417880f505360e1c086880910a6077433884ce86970eac9fe42c1829e005c0148a1081ef053c1f5879b0f2a1e641d780b708aa11141ea83dd01ee0b044c2825d04f216841a5858715a6159c369866b19be3c6c6708d13082a182c68484a31e46143423b854115da47d43878d6686970fac3ca825d0bb21bac2828a4b0a3a2bb44a680f506950d1658a83e5159d0b061a280f70552053c4ee80b707ba20e429282c1082a108c20f8e271b7a4cc478c4839829e26dc4ee8baf1de90d1607b814f136e27745078ef485830d141f5879b154228d454c852905ce4f3c287893510722a7485582c0941f053c05b83dd175e159c0ac8adb0a4a168454c84151dc103de07b82a912491bae1ed83df0dd613b207bc14f07d61e6c07b89dd095e14a406bca3d01ae2b0a07bc795075e097452580d101ae03dc28e8ad2895f12bc51b80d11271279656780d7148d277628d890c93af0dc454a8a910f0229f24e1c9c304c639840a98e3493873c2c76f81571c4926f69ea80ee936f115422285850a36161a4c0c98116721e8c58449818f321e6c58045a188aa00a40a585a1028d09e613c87950f122d224bbc6f70e3252145364959a84224ea498c99301ae2672437c3e107b621ba492c3eb0f2a245a268c3e107b61342486c4550dba387246ac3eb002e00a407380ef038e148c683489188ae11341cd9458901b111400b809a8fbb111400b809c8f1b28144db863113f116862d0893a8efb005c01480e70a3a03ba05bc0b707b63e7a38ecc87121d1c164f08ab50c662c72364cbf11885194e3ee8d008c7724cc46a437d803e1134a51437186e22d243c78b0886e31e6c3c18b0c85d340a41be425d84ba2d043d08b0884f32d143c18b4084bb1e543cd8b0481ef25343ca8930816f09e405b82e901ee0dc432b863b07c20f6c1ee8b29140a24f433689dd144e09747bd463b85d20dc432b9485016e09e431d86310ca61bdca09866b088a0f6c00b8dfd13f9194ea4283eb0d921e24329870513ae34d4629470587c20f7437c861328260b3c83a46c987c20f74598893d13c9194e1f083dd1892) (ReplayFast.packedGroup 6 0xd0c48b80790c62242a1a1c0b718a2149404042b587d601ac3c38289852e245a0f4c07900d61efc3dd8a031225043e1a181e880f3239403583e107ba043ca42893d0f7e42cc1f58917051201e413e4289923e314c3c3894506fa241a087c8e501de2244035845707c2007c22683dd0f5e48ec9068945056901fe1168f7880f301ac37086af21660a241f083dd127a52143848a3f06da504c121810f13f901ae03c8017003e24cc03f891b00d61a543ef43438b1616340888902867700e48e042af8d9e0aba17bcf7b1e6a3e0444b8eea80ff244c17b807f122d0bde03c863711c907a62c888e081df115c00b8025003e113401483dd086607a433c407f923601e4035833b00fe1f7a03cc07907c20f740778c511226245c30e8c8e81df03bc0f0807912160bdc4898615121d0bde1f08c0a85db08547fb42c78b262c9a15ac93d0cf903be03c844d08ae03bc33e407980f2246a157c2ed11724cca088c3df07ba040c28140f988aa11340d185ac80f301ac34a806b0ef600ac00b801f00520ad43b1807901f217943e5851f0a26241448089030b1a158416388a30b7903e615a83e107ba24f4a42876308ae005c00f844d121e23f43ef807d02220abc07c8682855f243c3b183db07be007c22683dd11c2144407d890307f6164c7f7841f2009044637a834480f301ac1f083dd127a1f141a4806b0f8e1f1418082b50e1a1dec1ee948507b600ac00b801f005210e403c8069122e241446c82f706ba22dc45f896721560abc1ca88e111da0ef40888902856b01ac1a182b480f30f6c1ee807908710ad648f806b07b60f743d887b30ce20d2c21c807900d200ac00b801f0052245c47c890511da2364179923f06ba0c9c1a088bf11e242ac17d82b50192042a1a5c06b0f620f841ee893d0693243c47e83458c46245a1a1c7b5123d01fe00b801f1b5601fa19dc5e122c50a9e1539142867300d498942c78f020b1a18ec39f27790c5e17f8af2862b1a5ca59431184664ed2185c43526290bbe17b93d2858300e41f442af8f02315a156c48d1a050aae24392388537118c59942978db20c2a033c48d00cd0a0e6928d4a80d71cb40354223884a088a140c48d156d09e6939926083e300d498e41dd88fe41920ecc44f1705075e81b8310838f10547b441c3888e32520dfc435196106ee23b8efc826311a465e41078242418a07bc297191103be1f083dd1279035e05b8081921623f41f2890080d701ac07b88f880d7077422a84450102146c0e2858701ae01ac07786bf0f6d01ae035891e81df0efc19381c50052146c0e38455037e051c18286f5003e143c08382e303ae256c47a82a90052005c0748455028e03bc4c9892d12c228dc09880d30ead03be14d8029002e03a4222809b08aa051c0dd84af0386159c49c899d157e0bac079883b071e03ba0e1c975026223820ddc29b12da2554490896f071e0bac07985e901df1bcc82540d7838a00a400b81c701d2111404d8455037e051c2d9892b04c102060ee806b08aa0f7c22683dd01ae0b6c16a839f073a0e6404083bf161a29bc4d985ad0dbe140c5298af5066a41e206bc0ef03ba0c141e981f1002e00a406b81c306d60d944de836b01de005c0dd942b0e821a820ddc36b03ba2434014835908aa052c62881f1064e02dc0158017003e07640dd8961121225944b686d50e2215841f2873512d2232c29582ad0bd224820ddc2270d0a111422683dd0aca25d413c84a70502098c2578e751cde06ec209893102622962140cf1b1c562d2c79142798a5612bc77a41f188aa111441a41c383ba03bc3ee8c5118ba02dc00f844d0386053c0e081b706ce05ec058824313ee27a44fc8929131e1b5407981f113e603542b083e507ba392c01c80950fde219c18e8e9125f23c6a0f8c3db07be1b7427641c380d607740778c5118ba070c154838083871f740148243141625640e140d781de035c3ee83eb03e2115c2228661048507c64fb87971401035e07781dd060a0f4c22a844506d60d942c288d5121a0c141f58c6301ae1e5c4be89e503e1035e4b980d703e32ebc79640ef816e0fac1ed8017003e0f741e380ef03e21f74406818115660a0c0e0916300f609e421c8cec83e303bc0ee8457088a11341ee81f104f619f418a865b03e20f1c12042799f261cc47068417201907c622b844501de19841e381dd00d61154014932d055e1c940f881c1036e05344c68455088a005c01482c083e30f1c0358457088a03bc33081dd265a0abc39284550b0a235413c40ef816e096c69283c70782077418286f500d61154222802b002e007c0148c51050e0a041448c5d0fba4cb407782ab036e0abc335872503e2053417181070a120b06076857f03190abe5058a530692479a155c455088a005c0148585219209e43928a0b13120d348f3427988aa00a40a58279055503be0ee8c51078e0a1c99687dd18ba0f040dd81c103ba115422280170052051c0e585852112148c13c80ef0557479c495895c84f309e44ae833b13d909e61a6833912c9077607b88f907d6245c3c9806b0056005c00f8029120a0fac3c98261029e115401481bf038e051c470891f11b207740e188f483bb0fac3c8891305361c4419d838f062e211462a866b0ce2243c0ee88ec84c307640e288dc83b300ac00b801f005224120e1c39f12b501ae1f5806b0dd1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d341f083df05421b1c16982b90136137c068c6f51449026e22a844501be0cda03cc06b002e111403c809d01360ddc012845500560f7c00f844d00520f7447c890501a2038432b87030512245c3bd87ab0dda0394478810f05324ccc38f814106c222dc1b188e10b5a23b484b890127be097448188d90a2a231a072c07901a203840358445002e026c04e82890f56247c01288f906ee1c0c48b877b0cae00ac014801f120a1b9406f80e50ebe2364480870b056a4f72070c02b0052005c00f8905004a23e4222809d013601ac8b189130f460fac93980e111e2037c1b9807b0fbd038601288f912261e8c1f5806b002e111404e809b06ee044407086d901f104460358017088a027404d837703d20ca40e240f9804a23e403583e107b60f7c1418f790d8e0ca438f88f481a3009447c806b002e111403c809d01360ddc12d8ab301f24cb43b087010db223c43bd891f0a2e1d7c1c688f50e16034203cc02500d60f841ef807904b623e407c86f50db209ac1f587a9123e345c1c686c70e761c2c38f88f501a24cac47840f9805600a400b801f120a009447c825b00d6245c3d083eb01c223c415086e504fa1a5c3e740e1804a23e448b82f30f4201ac99988c110b2408c1da88e111ea050446e833f057d03461da882310a101e601288f9004a03441f580e124e6458c03c806b01f20ddc08881c59f1a3e4c03a947a822301ac03c80f9004a03441f580e124e604440e2947b00d60ddc47a89130e3e145c1d186d9121618a448b41e980d623d4489836104ca23b20e2c2a311e9044601280d107d60384939806b06520444a3d82a111e10446070891300d603e419488f106e621bc472862d121503e601280d107d60384939806b07c20f6c1ef826905061ceca3d80f90dca145c0e240f981c209a41ef802501a20fac939806b07c20f6c141873b1ef251ec54780f90db2145c60e89ec81f309a41ef802507d649cc03583e107b60a0c39d8f7928f61f3c13e86e101f23074500862913f103e6525833d1409038606883eb00f201ac1f083dd0f721eac07180f9127a0444012806b08aa0f7c00f844d021e05040e885ad01c203ec48b891f11c224041578902821f00ac00b801f0052241448b891f11ea043c478835b266504460358375056d03e616380d100d601e407c837500d61b941f587b9290a428416d82d328f607a207cc0d1058e0fac03587b9290a044407c86e10e8607a2157c2f3022507a6121878c82230fac1f083df0e961cec12186f91add03e603c80d103d20abc00b83eb00d61eac3dc83db003e0f740c680f90222145c34d863a822301e40c68455005222b40a681110a5d0abe00b802919d507a61f5806b0f721b8c0f480c9055d0b6e1f08c4a855f245c15788f0858f01ac03c83771581039607281e8856b0e3445b8967021e1da2068c025056a23e40688906856b01ac36c826a85130ddc1a3426b84c2241a134c8e904d6244a0e2cf7911d20cac47a4079804a01e40e940e3804a23e203cc07900d600ac00b801f00522414071826107d61d2c0e2948522c6361a0e2c02b0052005c00f890501c609841f5802511f20c9c03583e107be1cec13e86f5123e245c1c683a71202048437581c484c3009447c806b0f461e3c489810d92ee247a071c02511f201ac3a386d907d603463d0891680f301ac22a8029233e26d446e402581a201e4035802b002e007c014890104c2009407189c105f20c7446c80c9123e043418b83d3122e1efc3e08913120a043c27a89030a0e18d447e410d81a201ac01282f9063a247c4e0826100f22404071810d11ba111400b809b08aa0f7c22683dd05b60e7436b85b1039623842818579058e240a012c26100d601e448086e3021a2374222801708ae0f840158025003e113401488f1038a15e4482826905120b7416a8399168623d41998f9284d300ac0148017003e01ac03c8901021a1b8c0e28579120a1564478877b0f5e247c08788a504d10a26130806b00f2240437180d107d60f4c165830504fa245c3c3891e84c301ac03c89010dc603442228017021a026c1b4836d11d207143aa8242838b0f6c00b83df00521d7427640d187a2096c03580b71a4a0984371827d123e0a24226825b016e349403582610dc609f40e283eb002e04341f083df00521e1c48b86f50a46142436385a723fe039c46c810f11e223740688ef68513241c0e2c10d00d60f6c1ef82610af21b8c27691ff0ef9038607081c484c301e448041c58dc607a2086c1c5036e0704035836f029e01e4480826111b22384489845d0dc607a407988f101920bac0868811118209a43bd878b0c0e1c6448f426980d60fac99987bb122d07160db81c500d60dbc0a7807908aa11343df890104c22384303845d0afa1c7c38c88f1068e23d448f85ad11d2164444541e987b60f7c2be84ec80f301e403583e10056005c1ef801f005207a41f582890dee1c641cf82b5120a0d1448982690f3a1b1c1a4c6d9122d0d1603587190dee07cc1f083df290a19ac363890f0db2321a15ac28903d201e40f984c5056a244c1a1866b0e390ad60358289073e07a438c86f700f207cc1f083df0d0a09a436386e10db21b22134c0b700d60b2c692825b04d20f4c1b688e8851307a41f5806b123e0ad4489878505110ad603583e107b60ad43708c0c856b13140f482b5120e) (ReplayFast.packedGroup 6 0x3b6c74d803b22721334a02920e805700ac19580db14ce16ec7bc83cb1f0d00ae29e82a71e123a2c4798f7900560bac1738f8689a30a9c6f78deb11e61342267c4a7054e133c7a78edb0a2e3d42267cf81099e0cac06d85b51ef223cc7ed44cf854e3baa253c50f094e462426744a7892e143c10a847311e60a9c23b84cf2332448c0a78227094e3b649528f3e894f11dc2538ef51f1e3ed4189853f10424b6c45d44a7894e0cac06d8c28894f11dc7768821094e21e2267cddd092e085447982a7099d143e28894991b5e3acc74c81290b9a0a9c28e8e951026036c287451d91e61474291c0db1d5514761538e888a230a9ca4c85111d9e3a4c76a8ea301b623cc7c84511854e14447508e870a2f4a5ca054511854e3acc2da88971d11143e0c78f9302fe072a153d025054d0d2e23b834a89eb46f4274cfe7136236d226ec1d70fcd13466dc8f7901b63722267cdb71b8e036c6ea44b182d245f2257c85d22710a9e20c82a6894f12540eb44a38d162db2153c82f054e41ec2368f9e88bb4eac7c24453a3ca449a153c2a708a6117424b83e3074d0a9e229845d094e05e460d811d2862110c22484a30b66074c69f82a6894705e425144a788ba114c0bc8c1b023a110c2248477094e16cc0e5818f23c6525c7c244a788ee125c24d921d10f2063c0e581c918c245e2251c4770936487443c818f22f20a1c0e4445fa55e217222ec45308e6306a229c82f1f6e05e4417849707c60fe421c847708a6351c5a88f9302b63d0c6f0921311de115ea058fba88a720bc24b821508a6115c6358ebc88af125c10a8db288a720bc23b8457109623bc63586850d0e502c7ed84531f0d115e9d58dee88ab36c410a8de488a72bfc0ee444da6d2502a1f5c49107d511163a192bc87f700d49bf43eb8a9e19341ad43e5842a3fea1f0c08906dd0f7e71792f31c3d061e0438186876b0ed46eb43dd8c8a44f21edc74f09b90f563aa82371966062c0179480877b0494060817113e90ed675686811ef50e9e75b821f1f3d0e7e3218840873b004c8f7439589220d941ca412388e608d46ba4117822e0b8c09189f0872b124495a905906b50bf68678ad105fa4f2a1c6c68b0072107c55e43898d260e221c5c49119210e26119873f24790e1e21a812519ea27d200bc01714a10df600b857283cf005c0f34105802e0412172c01705c90dd600b905e86e7005c8d14371802e166a1b7c017170d0da600b867286cf005c9ad4365802e1c6a1b1c017246d0d8600b905286bb005c333435b802e117a016c01700590d5e23583f316f219545d5434d8b4603ba1a5c05327310d263aa834588ee0d141138b4b1296267c9488685098a16cca06434592ae21ec40281eb0d0a16cc9e04343843e522a19fc2390cbd0cde322841308ee201482288790bea44ac8bc4333a55a452a09ec24700170c4c29f8191231a1ff440a8825001604f2195c413112d0c8e266803b083e483a18ec161062f13342b542f395ee21e2173c64505cd0bae39885bb137e4bd2173c68f03b9002e005821c85bb005c236908c85b71ca419142d38a7216d42b642c780a2151442785c513a2063c27780a9106e498a15fc6f927750ae6342884a856f054c2b842b58b1e498a14ec01700a2106c43c887d22f20a74467844f092219cc38c806f03e60a343d78d82855f1d342c142a390f221f443388cf286a509a14fc5b525710a76028903b10ce4b146c7942685332174432886110ce1fb443e808485134fe41f44283a81616d4615427d9f0e175c5ee42778d1e1922135c687109509a61d88276830f2724274818721824c9c09842658d6a155a130c68b0d9a0ec451c425d8e6e4502106c535022614ca0f4c16727c1079614e829f0fa507160f289908283064424081592349044e3738ae08223107c366410f8f061e245df410d86263d0207cc017170e24ea077c01716461c843bc40e585e20e2c49b40e3884a4d7a035c47700d622f2070c7071edd037e62789910fad035e23084311a9102de87f87d0813707dc7c14081806225e42f7407980622682035d203080100ae76d8f7902b63c12014cee71f26056c7964025a8a2392200fd32d02f60aea00bc02b0052007c00b8901004a521403586e304fa038c015948d07d5007e28d8342802f038c01583eb002e007c6288078803f00a401284a3098a00ac06b4017898a00ac05b80170052007c294809b0101007e00b8029003e143c06f809b098a038c01580b707d6242c10683e50f122ac206fc02b005201ac1ef83dd0e32167204dc0e300560fac03cd489004a01ac370810c803f005c262802b00520d0c298401780521494293806b002e007c370890a803f038c012802b07d601ac1f083db003e1e246068b18803f0094a42806b04fa01e4590401787c20f6c00b801f07ba10e403d893d26ea243a03cc02505b601aa012c02b07d600a4012806b11f2244c077879f122e1b6413e82d50b9a48ea015c02900d61eb43de80ee8053009447c807900d600ac00b801f0052241406f83eb0e92026a06fc06b04c21e841a4409b80f201ac06f857d12020f841ef83eb0e8a1ce404d88f105ce038419488f50546050485286c711c2247c37d86f51206044c48b40e180d601e43a68f9281bf01e40358455088a23742c086e304d60fac3a68749013623c419f8f92813701ac03c87390e8a)) (q (ReplayFast.packedGroup 6 0x93c17a8f411dee16cc090921083d707ac2a78349198251f22a7ccc11df107ae0a780510072104c4bd826303d6067c353854b0b66072c221810924ad150675a86811bbd14a675986811bb914967a192131df114761278dae8a3708cc9414405880a19f2288c477093a43c443c81f32076488c146450fa0764122120c2410521133e131944088bf104c8a78eeb007211dc0dd884b241e05646e984c508bb510c79a434988260d2222ac0bb066511062f28ba68837085475b433f8c8a0cfa1f2cd9315790d5e2af846f019e0b1427a41ff8922014c81d88670156478c122818f0cfa43447a341758fde49920a3c18f21ad04c6322857a81c71a3c2f287370eda1f3491e83cb047102166f083571bbd00ae071808502ea106401540e381c6021423891990262125c424802b083642a2098c085008a10648eb802a81c710640428f0f005624bc07181ff010a3c3c09883e5005602142388373275605d4029854b08ee125c1fc8aaf1f0e1a1c1018439088221e481d8867015202ac2c4818f048a18240a38149139a24ec33d86570caa16142c3851b0c5d110640284a10b723f2a098c3e5005602140ba854b09b604c21f2c0851e1e038c19542b987ca3b42042c41901090a6629c85b5137e4d92042c299010a00ac4978169232a3ada14cc0e3010a00ac24b829919aa0e9a153cead22723a2214cc02b125e07fe7568ea918d636ba071ca750055033677c83731ded02160158169010a465415390df019a038c7db802b054e11dc6f08ef903fe133401d91390886112422f920e81c705a486f91951f3d03367db8ef905323e7a042c02b02d20214071846d008a16bc11382b91f0a00ac153837325ee3de4029847707b23e047758f8302c200cc2da940b0a724a7498b887b0546210406693892465038e03480e306570cac7c240e380560a9c239837301c611dc7c08f7b0aba3e0a071cc6b29263bba042c45d005633549d58dd28057038c042802b24323d0a1eac7e70671038e04280e31e690d2e325897085e7176414742e98c96134a042c02b1cfa00ac1fc81811e1e125c21c834b010a1104179408580563c3c0718497099e3de404283d505d223cc7e642e983020a9c23b884b11de1a1434381eb1f0e16cc3a683cb0f9a1f4415d82e887ab23cc22a408581c6133c7bc80e31ef6038c7c2802b1e1e038c9dc83d510ba219443093f910ce1fb443e80851bd9133e1a5849700563c3c1fc8439030211060a98b508697038c01582a71df2486477542f3a5124cda071c02b1cfa038a15cc68b03ee0d2a071c2f300563c3c0718dcf18d63d82071c2f300563c3c12d8087092e0fe434582b90872080c6e3805118d607dc019806f17ea233c347836f10fa3d8c7af85b901c50bce0158e7d00563c3c179832b9f3e31ac6f042f3892e00ac78783f90872096c10189e7057200ac0c084971e1e0fe421c88f316a2054c6ea42b984b600ac7878203092e0fe421c82a713ce36da108cdf9277237c2015c2b9005608442678f8120e6089c0228fb70d160caa15cc02b008a084415c8ab31f6d0ae610882b904223774a498f8084372934109cc450ffd00ae0158f9b0423084c108850f1e861444340853d21be053c022936f08da0a9c043847707b23e4c189821b0176431c179881910f61104a05849d0d9a18fc3428eb71f7607747df421b9f2614f474a821b05d63cc479985d307d60f4434b8a788a2301149b782a71f260c4c77c90c71bc200cc28e450f842200ac7cf4211842600ac10891331e7108461099133042600ac24b928d07f210e411a8ab316f200bc28780bb0a7a11dc1ec8dd700a2147410890c68a1f0a9c77742f3902a0bca109c50f1e6a143c015821305063f32109c2130a1e0fe428880450a4a4bdc7bc9073086a4dec857831310522e540e2880b0caa40a433d4525808a02ec6e980330a3a4bdc9c78f788a3b014423b88171032233c435887f1ab51446287802b1ef5143e015850f05063e7a287c68b042600ac2878511007a11cc04e82270655144679c850f255221ec40a90c7007a4bdc9df450fa926143c6e3804529264aa443d881501764bdc9c78dd48a1f524c6eb435785ce378a179d38f1f25084e109802b054e0bcc1ab8eff26f63a2a1abc2f3054e0d5c1418f1686af1a2c01e82a708e602741138eef065710d41ab42f3854e3b641538eeb054e3bbc9218db7255221ec40a949100064e3c7764283a486505210dc2f32815084e15393ab1dd500ae10d8fb70506086c015821302463aca109c23508e6084a15cc2a71de90a0e10d802b00d20f8c24b83f9040610e49f58b64843700ac10d828305330a6489c4283854e3b641538ef900ea0a9c2398235232a053c10982831d12093c77b4283846a11cc23b83d9057214f41414213806a084c1f485f52249086e015821b006a11dc1959139099a2174432920f09a3219c3f68d9686570a9c6358eda843711dc1ec832b2272133405d90f910ba447c81b821a86570a9c6358eea805700ac1958ddd099f4a347db433380a60cca195c02b00ea11dc195803b2272133442e8861241e40ec43e81eb281616cc2dd84a7099e093c268928d02523a947bb945521b513463428bd11b59133e6e6928d1ee9129e06d8a6707a20f1c7ca432b80560a9c195928d1df10cae1538db680570a9c23b84a7099e13448c48f810056) (q (ReplayFast.packedGroup 6 0x1ac002803129223dec7c0826b04f901ae00284b323f601547cf8fb703d6522a02ac00500d20caa002c055000a01fc6f0846b0c8a021403586871bc60c44a3c406b80fe378402a846b000a021411391250bf630bc370872d0c8a31ec03594a5117a21ec3f8889524ca36dc271804728f20c441c48de3239e16ec0618cdd1b8e05c4a30831a810b01fc6f0864500aa11ac0358005294a106423b825f0d0e378c1888dd502c6024c3f8887b2816377c042851c80ff015400294a508320fe421a804100fe089c07b846b07e242ec27084d50bf630bc34990e5175607145d4861d175a1bd4a2e895281ef01fc002868100d6015423b83d901ee22f443d88790fe240ec9328eb71df248cc8f19109031e111c09790c5041e3f047a1407f800a1a0402a8041086a01aca528419005611dc03f868701ee11ac8d783f1098a19140928e891df60c441738eed1dee058c94e4125886a01041f884c5235e156401b815f283a26542d9812921ca13fc7198dff16f22d440fe8fbd1ede08cc0c681a121b503de34386850d0210d420c85ed1d6e3efc0ee8fbb0b6a110203fd0e516f20a145d5406b80aa001403f806b1bba37842348227269a51e2035c07f044e015400294a520ee10d40208d3100d61a143438fb71f7211ac32283f10cbe30bc39b913480d7001402a90770a52014c6988041086a01fc11394a5083248cc03582450c123edc23586930c8a0fc432f8c2f0cf6135438c91ce80ff0154a52807f18f6377407b86850d0e37843248de281ef015426d8c7b294a106423b81bb117901fe02a8005294a41dc21a80411a6214a403f86850d0e3edc7dc846b07e242ec26a8fc3239d01fe029843520ee106423b8abd0d4a48cc90d806b006e053c12284ef0c123bd409284e3221203ac298852d0886112403f400580aa03dc0028337044e10d402083430d0a1a2c34380751f0a34447c3846b0c8a0fc433090bb221a135439b910a868710d401588bd10f61fc4932822b1dd646bc121400581ee015420c8477000a374c345825f957a1a940178037029e05646db89ff1b8d001620c847707f210d4020825f08d619141f891af00ea42ec00284c509aa3bac68891cf006e507455e8f830d0a0e2a12fcf85000b106423b868b25522af4352887b10f20014000803702c60564412903b26f64fa47448eab077a3a6207bc05501ee097c19bc22b1ba5097e01590771b2503de02a841908ee03dc63c8dd318f6377434592a909b606ee55e86a510f200040178037029e219c97f8db707fe13bc6f085fd0bf6330a07bc41908ee41dc21a8f810d164aa455e86a510f2000401b814f10ce01ac77a83ff0c12049427189f5235e4424277853101d60e742f684430a5a4c6403fc7c30cf9015620c807f04b6345c02a8227037600e41a1869304be453c1a28753066e43840a781630d0e03dc6ea8de3010a157c9fc83798bea0b0207bc129049e351477d8f451f2a00fc07b84c90a3251b21a4c5e524110d1611381010d2636bc65d8e89025200fc1168eab052a0f1c0bd946d03f60a441288321822e146408c425f80fe06ec1a186930072015411383450a5237743a98337029e1a1c7dc824f8bca41fa0ddc05500fe096c1a28419076a3e6c6eb8f9f0d2606ec0b2c645083222f4919887922f212447ce820f0899015603f825b1a2e0d1420c847707b2059401c8b4b25ca267c4a583430d0e1fbc3f987f1038e16cc052886710c221ec29482c12816156c2fa86150bee150441f840107fa093c248805509de1bcc6bb8eb924fe1c2c389871711861a743b783211731059603f825b068a10641da8f9b1bae0d0c349816503771a1c7d082e71f3a502c43c91f115a9059620c84770d4a48cc0b182450a363e2203fc34500fe1a1c0b281bb0456117a0ddc57102cb01fc34388bd10f240ec43d882500ea0d1420c847716962af43528f7b1f3634646eb8349000a00044f5814f02b23ce4060926d230e4fa4756407f82ca0d1420c825f044e0de403f81bb0d163e046e98f87229e3bac09283cb02f626ea0ddc039083211dc0dd8cf9241e17d4262855f1f72453c0ac8efb1e8a510c6f1455f8d1e4ce203fc22b00fd0de62b8825f868a106423b825f00720e345a592e5133e3e046e981c70b6a3aa48c48f8284bf0d1420c84771ef63e6c6eb8fa106921a2c95486a510f2053c0ac903b0796179479c8983031e067c8f18eac82cb0d1420c84971f6e3e7c20d914f1f0a3784870825f02ca3be21a4cf7b1f363e2434581630d490d161a483430d261914237898b068a1a1c1bc8227224a17d467c9294868b0d241a186930c8a262c20c856b068a1d246f18f950d023ae43a9815702ba3d142af8efa8ad70d241a186930c8a262c12d802b08ee0ed46eb8fa11f12014c3a4906715aa49bc777818f02ba46921a1c4971f3e0d0c6f043498ad609f41bc85731ef60d2403f45738ad609f411583788ae308ac7bd43798d0e22f443c88670ef6106423b8abd0d4a2d2c00089eb029e0de46eb427d883211dc13e8571044e30ec7d08349113909f6342868b04fa3dea2b8c41908ee2af43528b4b13d6053c7d084df20e115ae24b8f9f1f0a4eac20d437987fe049426f837909de0aa42ec852e8acb191461d898b1f2915863ba867a88bf117c7c0455da39e449a2a7c1f303b50ad681d8867056a478a17ac25b1a4a) (ReplayFast.packedGroup 6 0x1a2c3438e411ca20b9c2ef913f07a239342fa90911c3e0334722803b051103363a485df07a21f343b88041019a046207bc02b000a04dc70a80771c9610640cb80f71c99065e0158005026e385402980771c9611bc20c85d920ee391440293f910f240ec8f1914b031e38bc1ef9225098a4b0209bc02b000a191403b8e4b07f204dc342868b0d0e3904728945f1972071489f4137800a00ac09b8da100ee392c044836f1c9a11bc1ba85470a92327c64d84191096391426d8277239e39441fb8733001e00bc43e90bf119e064e56e8e40826f00ac00280771c9611bc1ba854b1c5e14dc24a841908ee1a045248e41031e1a2c2ec90771982391470f8821255602ec43d84c5102a19d409b81531c8501de015800500ee39340c98197032601a4015800500ee39342488645083238541738e510d0e1b342dd923310962d8c43c82451c8a18248bc868308d61a4c720820303ee238c1b88b66832f327c64d808923f2390463594931c8a387c2358452832700ac0028da10056001403b8e4d0922191420c91891c2a0b9c72886cd10f245e434993ab1c8101de01580051932327420c8477281616d4440887910ea40ec43381eb1ca21a1c03b81931b424d2493181f503f207dc304862509e63904a2f8e1523c6065c2c982c90f4e1e9442a87310765064e03b81f3000a00ac0f58e510d0e1064a05887910ce40ec440887510f6217c2da81931c2a478c82192f90b124eac2c982450c4a39043d3869323a9064e64f8c9b00ae461c587812719f6387c89c8e4480ef001401581eb1ca21a1c20c940b10fa233c43c887310ce22043ec85390b6a326464e847700ee3684477934924c641440388e450c1a13cc0178033021211ac70f84e3224e17d431e86ff09920bbc717880910a6064c3b2859880ef001401581eb1ca21a1c20c940b10f240ec43d885f0b6a083c70a8053229638bc09493ab1c821a4c0ce8bab16da2ecc722851900ee44e42648e1e841f1064a058881106221ec40a802b000a327c64d868100ae12548c38e4114924d1c4fd818f1c5e091488082711c3e08a416281071c8507ae20c940b10f2219c81d85b50056001464c8c9d08ee1dec34781eb2692498c304860d09e6083c0fc81f70c423904a2f8e1520860eec2f283d11881083e015800508ee1064a0581eb11de3914235887910ce498c27793490c1221f4467903b11021f648288071005e00cc0848e1f09c6449c2fa85e5099214bc71786fd25e218f470a868b28be39020f5c005005636843478419281621e481d85b5000a00ac0f58e1523c6063c2f28ad51c8208263458bb283d71a3c002802b0d02390434584950b6a327c64d918714923fac0dc8bb2837714ec1cf419d886a1a4c20c8baa82cb0dbc10491c6819b11bc3a483dd0bbe033207bc5450922171c9d640cd8bfa17ec1f69344819711ac4434085a3f247f4744406b833e49f202ac25105c640e40ce40058832001401891fb09665244113814f1a2e0154035946902b201fc065869308d6191491e91250dc217ec04282a32816033427180470242203c26483951e8103360668ed8810b0154002806b28d212cc0ac8031292201fc8fd822701960404028841908ee0f649ca937716c621e443e86f120760794467806d0212412474480851d31032e002806b09660564a3480310832032c151852508ad032e002806b09660564a3480550062014420c8477272a21f4467806d02123be47a1808589c6011c264407f9dd643ec79a406b80aa001401894910966345c0a791fb044e01ac23580cb185e449403f8d31010a3bd407b86871f721cdc8e780c3229903de042800500aa01ac065807f1a5634bc0188051083211dc9ca937716c621e443e86092076233ca2f806d20923aca042c00500aa01ac065807f0d26191423591fb044e12cc018841902ba3e3c0808311078e3acc7dc86870a2101fe8fd822708d644942fd8c2f0dc21a4c01894910966345c034849707f24d34042873d11be01fc0ab93fb09ea3b62065c031292212cc68b814f23f6089c03482031a223e0426d8c3b010a3e1c77581db1392430432885fb089e4254286843c810b12cc9fd826280d7015400284b3029e47ec03586871f6e3efc2eb82af025d01ae02a8005096600c4028841908ee4e5443c887d10ce233c931806d09de3edc0a7806a80ff032c4e48eec80d7136c08485d90b0614bc14b81d280ab00142598031083211dc035946902b20154151849b2816158c03f81bb26a901fe7778f3924263e7202ac0050062524403594690966056403f805523f6089c080869310960594756407f883211dc7bd8eeb1e6a23bc909940b1f05015600284b300d60564a34814f083211dc02a8f9f11de522ca0582f480d700148fd8227083201ac03f80850d0a1a1c32280f713163e6c7dc855f0bea0b040ddc85d09a2219207bc0f708ee106403580850d0e001401882a3093616cc03f84b3029e47ec1138051024204040928f9b1f723acc11183d123a2478a092c46f09be05cc27a40f788ee106403580850d0a1a1c00280310546126c2d9807f0966053c8fd8227024a05742b280f7078e3ee43a5838305761f42092ceef1dea2f7477d40f78aca3e3a042c07f00d6125c002806907f210e48fd82270062106423b939510962d8c7cd86090c8a1a4c237945f0cc22aac14e8eac80ff)))) (q (q (ReplayFast.packedGroup 6 0x3e620ebc1d7073b0ecc1cf80a083af0284002822b22a2376c7d6800501420e74758822b0c8a125495a806b07da0f7c7c6816301261fbc0eb8f3c87bf179402b849513f60f2c1ef874b13b235b4383918687db46247cc83df1f663ebc6778f8c87bf023401293a3058a041c8c343dd8d123eca1cec39d000a3ac420e83bd26f600146ed43bd882a0ed60028f98873b02841cf839d076700149bd8eb0873b02841ce839f800a08ac8a88dda873b0284a42808d000a3ac424a805700d627ec1228f991a523cf401c8025230e088416281071f190e5635e86b109d90e2e337838a8723155c2f884c100590e2e91485570d6a181219bc3431b41030e06180c10aad0cd63d6923a85db45e425742bb8c2606166ab867c8143028475b82bb08e6191404380a1068a121c0c2835a84cb0d94132875a8577028470a42af8116154c1ad40a1855e0284727936d057506e624a817b24b2178c53f40a1855e1254050825305761a6481880b5001e0bb4233928f037212aa176c253092a02d434c86811c5a39fc6d4841d05da415473642ed831e204c0cf8e3e857700147d840a1855e028415d8e4f23be0bb417ac49519a109a6344826885db119c24a88b5125e0bb419a8f9285db24bc0bf90e3031e0bd41768fb6866b3e7c17a83351c1a3cb47ec901d00662b740fb868907621faa19ac335007644e406d88651b9e3d4c3f68adc866b370c7848ee7006a137456e42f5883a10546fd42ed9f3e0b9e77c88131e850aee24a80051cf23c9c80a8fd7057638240198add0fce0b9c7c9892f03ae3daa173c00524860bb215dc00505da361c6c48e64855f0abc41782ba855f0abc091869f058d0abe1fc82bb05ce410421882af240a02cc348847306ea191424a80890bc2172417a8b5706ca1d6c35986131a990bd655c866f05b21de2157c6910c8a1254044823720ae0b6415742e788e60dd400282e705ea050c19b9073125e496484482031f1a069419a8c7f1052147c1c543358bfa196415e833487172db45b4862916dd0cd619a8b7086e30d943ad433788e60dd40a18203000a3e3432283f90d1e41cc32b865518fe20a428f8c3f0cda0e445b593eb06561cc4705433596be0cd45b042f5a4860b9e2398375000a0fe40a182e5887231b48b681a58656376a0a1c4950112015c3328a45007a466412a814323120694063c5f1005a130406342bb85760b1a0a2c01b02890aee2328375030b1a440ec40d7899a105493d91388143035c0508185000a38549b68eb0830b089c00281011c9e4db47d840a181ae001405081850576331476642bb998a0aea0c2c22705ce089c839800507f20cdc6628e588143035c113800505ea0b9475e8e1b1d9a010c050818517a50b9606b82f5044e00141fc86450576121c348846520ae4ad448c923d0dc2181436185eb0cfa0dc4043804323ee4f8c1ad82e502de070c914437181ae0bd470a42bb9c3247dc15d42f5844e001417a82ed1c9e010c81942f5905e0bd2195c1f71efd0bd611383f9058e0bd482b80510bea3914195834383ee3902163c0051c91035e113800501ae0b1c1a190730d02094c0808e790d3202cc9e642c7844e035c1638eb7044e0fe432286931c2a021c2399125185e1b8430285eb068a121c55c905b05b219f43d682af05c90d160028eb0858f00140808e4f217e003c8198fb081af0b1c06b8227068741cc70a40d7844e41cc1218227068641cca52846b06ea191424a8089000a0fe472c8ca30d22415c55c82d923ca035c5914343844e00141fc9073066f191423584950112089c724869120ae4ad491e8ab905b2326c8f28229283e390a177c08723ca032a173d07304850b1e00282ef058e3adc002805105ce3aa411390570bea07dc0288ead0657105c18dc03523d20fa2163c051044e0c6c1638e4f08ce0274017841d1f0a07dc77c8fb700de1fa442f91391f3d0b1e24a822707f21a4423290570c8a48f416c86e10c0a17ac33e825506560274163800f18110cae6c98e4100a207dc70f80331c8a105c8f49138863701a4028800507f231b47bf81f71f5a3bcc019806f0fd2217c89c8f9885df0bbc75882271c2a4dcc6d742ef844e0fe424a82ef05ea119c9b9809d001e02c41638de085eb090c1138da1092a0b1c85a42ef9c920bbc704821f1fed0bbe11384732246376a173cec91d863a3c1648eba85b30b644c883028593133485642bb85763aea163c69108ca415c3229205123240b491e42bb84523e32157c69108ca415c3229205123248f41b8941e854711bc3228c3b092a35341ba429da5de3de2144d1651bd5079e0f38542850b089ca03427d82c63de2135c263130d097e46686c6842719143478678841f1dcc35c41ef8dde1bcc92041eba2321dcc2d3419d88de1a3c1ee4197a6a604de3f38adc819b16d42b440778066084a015c1c503de265a002c02b000a393c002802b00ee392c20c8645026e38540668da1032e1a1434586871c823944173913f1c9a17d40ce8e45006a0a220cecc9f19364f120cbc005005603346d081371c2a01dc725841908ee212c72281971c9a12441b782c70a8a171c6558e5126a6387c3f380330a9e4aca0cbc02b000a03346d0884b1c8a04dc70a80771c96327c64d841904ee4fec7288e2f01ef1ccc90092f0819b00ac00281371c2a191403b8e4b193e326c20c80f70d0a) (ReplayFast.packedGroup 6 0x7fa150d2e51f3107fe322846f02ee001406886931c920d8c04480051f1a055ca3b8219012a1fbc0ff8eb0843300dc77941ff88fe07fa0fdc69304a612548f6846f06ea022432281c5033a196c077857507560fdc007902682ef03441fc824902ee11bc27a80051f1a07ec0028e49000a3e340ab947704323eba124c6930112094c24a945f016649648f68991033a0d9a10cc33315ee000c89841fb9c3251dc0fd4205848a45520fdce191d963a3c08cc53f0231079623791bc83af51ac4268352838f08a413440d181a2002a0cac43917d903460688195058e00141fc8e7d05c9065606880051e1e39220bbc0051e79051e13181571dc5045e22786a90cfd034608b820501a2002c83b83bd0689050e79e914b1f5d045e10280d10016462424a8a49031e1a9c660822b000a3f7477940e3847230ea068c0051efe00146ed80d100161764071811707c60fe421c8417001611bc002864511f62e9c1b18143167e4aec92e8f8d02ee098a0a1c0051d1e3c9423f82b50fce2cda08bc46f000a0dd42a5811704c62cfc92e41198626308a08bcbc722a1038e00280cf1f1a08bc8a840d18062002c00283f90bb2034407184db27f619d479e8f8d01cf2cdc5a38b9a81c7002c237800507f219146368f1308722cdc3f487e70fe2038c7618ba711f611fc15a83631fe9038e23783750a9608ac13185ee81a3176423784df20ce1b14090843f01a21cf43a482a10a8e0aa429a855d0871035e0608167219102f60d688ae814311cc0a1837480ef034c9aa400b80ee002c00283f90142014c06b94a5017a045c07180e7028e1a4c08c81499bb63cf47d780310281051e6f481a51e9a50a490540e788d6449ca52814902ce1a4c32280052852051c3f787e70182011c2358ddb1a5200c451d919d0aa6023c11381090296058c61780e706be3e320a4c46b224e529423f80051aa637a40d28553285200c48db8ccf2429046623591270c8a124495a89190ee6135c8e740e3817a46c406b40bd822e001405080d70016038c08c8ef324ca1fbc0a48491017905263498645000a45e420e8dda817b052493287f9017a1fbc9ff803708fe014c0af91a5032a14e481d904307261fcc46783d903ca00146ed8d27083a414471e82b503f207d4305889925321f54369870f113505260028fae8233035c00580a1022e038c349808d294a014c23f80050292046401b815f24ca46943f7818f2076410c122851b1f1a063446d81c71f5e49943fa9061006e11fc029815f234a063c0028ccb28d62b547b641c788d61914519813123ca0fac9fa92fa8293035c00580a1022e038c0028693023249943f7903b2086091428d8f8d0fea418401b847f00a6057c8d2818f08d60dcc7d7946b000a2b547d94119800a3bca071c47f000a0f64781815f24ca1fbc81d904302323d340718de9083a0cac8db4119a06e14f410c90c681c701046a9808d294a11ac1b98fd50a720ce42db843501963e1c1f885fb01c6446208bc0d7000a0f7c8998e4881e342ec1f881190bfa17ec26a825102521b1c015856081af02841fc83df01ae052408b843918da00147cc800501e23e340b189231bb503c6349800502f6071c07881591e7903c6349817b038e08cc01c80530c8a001406092130632051c3f3885d26aa0b046ed85630ace17d486c8c4718b244ac19a80f0828f40ec8bc91e3089e051a0e3c03924ba071c5ea41178292035c1ef800b1a2e02840028f990d26014c3228005082a00e408b8f8d28ee058c04a894b0fde13148bc944309223cf40a08fae822f1054349800504660a540bd851b03f6091412890430ffa217c9aa8d29098a045a0a4c0d7105e0b1a06bc0d7000a3bcc0eb8f9881af0f7c05083f9029231b400282491f1a3e643498645000a3bcc1768161004a08d48ca88f702d21cb406b424984920ece0bf9194849308cc3498645000a39a4714803b099a0bb4221849111ee0c4473b872d17c639ea0a4c69300a61914002928d1cd238a420a803b22721334176885d089e124481d88671cee410c8f192f90b1214e48a5858f048a063c3048e3924ea19ec56a814f12760522050c34504920f7c34980a1000a0ecc7c68163294a11ac32283f902020dd4113853701261fd483081c50cb61cb42b784c5293e0fda0e2c693092a094c8f68645256a11ac1ba945f0112479416c81c519722c8a1b8c46b0c8a443432f86630d1e0dc219cc041253213141f642498142002c00283f907663e340b183df0d260d1424a868104a6517c21c8c6d23da1824a3b87251f32024c3f988cf0fde219c00280a50072466c6938ddb00a20f2486c8339080607e40fa8c31186e03d412443df800a002c7bf43b3801600141028eb105df08cc0804205800a3dfa0ebc415229d002e0058077800a3eb2005c3df010e0ecc23581d7000a01dc8fb84e3224e3e348758229274634a479e91e5048e002c7d7407787660f7c0eb820500a611fc0028ddb1de601dc47f4205800a4e8c6948ef305de091c7d79111040a3cf21efc1d7058e0f7c1d943ed886a0fc21efc46b0456454400290bd02be3bcc8848dda873b23fc4a3839c8767075c1d982c7077b45941da43b3800a3eb412d800507f20b9400283b308e6075c029847f000a306c47f87fd10be3e641ced1391de5035e00282ed01ae124444241d7873a0ef40eb43b3882a)) (q (ReplayFast.packedGroup 6 0x7fc4f58091083e0cac107814d2586098c729409193d631c44e180910fde083c3558f9d15ee23120ffce4508f6107c107849d10f221cc7178e5104ba39320a6ceeb045e3bb2078c01308de01d402a848d00ba191434992b50252176421782ad0106407c4a08b4319e6140427d947522b206cc2bb8c1080270154015801301e23ab48588eb30227107c8a78e8881e303c4009807500aa053408981fe84bb06449cb41ff80ea10bc156805d203e140427d81b3216207fc6c9832a83ff107c195914f04563baa0f2cd930719053600980f100ea015402e802b0226476421782ad203e140427d81b321623e6c107847b1f3a4c1c7774113891a0174322869304660a5495a811281e3004c02a802b029a03c412e81e51d66094403a805d03fe10bc156901f0a0213ec0d98039012a1fc443d831782223ae212ec02b00aa004c0a68ead01e301d402e80f103ca04a421782ad203e019c28084fb0366097419d909d04020bec01c847b083e0cac107889d241e16ec2628d73288103c603a805d03ca476421782ad203e140427d81b3062e3f247f08f5d1ff23ff4345815701e10c5e1078f891e723e747d0816301e1079603a848d00ba191434992b5025210bc8588083203e06340fe850114e2514c1e0867f075607220a6c01300aa079419c90b1029a3acc128841f06890946755822f1d51053602e842f203e14042468409216204a401c80750c8a1a4c8728cf503fa29c4a2983c104a2068433f822715de07241d285b3029e053404a85370fea418474483171d650d166108e88867301d402e847b085e0ab4858901f0a0213ec0d983390676097612e832a867711ec01c841f041e0cac8a7889d141a3bb40b1944086730174217901f0a021234204812900ea1a4c8728a71078209440d081d1044e16cc20f899e865700e420f820f24d109767c0822f1f1d0796009807500aa123402e802b23b210bc15690b1203e1024277850109f606cc75689eb03ca31c47cd820f01221fc443d86ab26ca16ec800420f8d1626e20f2c47b025201d4322869321ca33d40fe8a71252a514c1e081a1012219fc0e887ef0ec60e942d98873029a14dc2ca8f9c802701d402a805d0056004c21782ad203e140427d81b3216239147258e411ca2387c20f868b0b7635520d9c48d0812019c34785e50786097413c401380ea0154246805d0c8a1a4c95a81b303ca015424686450d264ad403a805d23b2411c09490b1085e004c041901f03fa13bc280945314e219fc1e087630ee20e941d58aef039239342d9818d08f2053429b8595113e21fc20f82058e6639420f2c02b1c8906ce119829502270944538842f0a02407a078c47b0b722bdc96e405580163e8c078800b00aa00ac7238f97007217647be8eaf103a1a2c23d9269241e08bc26286751f1503c60058fa3001601540158e471f2e00e47be8eaf1f4a2074345847b229e483c9618ef1098a21ec094803f09921fc492f8f3a80ab002c7d186930c8a01544c5802b0016391c7578f971f16107c23d8039045a267c55e85b30d0e2f747d54055801634840058fa30252096c68b86930056002c0788233078e146c14a8251049a07f402a8fa51f2e3cec20f8a671de2083ca3640f1801600ac72386930c8a3abc7d28f971f1611ec20f8039229e058c1168091133e3bc43f785b50b7607947d38fab1e7608144754055878e0152015d077005610a402e933b01e200ac195846b27e610a402e901f285a17ec2fe848d0812019c50380410c8a142c8e9914704020b4416582cd0602141415781130366496c0e6818d0e7e0ce405b89631f650cae235942d0bf617f49f984c5091a10a4204806700ba407c50380410c8a01d4157811323b2496c07e81290a02265c2828201060226c40e6814f031a1cfc05b833912c63ee405b832b1f7a507477d4339891a191419c432b86561a2c05b848d0c8a0ccc74189630673031c84f43338b6a14e456293648657385c72e8e311c4202ec4a7402b80163e8c0058fa500ea03c40208645065612440948435019617341f885fb005637fc88c88890ee60064341880b132d0cae005804108d60ccc21a910907e2131419543338016391a195cef1283a3e9a190c4292206432c033904e81e3529c349800b0c8a0c8495a913b01e10c862468d2101e10a86020843509aa0fc2148c24706260a82128c25107820a420b2c46f02c90b962db853918dd0b1e094927883db174c0f642b5833a30ec2fa8227067507b624886450d1e23ac3b7821303da338c12c42a18452056c1a99155108d033639680cc8433191424881c306b5079608e803f02ce035c0fe81e4841f05ec01f832083ff058c0ac8e9c83cb2c2c00d90e5023a00fc79590c90a3249da0dec66f05b21de448c4177892211ac322867d041e26449fb40f1808211ac349843501e101560b5824d00a903e639889bf01f105b6347874b115503e62dd868709310346237854b06e9002e06880f92432002a07cc0d10d26191407c898b001503e600582c708de05dc2a58375000a3e34a3b834501f205740b687ef03c905b6002903b23c6063c9798ef281f3001407c87ef012a0a840de821881f3014c2a5816d155e022c322846f06b611d406886932076219c8f19043031e091467f80f90cf6182420093fb07f22ef463641e5a7f64b941da4177800a3cf4005817703ca) (q (ReplayFast.packedGroup 6 0x12343228693256a00c403a81ff08f6123403a812709fa3e842e685bb0d0e49fca2081591e71070e09882450ede4e3424686450d264ad403a81ff08761ff43f88a3b044e070a0ffc1271d590736042938d084a3e7475a847b039a3ef42dd92b9235a3bda0e6c42508f6012c2358d371a6612343228693256a096c01880750ef60c441e88f9102c608b486191b7234a18e493489950fde07e40fa862d031e03cc08485b32076073421d91ad084e0eec0c682af1879021601880a50842453c042825d08f216d4a05899510f6089c3f8885f21860fa40b185f503fe0a742af820f062e08ac754429d853a3aaa0ffc42100620974a05887b10be0fa42fa9357098a1fc48618163029e31f423c85b5132a453c113822b1dd63cd47bc8121033e07a48ab81ff01d5097600182f70656080c1848227014a123403a864504ba1a3c3b792b50387070c50c425d8842453c107825d062f1084018847b00964bbc62f937f0446343c824425d9d523ae40fb85bb04b90c2651d816d0fe232ec43d8309062d0cae210914f014a3e0c69b8eb50456502217bd335084207be2468f83013635e40318b0722ba063c0f28f40810b10848a780a500621a4c04282f708f216d429c940b132a21ec43c887d044e1fc442f903b119e430c63e935707d24e340a78163098a17d4913865d0656012c8d592b321b207bc824432b9d123a64755812124ce4e0a042c421091a191434992b5229e02940188075271a021423d804b044610ec0548245031e04c48f6867d0eee184419590c318fa053c0b184fd0b9a046c93f81cd078e3cda195c7f103e221ec0888d4282db012c2108031230652ac8b440858842453c0b68eb90d9a21ec3f88c7d010905b624686450d264ad4184822d02da3aaa184c48d0ede084c3078421229e3a24018807514761fcc43084fd09ae172c1f489d10b4e1b1c2fa844485ef1084349914f014a12340188ef71a6e4e3475a847b0096088c0f8843b015204848618c7d048a063c0a78f4123da437449d93e0858b1a3c5b642a18d26123415042a588f22c0c24d42a184a60dd458385a323d90a5632d80cd898a0332140c1cd250a0a3212ec5cd16cd07fe1af8ce8836713ec28081b283cb056429e8a2e838b109c5f781c50bca083a0e2c063091a235c5fa866d13f506fe2138b6482ef01d4093c8a9084e003c00c888881f314f40ad80f8820f11ec81d8873226e4b22080c15b15ed03c6235848d0c8a1a4c95a8233071244948e785fb0bfa13542058676819710949878100814316ec34984950112002c322846b22ea04040e28537044e08cc893865b0e5a22c444c81631e1901ae32d865f21462f32009c1910b6a424a001c00b0026000c035803d054a3e8a035c0a10006004c34084951efe3924035918914923cf47d7822b031e41a48588ef28143000c0058fa28007004c05080750026032c001808928ea15241a89187024e07fa001c0cb0026002c078800300d606fc3409189020e107c8a7817721623bda0dfce4b1c5e12548c48a491c9a063c2da881b2162387a083cfb508f20792001c00301120dbc83b8f9d01a23ce472284951492063c115906921623bba001c06b0d1612548c48a4911923e740c78e451f363ce423c85b504560564a208003263d032e005801301e2391c0658f9700ea022420f81071f4a0dbc7d3817788f22e7a083c0391a42015c24a914f1de200fc035918713c627ec79d8107048a08847c540cba0ee01d411581771e761a2c24a8645011245d46908fa502b2024c3f8887b0fc6153444680ca82ef12546908075037d03c603a86811efa390403581771ef600e420f825d08de1a0479a8e4100ae12544fd8245044203c47bc425d8d023e048ec842f1f0616d416282f682ef1a047208075011211ac9f98177098a136c2718f831f02507477540a188e63c3c83d80a082ef01040bb4251885e235a0ffc42f055a17640418971061214d20f6c74b257901561c5866306ca01520bbc48d08521024444414788de191453d875503fd02467be82291f1500ae723822d1f15004e009946708e600f497b8c1b1e1e3354005802b028e3e5a015c02b0026519c0948473007a02748cc814f25ee3c3c946800b21ea032c8578cfb098a1954405805b02ee3e8c7d28fa7041e0cca015c01328ce04a4239803d013a089c97b8c1b1e1e3354946800b0bca07b4048802b028f3e947c58f3b1de2207406d402b9d8200ac7e24091825210d415090af19f6016c02c82010a06309a02ac3910aae12f45fb402b9fbe3d6c09e8fee8027191401580550026476421782ad012211bc619835704a2051c3aa80f10d6e5214a5841479f1a3e647bf8e490072051c11780950fde3ac47d78af71e79094612d8d1704b9024602a805d085e407c27d8501055a47640098091274606cc8588e491f5a3ecc7d78ef30a7216dc9f64091802600ac7cc401380aa01d4009846f01e2024402a8013186611bc03a805d0056476421782ad09ea407c28084fb036638544f5825d04a2083c756841f25d22af212ec42f00ba407c27d82ad0a0206cc24684090bb211bc322869321ca25040fe8a7128a60f041408aee81230154009846f00ea03c404841ff807211ec20f820f0656336482240f1830612342ec842f055a1024269409180aa004c619846f00ba00ac07880e323b210bc27a901f09de) (ReplayFast.packedGroup 6 0x10ec978824500d63e720e2d38d14f61a4c2128c33091a11bc32283e3038a089c61791250e9e17d430282c1233617ac42e867d2076091421d8e9902ae3aaa0e2c075271a29ec3498425186628ec0b687f30fe23a64755886110f6055c16082b50bea3ae401187331d69070e246846f0c8a465c8ac85fd182905de53d86930c8a0dbc2a2802300d600842fe85fb21de05da0dfc23911cd069e13b820e82ef097c39e8d62827f16e41354111910220c4083cd0b04e103c63458bd881a7196c3aa80a988de0cfa03fd1cf187101ae1b78021091a191495a846f23da19f43b9860f07b6097a011c36f004600842468645256a11bc32d874f0e7a04fc12f40138006002c0098ddd1bb236840358dd301a6375c345807f1bbe11e42da93670151034e00180131b42002c6ec806b1ba637740698ddf083e16d423c822b133d034e6d08dd3266a36bc065c47b173d01ae2468ddd1b4231ec03a86450d2601ac6eb846b00fe377c9c68daf0196502c20891ad01e236dca0e9479098a464c1f782af1b8d032e29c85b508d631ec03a864510f621e43f88895020e49940c88db71b8e0abc14a84f0815346b46db407f98f605da035c693091a36846ee806b00fe36bc20f85b50a724fb46db84790072191497a899510f621e411387f110be041c5fc83e9031e371c042c5f5244e435a03fc5390b6a107c042406b9b4200e42468ddd00ea19146ef84fd083e453c6db9213024217346e3815917f250cc3f884c510f614bc3668de310661dbc09888c30e0e084c0d384508027004c725806b1d6601fc0548eb308f600c40058fa5000619140658f9b08d61094088831101a63e3c122843b045a193a088c00b1f4a3ed403a8fb90b722654116842701e23e3a069c645091a1a4c33e860f23da1094235847b006234c403a876d06223e3c1168639132a04242d98427223206cc29640cb8d263ed4759804b08f600c42468645084205b4111822708762e149788245031e3cfc8f6867d0c22032c7dc893b0b721a1c0f491ab241e51040698ef481971084349877107a20a340f991b721da053c2fa8281066a197203fc01300d63acc725807f01534bbc7c0407f802634c40058fa500ea01fc0938f9a80ff1a4c009806b1d66012c23d8e4b006210840b68223044e10ec12281311f721a1c8f5937e80d7004c725803100163e94212806b08f24e347c0868b07c901ae0098e4b00163e947da806b1f02476c1228d93107901ae009800b271a3e92009c003001601ac723807f1c2a02a40098e4101963914066c20303ee10940df40cb8b6a11ec01a8421260621f446783432565004e29c85b50096123464f80750c8a1a4c0098e4508d61094a05887b10f2225481d810725e24b140c78e2f048a0abc8f691250cb608cc3968e430e4a15b40f481611c3d004e34985b50b16012c23d80350842004c8499303262e38bc0c7887b10f2042442f903b22724b1470f824503d2059c8f690dd127502a670a8c9f0016391c03a8e4d01521a143498e4117b200d406540a99c9a385464f80750152032e0938e448153012c23d848d1932327401a842104464b140548245072604c48f68e510ec616ec3438111262e26b49bf8ccd110203cc2fc85f703f207d431884c710ea210c3d2872f0d5901fe005806b1c8e000c212807f0b6a14e40428e41040607dc06581c51c89032e035800b1c8e109403f85b50a72021472081f7281621f446780710d162204418887b10be000c1018063091a326464e8035227201bc026804f16da1a3c728924f048a19b413a840f01ca13bc3f24085891a1a4c1298b0723da063c3b182a480ff01ac0058e47266a3932035c00b00fe02147be806b25de3aba050c8790a1e4dfa035c08500fe002c0358fa7084a16d423c8f7d0062032a035c07f001602140508f9708d6022469080750c8a47941b08425001601fc79d8c7d0fe221ec0ac846b010a3df400186450406449c0fb86cd0d1601ac3478faa8143002c7be8031084202847d384790b6a032e1158994814310841f1800b1efa000c0508fab0d1e10e410181f70d162fd2050c421229e3bc49098f3b0b764c2c4bf8c7c810b002c03f80851d5e02847cb842508f6012c01880cb1f4e050479d85b508d60a7c4ca92f523563bc4113887b0212011c6178895019a1322065c46b0c8a0d8479d8c7d0fde1fc481d887b087609140988fab084a1b32050ceaf009611ec3498d1b1a3e00c432283e30842453c0b682231de207c411380a90242430c63e818f029e3cec86b90dd0aa2113c0de9226810b01fc018800b010a028423c85b5019502860058f9700ea3e9c45080a11f55021624a869304a647b43b1842123f23e9c2da853914ba0a9203fc031000602140e181ef04ba11e42da842500fd097610182f7061207dc34592ef16da1a3c12e430985ee01d468881cc85ef3e0c9778eb483df070c0428031084a07bc23c85b500ff502c14f899510f61fc463e822b00fe3dea0f7c1ef23b609141a880751aca07360938f7a83870214246803100ea1914349938d0386162c23c85b5084a502c4ca887b10f221f411387f12076233c8618c7d02c6073421d92b3048a07cc8f6828d07a20f1c3548f89159a45d20e6c6450d264ad47568e9908d60abc89241c3810a070c0e6425d884a19147568eb908d61b341b0887b192e3a620e1c1c3271a))))) (q (q (q (ReplayFast.packedGroup 6 0x3eb40188d292746009407d814f02b23cf41e380c124260c647d78481010a07cc1468245049a37043fe885f07d24d542fa84c5244e19740a5835f022a03aa042c04b242a0c6c0c7808481f7004c012802104661a4c7248fad1a52002c7d193a30c8a49748cd87f50bea418434e865d1f661cb43a8873f14d63ebc27e84d70d8e183c2f9801d25a5024e1778021802639247d680031bb600c47c6816300423dfc117808f0fee1fbc3f988312076233c07d8f99034a09a47d9868f01263ac409f92b28127004c72480031bb600c47bf808f0fee20c40058fa31f1a08bc0d282691f661a3c101846b091a34a49d18645116608e432f82af01263cf207dc0131f5a39247c681630006376c0188021011e1fcc46780fb1d62041e6ed81a508464aca07dc0131f5a39247c681630006376c0108f7f0062023c3f988cf0fee20c411781a5084609a4012918300de3ecc2fa80070d1e39247c681631bb600c404787ef206e08e49c7922722ae3cf2010c69300263eb47248f8d02c6000c6ed803101f63ac404787ef2076041c7cc80030026376c0258d2900163e8c9d18127084e00840a1413f8006004c6ed804b1a52002c7d193a3082200840938142820f004c00180fb1bb63ac472480311f5a3e340b1808f0fe6233c211919d2566453c01287ef206e40ec3fb88271a46349ca3b931b20923ebc909946f1e7903ee009800b271a3e8a071cb7316ea0ca45bb407f88de0dd42a3854906a201fa069c003271a080c23783750a8e15241a880fb01a6521403f40d3a71a038c044836f00263e34619846f01a6095c844823917ca2fa43448ac881f7343403f40f782f650e2069c089091a2c1c8f681a901dd02b6031915c8153120447f4093862608e48448be48057109c010402788d6196c52f83ee804311ac2468645256a022c15791750cb60fcc1f7800f0dc61034307834e8027002c0108e4700063764690801308de01d421280271f2e00ac7be92ef1d5e02241ba80d106de15242a38fa7239e11e40ce91271f5604fc778402b884a391c0188d2100ea29ec01580931d5e49a434382771f55024e044836f03f5009e0058003004237642128e470062004c32283e30872009c7be820303ee4bbc3458bf5138a3abc347836f092a3eac7d385b917ae11e4a208bef10f60e340a7837d10be089ca4040279c8e29ec015816d04923aba010c0131866008471780031b4210940138e4104060d0c0498e45015a385405488e30d1e0dbc72880f71c9902b664f846f00ea0dd42a4854700fd024e720868b084a191401a8bd91c2a02241b78e4d08f2208482288810bea20c40498e4310ee089c0834093833a071c7284027800600846d08425193e004c03a938d1c2a11ec0258027207621e40358e4502ee393413b820480d700d41114027800600846d0807500264e3470a804b0d2630cc717914b258a3934011c24500d500860098c33000619140108dc70046374c3458093004e375c0698daf015a32846ef40ad8a7e064448a8db71392104412380ac81a7024c63d846f00ea02241ba836f0a92151c6ef91cf033a43046f18db70b7200dc267409388f211ec6ef83e11b5d009e20f80390d160e348228227045e17d443b8dd4804730cc0018dc718f601d453d938d1baa36bc0ab80231bae05dca3c8ddf264a024a011c00300ea4e346d78c331b8e29ec6ea81570d26107c92e919b0fde17d457b80231bbd00860098c33091a01d400186450042080c01380d301f61a140a3814d05ee0dbc47181f725d607320a6c227084a01d423c849d10f621e43f8903b2186053c0a6829d10ee069c0fb92ef11c62d947568cbb0ca1069e79a92f11d51053611781571e69051e212803100ea49a455e8cbb08f207fc75a40fb891a11bc03a8645256a02a47548f7b01f6089c61d865f041e17ec48881c281f710940188075034e49a2069c425006230cc237807501120d441ba836f0a92151c06986850d1e03ec11381470eaa28b42b8414780ea31c444e81e9239e16e423c90c12882098c0a640fb884a00c403a807f01f5034e23783750a8e1524044836f06a201d406991cf1ef608ac07d40d388de191406940fb9ef63e743459486804f000c0098021040610946198645004e03ec342868f038a089c0f78755028e255c75c887b0e664ee475a41ef845a0a720e2c425006205b455e8ea908f207dc75a88e306dd03ee212846f1b360a740548f351d52055c0b69121233502a60fb84a2804f1094018846f00ea1914044806306a20dd41b7854701521a14347802701f6089c43b85f50582411443284790ff250647c140fb884a00c455e84791b223e0a013c36f084a00c4619848d08de01d432281c5044e22740f484790e6616e4822920f10f651042fa84c512ae053c1318b43029a183c2f992d301f6009a0f4cf83045e3e420e2c425006228ec55e87f708f220c47c1809b1f2209a47de40a981120dbc1a8848d08de19146cd80a90bea0b0443287f925ca089c33082a30c1e2d0a010c48d08de01d4322869314f64ad40e281e9044e30ec61791250e9e1cf494a81770bf6473c0e18c1509b2008400886770986101c18193b683d312343228693256a01d49c68a3b0fde1fc481d887b03d205dc0f7843b048a19f430781c3002247320f7c42500ea3ad439982771d7107a60e28075271a1a4c6198ead1e72) (ReplayFast.packedGroup 6 0x3ae46c28fa0809b3aac6c28f88804f3de475480c71e69008e99a80088027021c02291cf06e100260018013004636bc6ee8ddf0b6a3754003808708e6465c29b80271ba61a2c9b2887b10f222540808dc70012515c0268db7063a375a004d36510f240ec440883110f6209423c8227048e23fc1398009043a0cb41978298804f37742398235232a30bc0a7872d05a6224c57b81691b8d008e009800300ea001c6ef80550006377400381231ba61a2c9b2887b10be375c20f9139105e36da009c023000e41cc0038023008a01d40018227046a004c7c093eb1f6a1a2c23c80271d66012c9cc4013800e08d403880030406089c0118425235a004c345808f26ca127423d8eb4811f07dc440883104e2091c162809680e3001c03a802300ab0114013c92f0159004e7bc8f831dd6058494e84c50025008e212800708e6000c32280e500e2008c7cd8f8f1f024fac7da80350d1611e44109045110217d4418865f04521a3c1348fb8804701c400380e5084a021c23991970a6e008ca2b80c0804701c4001800701ca080c0438473232e14dc03a802700aa07dc0118f8904522d6a011c007084a01d42398035011e16d42dd8f911dee3ef406d80231e81023e3458645135a33342fa84cd0cbe3bb4347822904c23bea02acf7b1f0616d405c402780c6001c0438473232e12343228043004e0152038c003000e039411380711f363e049f58fb5006a03c434584791d6604444104071811e001c0728425010e11cc8cb853700e203060608035018616d4a0580b910f603c442f82a681873e0c0788eb481833bbc7bd8ead006603c205ccf79020e3baa038c08f000e089c072808708e6465c246804302f203041c58071257a02e42da85bb1f7902e610784250a6e1284440887901f620c481d80b9012e11ec02580c311fe3dea061c425094221e481d804b258a11ec44183d7006a47d410b87da818305e42398043044e1094043919700ea191406080c30d0a1a3c07d93650d9a3ef207dc42510f6220443c887d10be20c481d88cf012e012c54583b92589025e7548eab01f63ae2047c35100c6001c0438473232e123403a8645125e02b481f838b012e27ec7f5826516ae19b446b840f011e141c315410782c21d6207dc1f704d103960438473232e08d48ca912502d20e2a027c4730c8a021c248835b07d61a4c11a92b5009d034e1898b6080ff1a3c03f40c79f0e056c17540c3891a4ad40b48043018204848c590c9069e0b3c3078184811f018c04740ad86a2018c0438473232e1234417903f01660b44063408f91ae143420740238d1e19144598007010e11cc8cb835100c6123496b865f0e860d3c2f5936125a619e433e85130f5e008a013c16f004d02160d687770b55013e10c804e80ff123432292b5010e11cc8cb854d07d604c43b786790866183c12c86c707361d0c3e486db16ad01c61b282650aae030c3a184b921d1013e32f8a9f196d01360b485ae804f0d44031848d004e0d3c9b092d30a2a141c86740278aaa154406180432316116c8e48ce4804b24bc003402380c64d8412a92d30a0e145428082fd05c60af418640218aae12e41c58013884e4772003c0030016004c7d18e491bb600c40038c330042008c758804b004a01340138f7f04560252026c7ef20764ee40a140258006004c6ed80231d62012c0108e491efe002c7d1800718663cf40188f8d173608bc3f7903b028606fc1b74023802639240058fa3000e30cc0118025004f098c0678ef2804b001c009800b1f464e8c012807f1f310096011800708de0dd429b8013000600840058fa3034a39246ed8f7f18663cf432284231b3628bc342818f1a3a2c1a011c013000600840058fa3000e06947248ddb1efe30cc79e80311f1a2e6c0ab822f0fee034c4188f9904d2108c15a8fb28043004c0058fa3000e30cc79e8e490006376c01893a30d264e3453d8eb11f1a51dc0258157012a1fbc81d91550046050a003c01300163e8c7248fad004a3e64003815f235a3bca003c0030026376c0038eb1009602140058fa3004a3e6410181a51c9200840188d292746023c5a687ef2076049c0b58142800f000c042801300163e8c0128f991efe39247d6848d1bb64e8c00381591e7a02b401586851a39001e00180850026002c7d18f7f1c92376c00386851a59001e0098e490006376c0428f7f1f5a00c404787f520c200947cc846b06ea14dc0058fa3034a0084193848d1a52348c69393a30c8a00ac79e800708224d84984802709f6473c391867f1a3a06cc1ee40078062023c3f988cf0fde40dc3fb8831145201c40f28007009e063c09d8b07071e091468e822b0d12421413640258026000c04280251d62376c7248f7f0062454c08340258026000c6ed808500423eb40058fa30846009402680131c92000c6ed80851efe108c012800b1f4600847d6848d02b23cf48ab80ad048a08ac4ef91830d1217d40f68fb2809b39246ed8f7f0846453c10181a51a46349c92e87f70fe620c44678a2917fe013402780fb1e7a07940c78b07048a08ac072826c81f705c45a640858042004c7d68e490006376c0058fa3091a34a49d18645046602147cc846b224a0c4461782af01f63ac40258127029103ee349848d04a60a8458391ed01270eac91d40858006004c6ed84230026024c75880031bb6008411986931c92)) (q (ReplayFast.packedGroup 6 0x14cc25b8096827b00147cb413b883e2eaa085cfb10216048e0028fa882170c840858045239a048a093c203257e2fea091cfb100021a2c21381232806384a091c5e504064afc5fd85b51f6d042e08590771f621a2c09d410b82463ec46c38001021639fc34585b51d0a10a40208129221e17945e481271f2642c471681610666131406a9363278630d2093ce850bca32bc1e581268217042c7db412780ba407c15684fb024d042e34585390b6a11e424f936710f621e43f88873274e3e4c03481291f7e17941e58c4117921f8408582f10b3242ac42b924c826317947df41239f6204f40988fb1024604f4000868b1f2611e424f887b11021fc4418813f1cfe38341178a3a827f018c2478f93274e36a40fb8bbb2371048e09e8fb1024604c634581310bca2eca09dc203257e2db2098ce851c264bbc76b41239f621a2c7d8800108f204f424f887910e62204418887b104a361c213812300023ec423c813a82474c242778351064e14e40988c650b2a09143b1813f04563a1409185e522c104fe1cb82732752492c42889670ece1c548b5413d9f62000423c85b5027739fc70680310d1610946ac413584062db2098d30913de2c1a093c73b04f1048e984936109f61cea08bc6b50c0100067c180011f5e1a2c09840019f5e001409180011f5e3a047ff868b024d00067d7800128ce045a000c0411f5e00148088e8111921a2c76a910f03e608ac1238271236a20b400091808263080c5b6809b1bbd049e10a841f00724de476a4123a8ce404208bc0051f4d04562eb8188822308b409a410f883e311a005c85b0015004e009908901160d6a086c5cb1ad1038e27c80c6815b02b407182631e35041e227834c820b116408b40c78926031a072c2d701c904062378d9a81f7107449140e585be092a071c0ad02b2098c77040d181a2058c0ad8e3681a71acc35d875a81a3398c7aa81591fc9031e0d590d48187173488e40c182ae057477040b99cae09f47e740ad9cde389c0aa8e36815702ac7bc822b1cc502ae114822d1cad025e0828502812312340338075881201d2047ca970f021e4c609407f95f6512c25d87a1178101d603291e105c501c65bb923116fd002e00580e280d7445c08786471741013e207850d0819013654b8c0717f900be1d580ee80573e1c1148f94804f139407540258df6269a010d44b222d002e005833125f9002e5c5833d172500265c68b91065e0d045c5400788f20a7a001c00900163e8c0038021010e11cc8cb85490c8a33dc00191f7046e062c3aa8877004a0c9401282cd073242e41c1402587020dfc17c90b88047091c017400380123e3400180070042008c0d282030c8a33dc0438473232e0b6c79e831303022f2c0a9882f1de5008e12d8d170045008600180091bb600844798006804300240108003034a080c003808708e6465c0128f3d1f1a0b6c06940258012001c0438473232e15447d780251d62120402580211efe3eb49d18f8d00060694114824723e61a1401580271f32108c1ce402f8096120495987fb0155009e0038473273d008600383b3000e096c68b808708e6123411a8c2f06ca44948cb804f00422d740034009804e001c043800906de000c00586451bb23e9c2128479009a08dc64992d1031629ec43b85af041e00bc2fa90451f2d0136013800b000e021c004836f1f4e11e40018dd9084a348403a92191efa07dc0268eaf009601c479d92f1032201ac90a8f970066061c77840718302152c6828aaf1de23eac01985b91d7e4c2a026c00b004e000c6ec80070012109490c8f7d03ee080c7c58d2100ea11cc068837505ba3cec16d83130329009e00388f30c8a000c0038009010e33dc03a802300e20dbc0138ddf1b8e374c6ea8daf045204f2013c007010e19140048cf7000601d40118071091a0b84101836f084a01fc0fb868b004e024423c804d1e723ab496f92f0809b10940fb868b012211e4410804d0452023a048cf9d07f63ad203fc0751ef23e0c7548f3508f2069c025831300d62f6c7bd80bb030e3baa038c0070012191467b808708e6465c00182db00e2371c6ea8313105e060402a8db680e3001c0438473232e19140048cf705b6000c03a802304060dbc03881f700fe0244a4193bf16c1024623c80870c8a33dc03a802308e6465c16d80710d16018c2468821110220c44fd8e2321f901fe7c8810d16c101c67bc8f35062620bc0c08eeb00ab054c5a74027800e520c0044023810e11cc8cb848d06de19143498235185e4ad461d8b430c1e3532004c00711e6002c0048fa500063764003842500463abc23d804b004e3df4345939c804f3e9403a8473046a013c6178fa70e5a14e42da940b10f6225490f9194804737642128f8b02463df4101809103ee1a2c13082c51f55004e394831e8013001c0048075009e000c01180131bba37546d78dd308e60dcc6e3807f0522378a009c023000e021c23991970012153403a804f07d612340018645004e34c47c093eb1d661a2c23d804b2736515c0098ef51f3600cc8974027884a008c003808708e6465c0048075009e14dc038802703ee021c23991970a6e01d40278425004e15341f5848d0c8a0b8403f8013009a08a402a402786e601d46888219004d01c6212808708e6465c1b98537091a01d4322822705c201fc01381f7024e0156212804d04c2) (q (ReplayFast.packedGroup 6 0x160128007006a10841eb8497000a000c76e938d217e35ec6bf818f201a01248fc901108f216d429c940b10f621e443e885f0376210443988cf07ce19042cb92e70996131c43880f5111e13da012c025092e010e0018eb6804b041c02a8007004a125c001842100863be428b8fba808700147d4803508f6108477c9099099a3d0c9078687094d00960218035092e000c210907b02f24dbc221929307ce1314091812101d20d24075801b017e1d84012862b0b66013c8498611031e300c0e44055800e108424b8003008a01ec0064045892e0262003c00701c100460c191be800f00446eb8011019600440038d17091a125c0018ddd084e473426d8c39194217640338409001e102c80f840d0a02183c86692a3238a04ac08d928528a60f0405b82930cd601fc7094011800e00440358007002201147cd902508e2021c9448181109203b479c8eef1f124efc02a40459a2e01148e6805c81db0b6c6c5909e80bb125c001805c80d704f473e81948023125c0018005002201ac9c68ff080d700440038005092e000c9c680ed2019004602c806b000e345c083805b27f6176424b8003091a109c61c909b239a019c204908b001e0044206901f0c1e433428091c5041a139c2c1812b02364a140e084590a6e06d4a29945b016e0a2c342866b044e01fc1d6830f172e4e42083c497022501ae003806b1c8903b685f800f016611a426d85d925fe264407684590c9647142bf40eda4b23b742348253092a022492a90830d061a5c083406b81da125c68b848d1c96000c8e6842718721764007806708121034845860f219a471410685830382046c94280b71fd219ac0358e50824b060c17941178b824c82067c5d9019e0492041d421010503fe2ac86cb27a1001e00380e1892e03760018f84819700146ec4007800e030a02eca7500b9030e6f080a1892e000a020c7270081004e18f87270025020e2a881b10e4a030a003c00700f74e3402dc005092e011e0018fa8800f0164023805b1a2e125c001800500f6020c05080071f510286212803108f626542da8fba800f179424b8003084a04bc0988fbb000e3be2041cd3d1a72020c7df407b892e000c002847b00f635ec6c08d7f0106404c34b83d1062a12d46a88f650db231f40a687ef281e2882041c425006211ec2dd86870d9a46ac95c80a080f7124404184270811016e24b800300f6393a023c05900f6125c68b800500b6125c0018e1b084a125c0018cc901063b54a05800710f63a543f880470242138c63e84c91d49020e2138067091a173427e848b010a183c08d81eb27dd01ee68b913314ea00142ac8fa900bb12342368087084e20a48ee8409022e1b9c87b8147084e4774414846d010e122c1f58cb480b7000c7634059892e05da020c72906b5007e00f8127030e01740c28003024500b64019454803f00b40209047024e061c2f2802d20ee10d40948041003e021c2368829027e020c83983eb07461dbc1e78ad8803f521421a81290bca37fc83b80411c662504a08801f00b601641e18a5503a606340d181a101c2025a016c003005a01ec10f8f7a80f7000c03d8005005a032c72f94671ef9032e065802d1ef5032e0938187005a1a1403d80dd01963de497184c50072107c907847b1d51032e0938685045a00e420f80ca81bb049c342802d00f600e4046841f1d5249a4961847b1b2621ec907914f0fe21314775925f08b9032e9348ea880f73dfc016c177005a3c3c0c4807b0133000c727407b830a00e40168f0f024e1a140018243083e49a475b402d8006032c0a5892f00ae00f40438127025201ec0c3813b0bca02cc8a48665047608048c780990e0e05e44ec8a8303aa00b407f80dd0a5d052e0659467029604f40c2414b830a065409380cb007a0614342816b08e6335497b8c1b029600ec266841f254e05c20b5c0cb02d6049c0c2868515d60c8c0028f1e8197032c093819d249e19b4128419d830a04f40c480cb819605de0018f9e8197032c089c0031f6d032e00180cb02ee06140938e1b0d0a11ec1918e2c819706140bb80cb02250176a42805c832b00147d24177800600fc8238185024e1a145758177000a39ca0c4c003042905ae0938187027605aa041c07d0106016c100418780061a820c2c0031f61017602e842f203e1bec28080670786179427d848d081a0ab4094873b016e1c1c1008082824f000c093913b02463ec2093c1271f0905de20f8d5c824f3e7c7d88123085e049a0b8ceb31d32148c744416fa4ca3f22076c0051c8d007e08e803f086a138c185838719ea007c076416d878a0efc171416b807a05e4882415d82d6073a0a6c459021b043454d40278566009a0a5c0051de105262da8539082631ba000c0011f09051e9148aa2828705e408e8b52827f0c8401e80870bca04a4857843519f6504402d9147012d04ee0bf82c68263109c0bd91cb008e0484271914d08860fd429a801b219a1032087c12102f6074a085c41d24c500060858f9f042a3adc7d880011b0a3782000cfb10002043c7df868b1e1e11e420f8e4f00720e3490792211839043e0858001021e3fec8018ff70bca16d4104410f8216043c15c901502623614706413188f600148069467173e39fa093c68b0275043e0008fb1021e16d43458131024d043e0008fb1024610bc2da8fbf0bca1a2c08740978a6a) (ReplayFast.packedGroup 6 0x8c09b80190006119424380ed0c8a178c82d81050906104407d8f07024e3c7207dc411006a04ec77540c18006119424380ed0c8a04d408080fb03ee46dc03c80c11e1903ee76d8f011ef2055c07d4077804604dc01a80190006119424380ed0c8a178c057905b020a120c7108e2708220112011c13702d600d400c800308ca121c07681170bc6416c08284830822453c03b8fcf03ee008c80540778006121c076864522f2065c42e807701f5045e0018465090e03b43228135288a4d4408b8263082249748db87ef206e2a9c0fb814682d704dc01a804b0032000c232848701da178c057810520b6120c208816b0327064c72b82c91cdd064e01a8003090e03b432291790fce217489c8add1cb505ae0018465090e191409a81931ce2395c71b848102d5064e001848701da19148bc87e70325065e001848701da19140d84137826e00640cb800308ca121c076864503be178c0828483082236f40ced1bb22f2089c42e83790211065e00c8003090e03b40ef80af1b3d05c621b9350826f006409b815101da000c243846503be178c241810520b610448a782891c0105468368002826f0064001848701da49440018465090e03b432281df0bc602bc24181051b4e369420882ec822f000c232848701da19149a881350822098c8bc915e803300647cf40e180a61f9a057c46727ad014e248817100a611640d340a7883a065a022d40115b9006677c80af016e045c2e88487006a012c0518423008a46a48a780191fb207dc03791b70fce098c0a89099034a403200cc0a3008a46a421180190376029c0a88c191fa501162118035008a03840ce85d1027a00d409b913910ca1fb495981f71f0904de2e8813d006a3f6410d900c81c300d421180450ba2121c73f84cd2272445442e885f1cbe219c9c0869901c24ecc73940458ba2121c2a28019154e28c409b905d290a011209bce731cbe4b8409b40af9df202dc08b80a3036602bc0da8d951b3246a42118fdb229e07dc80d91b7035a098a0dad035006a028c8d48423229e06d40ddc0a32352178c23181bb03ee44548db84c5244a098a0ddcd251abe06b47a941b3890e00d423381b30bc6067425590110d3211fc7ed8add142a1f9a0dac13b1fb106ce23384870bc612ac34c819d0846120401a8069040606cc0fb8b67256648542c787e71f52219c94041b388ce121c2f184ab0d323e12057c0351d02108c057813b1cbd02be24084230bc632b4657848700962a9c34c8e7f276612ac29c91391ce6112442e903b10ce4a0469d86090cfa0c0c122824d023602bc0c7858f0396053c3ac414d8922105c0a641a1885613f40d04011898a00420d8cd4107a906b62ea8463090e022c6419225026a0d941a541718b92121c9a9841100a501162e68471030201141748170834f10448bc41a5a8ca3dc2029c5c9090e2cec223844900a5068e383853480a7014c23f903b10ce478c821818f048a101208bcde103be02da00cc42b267600642319445022e15141ae41a189163a7c8a2419d88ce44b20cac6bb0e324d2a0c6c0d32695062648c82d901dd06160b380ea82f3362c16d835a82e3021c238836281ef091c8aa4065801e006c07b80648223063c088416b83ee4dc20a6d35308b23502070c44908fe03840a5d1771a7505262318362828f3d2c780917b1fa1050e0bd926a805b1a54243876f0b9e00b209fd419009607dc8b3413d8d3212fa09dc1f7004504a61608227025104d6045854b06b504c6001846501da191408483770cb504be001848701da19140de41298bea0422093c1f700f1026e04d8dec805b07748d0845910da00b42d6412388660b8a00bc485002d015603480548223055c08840e38a9a038a089c0d71915039616780e4821b1a7c0014109a0ae000a083c0d706e90416155800281f3035c1b940f5a40a000a078d041000503b6348800281a3156406840e9888e1292070c7fd10d233c206bc465000503362438002802f170c14d80171411001600281a4819700147c640c3800a39e205fc0050b7d02e60028e08816f00147d840a1800a401a03fc005203101ee0028fd680d700147e3405b800a3fda02ccf6b000b0284002849700f6087c02c948f00b2001402d807f1c9d016e02c8e4f00b6001405b807b083e04a43438fbf0bca2b54127806b031e05a4173406b800a00f40a18179285e506c035405b800a519c05b805b00f6107c094803d1f26125c1d38fa908f602e477c814302f201ac12781fd1f7e035c2dd80f91e8502e6002849700b60e9c23d807b02c2423c06d81490b663d0c90b8fba816f00147878fb680ff00f49b7407b80b63e7a035c005023a3cac58585190036047c864405b800a44ec02d405d8d02007a02cc497003e0012003c00f1485001602d80c3000a001c12d80cd000a016202ac25b03ee04d2002c0c3006a001407880a1000a125c12d841a809f000c6f04005800a0382012c0b9263500160028025261a0152012c005004a486475b8025000a48640278025000a001c03582311092176402e8f931e860adc7dd405d830211c4210803525260f9c262858120f6212402e902f0212287c0e9828704f60412035c00521fa009202eced903223bda027c005004a345c90c9289008b11c40c089af21e61b8c2e38545010e12441b18a31021a005a012c007008a125c21080030019)))) (q (q (ReplayFast.packedGroup 6 0x6604481e6801b0034a1d802c801b007c006802b00450036006801f091a00cc00c80a3004610ac2f18105006e01940258031004a3ffc7fd84a5090205042238f6121ae014c0c78f9302c64a7a011c177001b007c011802b003e008c01980a3000600348ec80b8804700cc00f8019005a10b421585e3020a169403280670046012c01c8045028205647ed8423183101167a984230089008e051842b0bc604142d2803720363dc497887ff119e008a033c42b0bc61694082812102ce014c967932f098a30b2032c019005a007c21585e3020a10b46f040538bc60484469848d0856059c029840901221694033842d00ca0f1415880eb040603f41864053a90a03a4161400d8846003409f807a804b03b47cf401f804a03b47cf802501da00cc00f806d0d32077c029406d803e009407680a0803f009400f803301da1a6405b4045827e373a00fc02501da00cc0519129003e02b2012c025018201dc0018487006600640228df30062178c82d81051f8a10440fb92b30fd21fc403c80f900da3d6c5fc8fec80f300c42f1905b1f8a07dc95987e72076012c0548fee808b01dc00184870c8a00cc06080250bc6416c08284111bae01e40fb8f7a804b02ac06080770006121c01980190bc6416c0828411004a03e40368fa51efa376479d81f72415009603b80030bc60414208848720b6006409080ab0066029406080a3019e011404580251f4a03440b18f8a81a330646ec408b80061194322874b0226078c32d4045820a1044001848720b60294046801901aa0094070808b01a2011460c8e028117000c24384650c8a022c469818901de063432d40458006121c232864524ba50cc8cd87ef0fea13142fa90610cb61cb40ca8045142e0612070ce011fca403c1178689165d00960468fd11a9e3f3c0128de681ab04bc06282850211031600184650c8a04bc084865b026235aa055c077015600ca060c07703be000a055c6450006121c20a819c80ef03047f88077006603040558a571bf501de03b8fcd018301dc01980ab00a602de8b28f84806f178c26f806d08c605cc01b84e8815b31b403d813f0171014e0298e05027e3f4a055c077014f077c00f40778066028c03b8f97014e02ac2f1848709561124256841100320484a3680a3006601dc7f18dd7295a28ea055c0a3006601dc0bb40a7814600cc03b81df00b501de006841127ca45ba029c4231c090116a388a6b1ecd00ce01680330056006401680330bc6077c9b68487008a03b482d810508220cdc03b8da1006a4acc3f380531c8d01de016801926da3912036c17d09be0a6a019c02d00324db47228033005a077c00c936d066e178c24380450c8a03b42328105090610446d0803525661f9c6a08e46808b00b400c936d1c9d00de0bd85e302421b1426f820b1fce045415485470a5e14d4081842b0a0500ce01685e303be00649b684870242096c553869920b6345c9d9946d0956076422492b51cda3a0473f8da91ce63e4c0198e3f02ce234c01b40338a7212040ad8313032204e440b881910d62004019403789d6031408f8725024500ce0a592c6805b000c05b402b8b9212440d04023806a296c7ec401980da00dc01180190006119424380ed0c8a172459d8483082200cc11280ad0032000c03682250066172423280ed1676104424180f9006e008c131802b00ee30647e2402b80660064001846501da01b42e484831676104407c8225008a023401b80230c8a4ee40158fc501563f7c2f780f70fdd00ae0a4848725c200b403c87ef03e617bc0ed802a80670064001806d0b9211940768b3b0822120c112905d006501b601b80230032000c232848701da19142f180af20b604142418411006601b405380ad9dfe049c78840a7806e008c00c800308ca121c3229035008a04d403b8fed1f8a057c60c4077806e008c00c8003090e03b4322807922f207dc3f7816e80db006400180ed090e02bc2f1905b08ca120c0828411006600dc01186451f96049c7f74045806e008c00c8003090e03b43228f5b024e3d22019c03700460064001848701da19147128e551cce00cc0224037803201b407c858b0046000c232848701da19142e48b3b0906104421b8df31b76372c8bc87ef044a41746f28da3006e49945cd82111bed01b60118019000601b40ef8dba80db008c00c800308ca121c076864500da077c2f18105090610446f9807722f205d46fb4077826a51140b88dcb04c637cc22a8df880db008c00c8003090e03b40ef80af1b45008e00c8137004601b407c800308ca121c07686450b922cec241841100ee023411280c1014e35040568c191e01029e3f7885d025228ea03bc0030b9211940768483006a089482e8e211c4e038456e406d8032008c09b807701f2098c92e87f3119e1914001848701da1fbc6a08035009611942e48b3b090610448a791b7233650cc03685f5098a035432d872d044a029c0fb8fce814f000c23280ed167610442e4848301f24ee497681651f2a4ca47b340778032008c09b804b0006119407685c91676120c208822520ba064c00180ed20ba08942e484651676104424180f9006a19142a28149277201dc0538e370156398c0fb824702a64acc8aa87e6814f000c2e48035090e029a03bc0030b9211940768b3b0822120c01a804b1cae053401687e71f0e153c037402380ee) (ReplayFast.packedGroup 6 0x16a010c44b0132023402e839e801300841548008800f001c60e401f803e00aa00cc0370031004e009802a8137001c04d410da92a00aa084c68d0055041e0dc802a820b001c53040af800e02ba025c007009501ee003807a814f001c0534103806e05e2080c125005503fe00380fe812f00dc04b4001800e0002029c00700a503ee642802a81f3305c01540f7800e090a079c28f005503be1db802a81d70d5401540e9a87e00aa072c0071ef1038e0038f8681bf345401540dda07e00aa06cc8d70055035e2cf802a81a700ac003821481a30d4401540cf990200aa063d24f0055031692c802a8183298c01540b3816600aa05fc9fb00550186030802a817b125401540bb800e3d2a05cc0071cbd02de0038fd8816b001c0c3406b800e01aa058c0071abd02b60038f528157001c1e940a9800e08fa052c0070475028e0038fd080af015c0154095800e080a048c0071f05023600380dc8113001c7754087816a00aa042c0b1005501e6818802a80ef067c0154075835200aa039c0071cad01b6247802a80cf1224015406380c600aa032c007019a0a0a02fc02b00c20784818404f800e03da017c037005600bc07580b4807700ac3369030807308f4003c02b005a043400340299f2600a40b081531ee1006e054802a800f00ac12d8d170d32094c15f90bf207e006c00783cd00760c1c9d0846108ce001c0a18240800f00ac85f805f04b6345c1298699057e40fc92c938d154e001424480e5011a112401c804f0c261b0435d80e90a061de42f38006809f00ac129867e80872e3c0154041925e00aa01dc02b04a603ea01cc02b04a61a6433e4017805608b400b4037811200aa019c0c501a500ae03680d50085008e213861100ea046c0d1401f833e057200cc0410649004e00981af074202d200bc039012a08843fb87ef048a209c81b8111016900466f080d5009d00160028011019a01dc00b801901da007c23280230952019a00bc005002e028a008c017000a02ac0028037005601dc90980330032004484c80ad014a01cc07e80b680570064233802a806f001403c8005003200cc0568037084601ca01bc0050066004400c803726da01dc0ac803b098a01cc0909173026602da01dc0ad26da50cc03b4037806600642e88011000a02b405284cd0076055405d803700ee4df4208913901b6204c4318f93031e201c0bf8f5901b100de00c8005002200cc05680a522e201ca019d2a10031007e0ef8018802f005c00c8225000a01ca00bc0190ba2001400b813d00ed005e00c848519a2001400c822523520242008c019002e118c45a8010802f004400b85d301e9005e00280ce8023001401b80050a8a171c008808700ee033492984710302161487e801926fa005c1b68520802300140198019002202ac077801f01590046002803300ca00642318689003e02b4008807383be0342008c22b163e108c1d88c7700223e4a019c5c701e900660028042800f046c4ea4005800e001406680c0800b001c17a801923f24624001807b047a061c0028203015e2fa44af8f868033001c90691f90356162c03985d3000600640424007800e000c05e4007806615442238007241a003c00d91f9035617445c4928b246a03d4826948519b61454283903f03a2031c1e28b1a81073dc40fb915504fd00ce003920d001e006c0d58cd7017202fc2e888d10066020c006903f0256031e0e581d11b1a0f1458b40bf820e02f68fc8100817317340d584930b5214242838cd7241a018405e805f0172041c8fc821529520b8c03181ab20de234406f40b98356234495b4007a3f202241b780f9042a001c0bb407b80f6030a042c23d048602e2003c0850356173482680e3011215145438469017e0da400340c1a3f20a0a05fc4930112151426d8c6709ce1b8497f4085801a4e8a00cc05f001e006c00181ab0b9a4134249812b010a361c00c40858b9a1ddc0428c4d0a2a36fa05cc05d000a080c5ef8be7178a03cc05780bf1146259c40f876b017203045f5838f025a2f941c2895a815f1dec029818717d102a624480ae811b12249eb408b88ce32a2011d17301150036a42808d090a17242558d1708ca003416b82cb28e6096c10386b708ca1b0ca42808d004617fc22393350c2652145d8861f0a26031a046c0a904b6121ca4286c305ae0234006864501ae12a415d408d8152077c2f18103290a2e2406b93b3011a35f4a4e91511919040e24394850206178c5c480af01ae32b2081c487290a02bc03b40a98d860b5ca528d0d1a4a02a4129924f0c263434a528d250152094ca4286bf05aa420c33d8449116a1de2080c21502ed03f620b914e81f71a6414940f989122c4a07bcd170156060c2ee8489016649646af828e81df44a48d480b7287a0342075c3a901dd033600180cd01da02ba043c087011201da074c6c126810386076922a81ab178c07a407b845601ea006c00d198d03460068db2819f003476840c1801a066205cc00d033502de0068ec6815b003476240ab801a3af2054c00d197d02960068e94814700347544091801a3ab2045c00d1b5d01e60068ea480ef003470a406d801a3ada033c00d1d5d01960068ed680bb017402140538006012e344807a808b2dbc1338b7c808700340214037801a3aca019c48908ce12aa015c169250e12c2011c46108622cea00fc4311949)) (q (ReplayFast.packedGroup 6 0x3400783c500610016004877b003600140908007002205ec01389270bc6004c00540118012000c3bd801b00ce03bc2f18005000e02ac5498305001700d4047804c8013001400d85e300061dec0878008800f017400840058006006c3bd85e3000e0014004c02b001e0092002c001000e006c00a85e3000a000ca1d80670ef6002c00f8653001200a41bb801716b21e3c5aa40178002006c00685e303a6073c03a8bcf0dea046c0308079048a14ac2568685025600540108057002e008a004c01b000e178c001800b000a019c3bd8025005e119401c40078002006c00a80570bc6000ca1d8007003a0d6400580190ca60022018c6f701b90076001877b0036019c07785e301562a4c0158305001e2ed402b85e3006a023a007c00500ce00bc23284670151001e000801b00ce03bc1d780150042015c2f18005000650ec3bd814f06d606dc0e080ab152600ac0608085010e0c14007801d0092091404b841100623fe47f6847d006a1a241378081105639ac4338467021600bc00394a1009900c6000801b0bc6001403381b70ef603bc001836b01560c14043802b152600540108057006216dc7c88731006a1a2454b8671181d00c6000801b0bc6001403381b703821dec077800306d602ac18280c105a200ac54980150042015ca1d80310a5e0e546c18bb480631dec28186bd1b0607dc026402b80020d1c3b08465295d00a69e38093010d00960128ba517461e045ce4025804a2f0c3cd8bb8804b1e0c3c78bb6801708dc005401180b600fc00840238002006c00a800d2876329c06e40038002006c006943b00ce1dec00280150042000c5c086f7127600bc06280dd08ca48ec5bf8bf3078a0dec5bb82fb05fe1e5402240038ec6000c2f1801a803301dc0a280188037015c3bd8053016a014200cc0cf00ee113c0424017806241aa001cb7b17021e1c3c7878116fa2ddc14b8b7e80030544001801b005239f402b801702a201ac000805703ee012c01c80ae80030544012943b00fe0544012943b000a0004a4285d909b60064068842701b2008c03a80fa80330094a1d84db25c6032c01293fb003250ec02b801702a2030c05080590062039a012c02502a2000a012c025006e00a60a8802a804b0544801401ba8763e7a00cc1510015000e00180d28013004c01a8b4c800f30042c78be08007015c00a85dd01ea005c00a8c69082203a43428009000601ac51d87f70fe620c44678035000d005602b804b01aa015c01a842316ca10ac00a8009003249743f988cf009e3ea200ac0d500ae005402b8423006a2d9421585e316ce035400d900d00d60f2200dc4230ac601ac4a5401380260c1c59540198006015a00ac0090005001e1388a29048a012403c4003802e000c00380d51cfd001e07480ed195e118c06f80c500ce006407480ed00d600dc00680dd00c602a471f8e851f2600d418983b117ca0c0460f40038066005420b85e301ea001c00680f5195e037416880b3000605b4716801f00d100562f180f51ce5004e02f93da80170024069806502ed002600a800b020a0022005c467014a027a004c01508ce00140128067007622d40178f93002e40741d8876108ce41ec020802900ce004c035801b0bc61a14004800b00a900ee00a846720f601040148005004a005c7c9806b00763cc4773831303ae22d4799403b802a119c83d8041005200140128f9328763e7c21180db1eea0b9445a8f76804b119c01e809d014a00560128fb70086062c947800f007601e400a943b0c06175400684670cd217cc69f84d2804b178c0bf800d008e019c05980c5004a339c079402580ce4a3c0078085031e035c059800d08ce50ec00d80410bc603ac01280f3082231d2035c0f7044e01ac839802a80d703dc1139033007a005c233809f045205fc7c9406994ce38fa031c067018a02cc080400b848a06dc04340078152001c0598f93006a2d6c9ed82cd06020bec0058070809701a404a40118096004202ec4370021016e08e801080af029c008403d807a004201fc03f0021015604180b6804702f40114003820e000a028c055002d004e0098102809f2cdc00b404b80ae01f2023c08b000500d60fb8017802e0234019c0c7021a10ac33693e4802f023400b936d0069005e0238035011a019c01083e3000a005c23280ed0c8a03c407a88b5005e246428c8527269600cc0704017802e02e2023c017006a409402380b8802f005c01ac0350111005e04680d5011a178c090801700ee492200bc08d0042019c05680170162023468b8106802f03940ab8016808f41b40464035806a0014048403780ce176a01ac035011a178c07a80b7006e02342f180f501be012c02380b8809702342f180f5009d011e0728007023202b201bc035011a035405b808d009e041201ac021099a00d40348005006e028c20b805121ce21943f6809b00dd00de046804708ce010401b80bb0212055401080db14ce0b9407283cb01c500de0238041011a119c0108417006e0b9445a80e2808f0234010804701fa178c07a80b8808f00848b88072806f032407f8155019a02b2010c02128760232010c06b0bc603d47cf400380060084002804b008e00dc001805b00c601b403d805d002202344ef8245017d012e342804b0001016e04c8037800600ac23680212396011a010c02102ee000c069402b81a6) (q (ReplayFast.packedGroup 1 0xb4a1d80151f420004016943b002a03e47cf40038036000c000943b002a01ac066802104563912001c01b0ef6000c2f18009000e00141b6802a800f) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35317 : (runProg 6 (evenMask 217) (s35317,get4 s35317 0) p35317).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h38 h52 h54 h72 h80 h82 h85 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s35317 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3386,Z7762,(R u1 Z3 1)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4356,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1788,Z5402,Z1788,Z1788⟩,⟨(R (R Z2589 u82 82) u116 116),Z6850,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩⟩,⟨⟨Z191,Z3694,Z191,Z191⟩,⟨Z1236,Z4532,Z1236,Z1236⟩,⟨(R u37 Z1973 37),Z5993,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u119 Z2857 119),(R Z7028 u54 54),(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4016 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1425 91),Z4660,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2205 108),(R Z6282 u54 54),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R Z3075 u44 44),Z7229,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u80 Z712 80),Z4180,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1551,(R (R Z4812 u8 8) u72 72),Z1551,Z1551⟩,⟨Z2377,(R Z6592 u54 54),Z2377,Z2377⟩,⟨Z3267,(R (R Z7506 u18 18) u82 82),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3462,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4406,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1831,Z5450,Z1831,Z1831⟩,⟨(R u52 Z2654 52),Z6905,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨Z298,Z3756,Z298,Z298⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4564,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6054,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R Z2911 u116 116),Z7062,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4052,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1496,Z4692,Z1496,Z1496⟩,⟨(R u108 Z2264 108),(R (R Z6368 u18 18) u82 82),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3142 121),Z7264,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4226,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1590 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2418,(R (R Z6717 u18 18) u82 82),Z2418,Z2418⟩,⟨Z3283,(R (R Z7530 u18 18) u82 82),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4448,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5734,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6947 u18 18) u82 82),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u65 Z437 65),Z3864,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1365 27),Z4594,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u121 Z2109 121),Z6134,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2942 121),Z7128,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z647,Z4098,Z647,Z647⟩,⟨Z1513,Z4724,Z1513,Z1513⟩,⟨(R u37 Z2294 37),(R (R Z6398 u18 18) u82 82),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3194,(R (R Z7315 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u80 Z815 80),Z4270,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u80 Z1640 80),(R (R Z4902 u8 8) u72 72),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u108 Z2462 108),Z6759,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3306,Z7634,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1206,Z4494,Z1206,Z1206⟩,⟨(R u101 Z1932 101),Z5857,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2803,Z6982,Z2803,Z2803⟩⟩,⟨⟨Z498,(R (R Z3984 u8 8) u72 72),Z498,Z498⟩,⟨(R u91 Z1391 91),Z4626,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2157 108),Z6211,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2977 121),Z7179,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z690,Z4140,Z690,Z690⟩,⟨Z1535,(R (R Z4787 u8 8) u72 72),Z1535,Z1535⟩,⟨Z2341,Z6494,Z2341,Z2341⟩,⟨Z3210,(R Z7359 u54 54),Z3210,Z3210⟩⟩,⟨⟨(R u91 Z967 91),Z4308,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5207,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u108 Z2478 108),(R (R (R Z6803 u18 18) u54 54) u82 82),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3337,Z7691,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3432,Z7775,(R u1 Z10 1)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4366,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1812,Z5408,Z1812,Z1812⟩,⟨Z2594,(R Z6860 u54 54),Z2594,Z2594⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3713,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1245,Z4540,Z1245,Z1245⟩,⟨(R u101 Z1988 101),Z6009,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u52 Z2877 52),(R (R Z7039 u18 18) u82 82),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z565,(R (R Z4026 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1429 91),Z4668,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2252 108),Z6292,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3100 u116 116),(R Z7235 u54 54),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z716,Z4188,Z716,Z716⟩,⟨(R u27 Z1558 27),(R (R Z4823 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2381,(R Z6620 u54 54),Z2381,Z2381⟩,⟨Z3271,(R (R Z7512 u18 18) u82 82),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3539,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1097 21),Z4414,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1848,Z5463,Z1848,Z1848⟩,⟨(R u52 Z2658 52),Z6909,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3799,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1307,Z4572,Z1307,Z1307⟩,⟨(R Z2060 u72 72),Z6066,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u57 Z2924 57),(R (R Z7083 u18 18) u82 82),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4064,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1501,Z4700,Z1501,Z1501⟩,⟨(R u108 Z2268 108),(R (R Z6372 u18 18) u82 82),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3150 121),Z7271,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z758 80),Z4238,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1597 91),(R (R Z4863 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2430,(R Z6728 u54 54),Z2430,Z2430⟩,⟨Z3291,(R (R (R Z7536 u18 18) u54 54) u82 82),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z88,Z3602,Z88,Z88⟩,⟨(R Z1173 u55 55),Z4458,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u101 Z1892 101),Z5773,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2734 101),(R (R Z6951 u18 18) u82 82),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,⟨(R u27 Z1377 27),Z4602,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2124,(R Z6160 u54 54),Z2124,Z2124⟩,⟨Z2946,Z7146,Z2946,Z2946⟩⟩,⟨⟨Z668,Z4108,Z668,Z668⟩,⟨Z1518,Z4732,Z1518,Z1518⟩,⟨(R u101 Z2310 101),Z6450,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3198,Z7333,Z3198,Z3198⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4278,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1647,Z5038,Z1647,Z1647⟩,⟨(R u108 Z2466 108),Z6767,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3312,Z7646,Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z141,Z3644,Z141,Z141⟩,⟨Z1214,Z4504,Z1214,Z1214⟩,⟨(R u101 Z1936 101),Z5922,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u119 Z2836 119),Z6993,(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨Z507,(R (R Z3992 u8 8) u72 72),Z507,Z507⟩,⟨(R u27 Z1396 27),Z4636,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2161,Z6229,Z2161,Z2161⟩,⟨(R u121 Z2981 121),Z7187,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z699 80),Z4150,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1539,(R (R Z4793 u8 8) u72 72),Z1539,Z1539⟩,⟨(R Z2350 u38 38),Z6509,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3234,Z7372,Z3234,Z3234⟩⟩,⟨⟨(R u91 Z977 91),Z4320,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1735 u38 38),Z5323,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2493 57),Z6821,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3352,(R Z7702 u54 54),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3439,(R Z7788 u54 54),(R u65 Z20 65)⟩,⟨(R u21 Z1047 21),Z4382,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1818,Z5415,Z1818,Z1818⟩,⟨(R u119 Z2639 119),(R Z6875 u54 54),(R u119 Z2639 119),(R u119 Z2639 119)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3724,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1251 u72 72),Z4548,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u119 (R u101 Z1998 101) 119),Z6028,(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,⟨(R u119 Z2888 119),Z7047,(R u119 Z2888 119),(R u119 Z2888 119)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4034 u8 8) u72 72),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u21 Z1449 21),Z4676,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 Z2256 108),(R (R Z6356 u18 18) u82 82),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3112 57),Z7248,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z739,Z4202,Z739,Z739⟩,⟨(R u27 Z1566 27),(R (R Z4836 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2392,Z6670,Z2392,Z2392⟩,⟨Z3275,(R (R Z7517 u18 18) u82 82),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3550,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1135,Z4426,Z1135,Z1135⟩,⟨(R u108 Z1855 108),Z5547,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u52 Z2662 52),Z6920,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R Z348 u72 72),Z3840,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1345,Z4580,Z1345,Z1345⟩,⟨(R u57 Z2067 57),Z6098,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2931 121),(R (R Z7087 u18 18) u82 82),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z621,Z4080,Z621,Z621⟩,⟨Z1505,Z4708,Z1505,Z1505⟩,⟨(R u108 Z2273 108),(R (R Z6380 u18 18) u82 82),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3174,(R Z7284 u54 54),Z3174,Z3174⟩⟩,⟨⟨Z765,Z4250,Z765,Z765⟩,⟨Z1621,(R (R Z4874 u8 8) u72 72),Z1621,Z1621⟩,⟨Z2434,Z6736,Z2434,Z2434⟩,⟨Z3295,(R (R (R Z7543 u18 18) u54 54) u82 82),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u119 Z1183 119),Z4466,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u101 Z1896 101),Z5778,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2784,(R (R Z6958 u18 18) u82 82),Z2784,Z2784⟩⟩,⟨⟨Z471,Z3881,Z471,Z471⟩,⟨(R u91 Z1381 91),Z4610,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2141 u44 44),(R (R Z6178 u18 18) u82 82),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2951 57),(R Z7160 u54 54),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z676,Z4116,Z676,Z676⟩,⟨Z1522,(R (R Z4758 u8 8) u72 72),Z1522,Z1522⟩,⟨(R u101 Z2317 101),Z6461,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3202,Z7338,Z3202,Z3202⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4290,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u80 Z1652 80),Z5145,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2470 80),Z6778,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3316,Z7655,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3663,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1224 u8 8),Z4514,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1940 101),Z5962,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u119 Z2841 119),Z7004,(R u119 Z2841 119),(R u119 Z2841 119)⟩⟩,⟨⟨Z511,(R (R Z4000 u8 8) u72 72),Z511,Z511⟩,⟨(R u27 Z1400 27),Z4644,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2181,(R (R Z6238 u18 18) u82 82),Z2181,Z2181⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7206 u18 18) u82 82),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z703,Z4162,Z703,Z703⟩,⟨Z1543,(R (R Z4797 u8 8) u72 72),Z1543,Z1543⟩,⟨(R Z2355 u38 38),Z6568,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u119 Z3246 119),(R Z7385 u54 54),(R u119 Z3246 119),(R u119 Z3246 119)⟩⟩,⟨⟨Z985,Z4334,Z985,Z985⟩,⟨Z1760,Z5376,Z1760,Z1760⟩,⟨(R u121 Z2532 121),Z6829,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3373,(R Z7738 u54 54),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3446,(R Z7816 u54 54),(R u65 Z24 65)⟩,⟨(R u21 Z1057 21),Z4394,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u52 Z1824 52),Z5432,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2650 52),Z6893,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R Z294 u72 72),Z3749,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4556,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2032 u38 38),(R (R Z6045 u18 18) u82 82),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u119 Z2895 119),(R (R Z7054 u18 18) u82 82),(R u119 Z2895 119),(R u119 Z2895 119)⟩⟩,⟨⟨(R u80 Z596 80),(R (R Z4042 u8 8) u72 72),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1476,Z4684,Z1476,Z1476⟩,⟨(R u108 Z2260 108),(R (R Z6364 u18 18) u82 82),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3132 121),Z7257,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z746 u16 16),Z4216,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u91 Z1580 91),(R (R Z4848 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2406,(R Z6680 u54 54),Z2406,Z2406⟩,⟨Z3279,(R (R Z7523 u18 18) u82 82),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3569,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4438,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z1867 u116 116),Z5671,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 Z2666 52),Z6924,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z406,Z3859,Z406,Z406⟩,⟨Z1356,Z4587,Z1356,Z1356⟩,⟨(R u121 Z2096 121),(R (R Z6114 u18 18) u82 82),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2935 121),(R (R Z7094 u18 18) u82 82),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4088,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1509,Z4716,Z1509,Z1509⟩,⟨(R u37 Z2278 37),(R (R (R Z6389 u18 18) u54 54) u82 82),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3187,(R (R Z7310 u18 18) u82 82),Z3187,Z3187⟩⟩,⟨⟨(R u80 Z807 80),Z4258,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1630 u16 16),(R (R Z4888 u8 8) u72 72),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2443,Z6752,Z2443,Z2443⟩,⟨Z3301,(R (R Z7556 u18 18) u82 82),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1195 u85 85),Z4476,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1901 101),Z5784,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2797,Z6974,Z2797,Z2797⟩⟩,⟨⟨Z481,(R (R Z3976 u8 8) u72 72),Z481,Z481⟩,⟨(R u91 Z1387 91),Z4618,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2148,Z6197,Z2148,Z2148⟩,⟨(R u121 Z2973 121),(R (R Z7174 u18 18) u82 82),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z680,Z4128,Z680,Z680⟩,⟨Z1528,(R (R Z4767 u8 8) u72 72),Z1528,Z1528⟩,⟨Z2329,Z6473,Z2329,Z2329⟩,⟨Z3206,Z7348,Z3206,Z3206⟩⟩,⟨⟨(R u27 Z941 27),Z4298,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5175,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R (R Z6797 u18 18) u82 82),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3326,(R Z7675 u54 54),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z187,Z3689,Z187,Z187⟩,⟨Z1228,Z4522,Z1228,Z1228⟩,⟨(R u37 Z1960 37),(R (R Z5974 u18 18) u82 82),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u119 Z2853 119),(R Z7013 u54 54),(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4008 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),Z4652,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2197 108),Z6257,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7212 u18 18) u54 54) u82 82),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z708 80),Z4170,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1547,(R (R Z4803 u8 8) u72 72),Z1547,Z1547⟩,⟨Z2367,Z6582,Z2367,Z2367⟩,⟨Z3260,(R (R Z7501 u18 18) u82 82),Z3260,Z3260⟩⟩,⟨⟨(R u52 Z1009 52),Z4348,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1765,Z5386,Z1765,Z1765⟩,⟨(R u52 Z2555 52),Z6843,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3380,Z7754,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,(R Z7767 u54 54),(R u1 Z5 1)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4358,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1789,Z5403,Z1789,Z1789⟩,⟨(R (R Z2590 u82 82) u116 116),Z6851,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩⟩,⟨⟨(R Z192 u72 72),Z3696,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1238,Z4534,Z1238,Z1238⟩,⟨(R u101 Z1985 101),Z5997,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u119 Z2858 119),Z7030,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4020 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1426 91),Z4662,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2222,(R Z6284 u54 54),Z2222,Z2222⟩,⟨(R u108 Z3090 108),Z7230,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u80 Z713 80),Z4182,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1552,(R (R Z4814 u8 8) u72 72),Z1552,Z1552⟩,⟨Z2378,Z6605,Z2378,Z2378⟩,⟨Z3268,(R (R Z7507 u18 18) u82 82),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4408,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u52 Z1834 52),Z5452,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2655 52),Z6906,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z300,Z3758,Z300,Z300⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4566,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2054,Z6056,Z2054,Z2054⟩,⟨(R u57 Z2915 57),Z7063,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z605,Z4058,Z605,Z605⟩,⟨(R Z1498 u85 85),Z4694,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2265 108),(R (R Z6369 u18 18) u82 82),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3143 121),Z7266,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4228,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1591 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2424,Z6721,Z2424,Z2424⟩,⟨Z3284,(R (R Z7531 u18 18) u82 82),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3579,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1147 u82 82),Z4450,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1889 101),Z5760,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z6948 u18 18) u82 82),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u65 Z441 65),Z3866,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1367 27),Z4596,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2112,Z6146,Z2112,Z2112⟩,⟨(R u121 Z2943 121),Z7129,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z648,Z4100,Z648,Z648⟩,⟨Z1515,Z4726,Z1515,Z1515⟩,⟨(R u37 Z2296 37),(R (R Z6399 u18 18) u82 82),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3195,(R (R (R Z7317 u18 18) u54 54) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u80 Z816 80),Z4272,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u80 Z1642 80),(R (R Z4903 u8 8) u72 72),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2463,(R Z6761 u54 54),Z2463,Z2463⟩,⟨Z3307,(R Z7640 u54 54),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1208,Z4498,Z1208,Z1208⟩,⟨(R u101 Z1933 101),Z5863,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2804,Z6983,Z2804,Z2804⟩⟩,⟨⟨Z501,(R (R Z3986 u8 8) u72 72),Z501,Z501⟩,⟨(R u91 Z1393 91),Z4628,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2158 108),Z6214,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2978 121),Z7180,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z691,Z4142,Z691,Z691⟩,⟨Z1536,(R (R Z4788 u8 8) u72 72),Z1536,Z1536⟩,⟨Z2342,Z6497,Z2342,Z2342⟩,⟨Z3211,Z7361,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z970 91),Z4310,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1712,Z5276,Z1712,Z1712⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z6805 u18 18) u82 82),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3339,(R Z7694 u54 54),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3433,Z7782,(R u1 Z15 1)⟩,⟨(R u21 Z1043 21),Z4368,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z1813,Z5409,Z1813,Z1813⟩,⟨(R u52 Z2597 52),Z6862,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3716,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1248 u72 72),Z4542,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z1995 101),Z6010,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u52 Z2878 52),Z7041,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4028 u8 8) u72 72),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1430 91),Z4670,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2253 108),(R (R Z6353 u18 18) u82 82),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3105,Z7238,Z3105,Z3105⟩⟩,⟨⟨Z717,Z4190,Z717,Z717⟩,⟨(R u27 Z1559 27),(R (R Z4826 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2382,Z6653,Z2382,Z2382⟩,⟨Z3272,(R (R Z7513 u18 18) u82 82),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3545,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1098 21),Z4416,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u108 Z1849 108),Z5506,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u52 Z2659 52),Z6911,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3823,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1329 u18 18),Z4574,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2061 u72 72),Z6078,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u57 Z2925 57),(R (R Z7084 u18 18) u82 82),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4070,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1502,Z4702,Z1502,Z1502⟩,⟨(R u108 Z2269 108),(R (R Z6377 u18 18) u82 82),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3155,Z7278,Z3155,Z3155⟩⟩,⟨⟨(R u80 Z759 80),Z4240,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1598 91),(R (R Z4864 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2431,Z6731,Z2431,Z2431⟩,⟨Z3292,(R (R Z7538 u18 18) u82 82),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3603,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1180,Z4460,Z1180,Z1180⟩,⟨(R u101 Z1893 101),Z5774,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u119 (R u101 Z2738 101) 119),(R (R Z6953 u18 18) u82 82),(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩⟩,⟨⟨Z460,Z3876,Z460,Z460⟩,⟨(R u91 Z1378 91),Z4604,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2134,Z6166,Z2134,Z2134⟩,⟨(R u57 Z2947 57),Z7147,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z669,Z4110,Z669,Z669⟩,⟨Z1519,(R (R Z4747 u8 8) u72 72),Z1519,Z1519⟩,⟨(R u101 Z2311 101),Z6454,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3199,Z7334,Z3199,Z3199⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4280,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u80 Z1648 80),Z5076,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u108 Z2467 108),Z6769,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3313,Z7647,Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z161,Z3645,Z161,Z161⟩,⟨Z1216,Z4506,Z1216,Z1216⟩,⟨(R u101 Z1937 101),Z5954,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u119 Z2837 119),Z6995,(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨Z508,(R (R Z3994 u8 8) u72 72),Z508,Z508⟩,⟨(R u27 Z1397 27),Z4638,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2162,Z6230,Z2162,Z2162⟩,⟨(R u121 Z2982 121),(R (R Z7203 u18 18) u82 82),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4152,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1540,(R (R Z4794 u8 8) u72 72),Z1540,Z1540⟩,⟨(R Z2351 u38 38),Z6513,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3236 u55 55),(R Z7374 u54 54),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u91 Z979 91),Z4322,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1737 u38 38),Z5326,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2516 121),Z6823,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3353,Z7733,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3441,(R Z7795 u54 54),(R u65 Z21 65)⟩,⟨(R u21 Z1049 21),Z4384,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨Z1819,Z5416,Z1819,Z1819⟩,⟨(R Z2644 u116 116),(R Z6882 u54 54),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3742,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1252 u72 72),Z4550,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z1999 101),Z6030,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u119 Z2889 119),Z7048,(R u119 Z2889 119),(R u119 Z2889 119)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4036 u8 8) u72 72),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u21 Z1455 21),Z4678,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2257 108),(R (R Z6357 u18 18) u82 82),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3116 57),Z7249,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z740,Z4204,Z740,Z740⟩,⟨(R u27 Z1570 27),(R (R Z4838 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2401,(R Z6677 u54 54),Z2401,Z2401⟩,⟨Z3276,(R (R (R Z7519 u18 18) u54 54) u82 82),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3563,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1136,Z4430,Z1136,Z1136⟩,⟨Z1857,Z5616,Z1857,Z1857⟩,⟨(R u52 Z2663 52),Z6921,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R Z349 u72 72),Z3841,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1352,Z4582,Z1352,Z1352⟩,⟨(R u57 Z2076 57),Z6102,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2932 121),(R (R Z7089 u18 18) u82 82),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z622,Z4082,Z622,Z622⟩,⟨Z1506,Z4710,Z1506,Z1506⟩,⟨(R u108 Z2274 108),(R (R Z6381 u18 18) u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3179 u54 54),(R Z7291 u54 54),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z776,Z4252,Z776,Z776⟩,⟨(R Z1627 u16 16),(R (R Z4885 u8 8) u72 72),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2435,(R Z6745 u54 54),Z2435,Z2435⟩,⟨Z3298,(R (R Z7545 u18 18) u82 82),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3615,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u119 Z1184 119),Z4468,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u101 Z1897 101),Z5779,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2790,Z6971,Z2790,Z2790⟩⟩,⟨⟨Z472,Z3887,Z472,Z472⟩,⟨(R u91 Z1382 91),Z4612,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2144 108),Z6185,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2952 57),Z7162,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z677,Z4118,Z677,Z677⟩,⟨Z1524,(R (R Z4759 u8 8) u72 72),Z1524,Z1524⟩,⟨(R u101 Z2320 101),Z6464,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3203,(R Z7340 u54 54),Z3203,Z3203⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4292,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1654,Z5147,Z1654,Z1654⟩,⟨(R u80 Z2471 80),(R (R Z6794 u18 18) u82 82),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3317,(R Z7657 u54 54),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3665,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1225 u8 8),Z4516,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1941 101),Z5963,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u119 Z2847 119),(R Z7006 u54 54),(R u119 Z2847 119),(R u119 Z2847 119)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4002 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1401 27),Z4646,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2188,Z6245,Z2188,Z2188⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7207 u18 18) u82 82),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z704,Z4164,Z704,Z704⟩,⟨Z1544,(R (R Z4800 u8 8) u72 72),Z1544,Z1544⟩,⟨Z2358,Z6577,Z2358,Z2358⟩,⟨(R u119 Z3251 119),Z7387,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z989,Z4336,Z989,Z989⟩,⟨Z1761,Z5377,Z1761,Z1761⟩,⟨Z2537,Z6839,Z2537,Z2537⟩,⟨Z3375,Z7740,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3449,(R Z7834 u54 54),(R u65 Z25 65)⟩,⟨(R u21 Z1060 21),Z4396,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨Z1825,Z5439,Z1825,Z1825⟩,⟨(R u52 Z2651 52),(R Z6898 u54 54),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R Z295 u72 72),Z3750,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4558,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6046 u18 18) u82 82),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2899,Z7056,Z2899,Z2899⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R (R Z4044 u8 8) u72 72),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1483,Z4686,Z1483,Z1483⟩,⟨(R u108 Z2261 108),(R (R Z6365 u18 18) u82 82),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3136 121),Z7259,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z749 u16 16),Z4218,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1584 91),(R (R Z4849 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2411,(R Z6705 u54 54),Z2411,Z2411⟩,⟨Z3280,(R (R Z7525 u18 18) u82 82),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3570,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4442,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1879 37),Z5691,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u52 Z2667 52),Z6926,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3860,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1357 u82 82),Z4588,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u121 Z2100 121),(R (R Z6116 u18 18) u82 82),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2939 121),Z7110,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4090,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1510,Z4718,Z1510,Z1510⟩,⟨(R u37 Z2284 37),(R (R (R Z6390 u18 18) u54 54) u82 82),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3188,(R (R Z7311 u18 18) u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u80 Z809 80),Z4262,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1631 u16 16),(R (R Z4892 u8 8) u72 72),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2449,Z6754,Z2449,Z2449⟩,⟨Z3303,(R (R (R Z7558 u18 18) u54 54) u82 82),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,Z4478,Z1201,Z1201⟩,⟨(R u101 Z1902 101),Z5788,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2800,Z6976,Z2800,Z2800⟩⟩,⟨⟨Z484,(R (R Z3978 u8 8) u72 72),Z484,Z484⟩,⟨(R u91 Z1388 91),Z4620,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2154 108),Z6198,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2974 121),Z7176,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z681,Z4130,Z681,Z681⟩,⟨Z1529,(R (R Z4784 u8 8) u72 72),Z1529,Z1529⟩,⟨Z2330,Z6474,Z2330,Z2330⟩,⟨Z3207,Z7353,Z3207,Z3207⟩⟩,⟨⟨(R u27 Z945 27),Z4300,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5177,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2475,(R (R Z6798 u18 18) u82 82),Z2475,Z2475⟩,⟨Z3327,(R Z7679 u54 54),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3690,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1229,Z4526,Z1229,Z1229⟩,⟨(R u37 Z1962 37),(R (R Z5976 u18 18) u82 82),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u119 Z2854 119),Z7015,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4010 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1422 91),Z4654,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2198 108),Z6258,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7214 u18 18) u82 82),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z709 80),Z4174,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1548,(R (R Z4806 u8 8) u72 72),Z1548,Z1548⟩,⟨Z2369,(R Z6589 u54 54),Z2369,Z2369⟩,⟨Z3264,(R (R Z7502 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨Z1021,Z4350,Z1021,Z1021⟩,⟨Z1773,Z5399,Z1773,Z1773⟩,⟨Z2573,(R Z6845 u54 54),Z2573,Z2573⟩,⟨Z3382,(R Z7756 u54 54),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3415,Z7771,(R u1 Z6 1)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4360,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1791,Z5404,Z1791,Z1791⟩,⟨(R (R Z2591 u82 82) u116 116),(R Z6853 u54 54),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩⟩,⟨⟨(R Z193 u72 72),Z3706,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1240,Z4536,Z1240,Z1240⟩,⟨(R u101 Z1986 101),Z6005,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2859,(R Z7035 u54 54),Z2859,Z2859⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4022 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1427 91),Z4664,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2250 108),Z6289,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u108 Z3094 108),Z7232,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z714,Z4184,Z714,Z714⟩,⟨Z1553,(R (R Z4821 u8 8) u72 72),Z1553,Z1553⟩,⟨Z2379,Z6609,Z2379,Z2379⟩,⟨Z3269,(R (R (R Z7509 u18 18) u54 54) u82 82),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3519,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4410,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u52 Z1837 52),Z5461,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2656 52),Z6907,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z317,Z3760,Z317,Z317⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4568,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2058,Z6058,Z2058,Z2058⟩,⟨(R u57 Z2917 57),(R Z7065 u54 54),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4060,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1499 u85 85),Z4696,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2266 108),(R (R Z6370 u18 18) u82 82),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3144 121),Z7267,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4232,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1592 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2427,Z6722,Z2427,Z2427⟩,⟨Z3285,(R (R Z7533 u18 18) u82 82),Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,Z4454,Z1148,Z1148⟩,⟨(R u101 Z1890 101),Z5767,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u119 (R u101 Z2729 101) 119),(R (R Z6949 u18 18) u82 82),(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩⟩,⟨⟨(R u65 Z443 65),Z3868,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1369 27),Z4598,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2117,Z6150,Z2117,Z2117⟩,⟨(R u121 Z2944 121),(R Z7134 u54 54),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z665,Z4102,Z665,Z665⟩,⟨Z1516,Z4728,Z1516,Z1516⟩,⟨(R u101 Z2304 101),(R (R Z6400 u18 18) u82 82),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3196,(R (R Z7319 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u80 Z819 80),Z4274,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1644 80),Z4937,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2464,Z6763,Z2464,Z2464⟩,⟨Z3308,Z7643,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1210,Z4500,Z1210,Z1210⟩,⟨(R u101 Z1934 101),Z5874,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2805,Z6986,Z2805,Z2805⟩⟩,⟨⟨Z504,(R (R Z3988 u8 8) u72 72),Z504,Z504⟩,⟨Z1394,Z4630,Z1394,Z1394⟩,⟨(R u108 Z2159 108),(R Z6222 u54 54),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2979 121),Z7182,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z694 u16 16),Z4144,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1537,(R (R Z4789 u8 8) u72 72),Z1537,Z1537⟩,⟨Z2345,Z6498,Z2345,Z2345⟩,⟨Z3221,(R Z7367 u54 54),Z3221,Z3221⟩⟩,⟨⟨(R u91 Z971 91),Z4312,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1726,Z5315,Z1726,Z1726⟩,⟨(R u108 (R u80 Z2480 80) 108),Z6819,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3341,Z7699,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3434,(R Z7784 u54 54),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1044 21),Z4370,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1814,Z5412,Z1814,Z1814⟩,⟨(R u52 Z2604 52),(R Z6871 u54 54),(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨Z247,Z3718,Z247,Z247⟩,⟨Z1249,Z4544,Z1249,Z1249⟩,⟨(R u119 (R u101 Z1996 101) 119),(R Z6018 u54 54),(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,⟨Z2879,Z7043,Z2879,Z2879⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4030 u8 8) u72 72),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1446,Z4672,Z1446,Z1446⟩,⟨(R u108 Z2254 108),(R (R Z6354 u18 18) u82 82),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3106 57),Z7239,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z722,Z4194,Z722,Z722⟩,⟨(R u27 Z1560 27),(R (R Z4827 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2388,(R Z6662 u54 54),Z2388,Z2388⟩,⟨Z3273,(R (R Z7514 u18 18) u82 82),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1103 21),Z4418,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1851,Z5507,Z1851,Z1851⟩,⟨(R u52 Z2660 52),(R Z6914 u54 54),(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3833,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1330,Z4576,Z1330,Z1330⟩,⟨(R Z2062 u72 72),(R Z6090 u54 54),(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u57 Z2929 57),(R (R Z7085 u18 18) u82 82),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z618,Z4072,Z618,Z618⟩,⟨Z1503,Z4704,Z1503,Z1503⟩,⟨(R u108 Z2271 108),(R (R Z6378 u18 18) u82 82),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3158,(R Z7280 u54 54),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z760 80),Z4242,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1603,(R (R Z4865 u8 8) u72 72),Z1603,Z1603⟩,⟨Z2432,Z6732,Z2432,Z2432⟩,⟨Z3293,(R (R Z7540 u18 18) u82 82),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3604,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u119 Z1181 119),Z4462,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u101 Z1894 101),Z5775,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u119 (R u101 Z2740 101) 119),(R (R Z6954 u18 18) u82 82),(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩⟩,⟨⟨Z463,Z3879,Z463,Z463⟩,⟨(R u91 Z1379 91),Z4606,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2135,Z6169,Z2135,Z2135⟩,⟨(R u57 Z2949 57),(R Z7149 u54 54),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z670,Z4112,Z670,Z670⟩,⟨Z1520,(R (R Z4752 u8 8) u72 72),Z1520,Z1520⟩,⟨(R u101 Z2313 101),Z6458,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3200,Z7335,Z3200,Z3200⟩⟩,⟨⟨(R u80 Z826 80),Z4286,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u80 Z1649 80),Z5084,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6774,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3314,(R Z7649 u54 54),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3651,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1222 u8 8),Z4510,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1938 101),Z5958,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u119 Z2839 119),(R Z6998 u54 54),(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨Z509,(R (R Z3996 u8 8) u72 72),Z509,Z509⟩,⟨(R u27 Z1398 27),Z4640,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2168,Z6232,Z2168,Z2168⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7204 u18 18) u82 82),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 Z701 80),Z4156,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1541,(R (R Z4795 u8 8) u72 72),Z1541,Z1541⟩,⟨(R Z2353 u38 38),Z6538,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u119 Z3239 119),Z7376,(R u119 Z3239 119),(R u119 Z3239 119)⟩⟩,⟨⟨(R u91 Z980 91),Z4324,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1752,Z5353,Z1752,Z1752⟩,⟨(R u121 Z2519 121),Z6824,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3359,Z7735,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3443,(R Z7805 u54 54),(R u65 Z22 65)⟩,⟨(R u21 Z1051 21),Z4386,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u52 Z1821 52),Z5417,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2648 52),(R (R Z6887 u18 18) u82 82),(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3743,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1253 u72 72),Z4552,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u119 (R u101 Z2000 101) 119),Z6034,(R u119 (R u101 Z2000 101) 119),(R u119 (R u101 Z2000 101) 119)⟩,⟨(R u119 Z2893 119),(R Z7050 u54 54),(R u119 Z2893 119),(R u119 Z2893 119)⟩⟩,⟨⟨(R u80 Z592 80),(R (R Z4038 u8 8) u72 72),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u21 Z1461 21),Z4680,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u108 Z2258 108),(R (R Z6358 u18 18) u82 82),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3118 57),Z7251,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z742,Z4210,Z742,Z742⟩,⟨(R u27 Z1571 27),(R (R Z4839 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2403,(R Z6678 u54 54),Z2403,Z2403⟩,⟨Z3277,(R (R Z7521 u18 18) u82 82),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1137,Z4432,Z1137,Z1137⟩,⟨(R u108 Z1859 108),Z5634,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u52 Z2664 52),Z6922,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨(R Z350 u72 72),Z3854,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1354 u82 82),Z4584,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨Z2086,Z6106,Z2086,Z2086⟩,⟨(R u121 Z2933 121),(R (R Z7090 u18 18) u82 82),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4084,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1507,Z4712,Z1507,Z1507⟩,⟨(R u108 Z2275 108),(R (R Z6382 u18 18) u82 82),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3183 u54 54),(R (R Z7308 u18 18) u82 82),(R Z3183 u54 54),(R Z3183 u54 54)⟩⟩,⟨⟨(R u80 Z804 80),Z4254,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1628,(R (R Z4886 u8 8) u72 72),Z1628,Z1628⟩,⟨Z2437,Z6748,Z2437,Z2437⟩,⟨Z3299,(R (R Z7552 u18 18) u82 82),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u119 Z1193 119),Z4470,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u101 Z1898 101),Z5780,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2792,Z6972,Z2792,Z2792⟩⟩,⟨⟨Z475,Z3891,Z475,Z475⟩,⟨(R u91 Z1383 91),Z4614,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2145 108),Z6186,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2953 57),(R Z7164 u54 54),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z678,Z4124,Z678,Z678⟩,⟨Z1525,(R (R Z4761 u8 8) u72 72),Z1525,Z1525⟩,⟨(R u101 Z2322 101),Z6469,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3204,Z7344,Z3204,Z3204⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4294,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1659,Z5153,Z1659,Z1659⟩,⟨(R u108 Z2472 108),(R (R Z6795 u18 18) u82 82),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3319,Z7662,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z177,Z3666,Z177,Z177⟩,⟨(R Z1226 u8 8),Z4518,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z1958,Z5965,Z1958,Z1958⟩,⟨(R u119 Z2850 119),Z7010,(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4004 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1402 27),Z4648,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2193 u44 44),Z6246,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7209 u18 18) u82 82),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z706,Z4166,Z706,Z706⟩,⟨Z1545,(R (R Z4801 u8 8) u72 72),Z1545,Z1545⟩,⟨Z2361,Z6578,Z2361,Z2361⟩,⟨(R u119 Z3252 119),(R Z7389 u54 54),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u52 Z999 52),Z4342,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1762,Z5378,Z1762,Z1762⟩,⟨Z2541,Z6840,Z2541,Z2541⟩,⟨Z3376,Z7743,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3451,(R Z7841 u54 54),(R u65 Z26 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4400,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u52 Z1828 52),Z5441,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2652 52),Z6901,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R Z296 u72 72),Z3752,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4560,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6047 u18 18) u82 82),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2900,Z7057,Z2900,Z2900⟩⟩,⟨⟨(R u80 Z602 80),(R (R Z4046 u8 8) u72 72),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R Z1494 u85 85),Z4688,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2262 108),(R (R Z6366 u18 18) u82 82),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3137 121),Z7260,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z751 80),Z4220,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1585 91),(R (R Z4852 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2414,(R Z6708 u54 54),Z2414,Z2414⟩,⟨Z3281,(R (R Z7526 u18 18) u82 82),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4444,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 Z1880 37),Z5711,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u52 Z2673 52),Z6927,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u1 Z415 1),Z3861,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1358 u82 82),Z4590,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u121 Z2102 121),Z6122,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2940 121),(R Z7115 u54 54),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4094,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1511,Z4720,Z1511,Z1511⟩,⟨(R u37 Z2285 37),(R (R (R Z6391 u18 18) u54 54) u82 82),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3192,(R (R Z7312 u18 18) u82 82),Z3192,Z3192⟩⟩,⟨⟨(R u80 Z810 80),Z4264,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1632 u16 16),(R (R Z4898 u8 8) u72 72),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6755,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3304,(R (R Z7560 u18 18) u82 82),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1202,Z4482,Z1202,Z1202⟩,⟨(R u101 Z1903 101),Z5853,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2801,Z6977,Z2801,Z2801⟩⟩,⟨⟨Z492,(R (R Z3980 u8 8) u72 72),Z492,Z492⟩,⟨(R u91 Z1389 91),Z4622,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2155 108),Z6201,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2975 121),Z7177,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z688,Z4132,Z688,Z688⟩,⟨Z1530,(R (R Z4785 u8 8) u72 72),Z1530,Z1530⟩,⟨Z2333,(R Z6482 u54 54),Z2333,Z2333⟩,⟨Z3208,Z7356,Z3208,Z3208⟩⟩,⟨⟨(R u27 Z954 27),Z4304,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5191,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u80 Z2476 80),(R (R Z6800 u18 18) u82 82),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3331,(R Z7686 u54 54),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3691,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1232,Z4528,Z1232,Z1232⟩,⟨(R u37 Z1969 37),Z5982,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u119 Z2855 119),Z7022,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4012 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1423 91),Z4656,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2201 108),Z6261,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3052,Z7227,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z710 80),Z4176,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1549,(R (R Z4810 u8 8) u72 72),Z1549,Z1549⟩,⟨Z2374,(R Z6590 u54 54),Z2374,Z2374⟩,⟨Z3265,(R (R Z7503 u18 18) u82 82),Z3265,Z3265⟩⟩,⟨⟨Z1032,Z4352,Z1032,Z1032⟩,⟨Z1786,Z5400,Z1786,Z1786⟩,⟨Z2584,Z6847,Z2584,Z2584⟩,⟨Z3384,Z7758,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3417,(R Z7773 u54 54),(R u1 Z9 1)⟩,⟨(R Z1040 u116 116),Z4362,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1799,Z5405,Z1799,Z1799⟩,⟨(R (R Z2593 u82 82) u116 116),Z6855,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3708,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1242,Z4538,Z1242,Z1242⟩,⟨(R u119 (R u101 Z1987 101) 119),Z6006,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,⟨(R u52 Z2876 52),Z7037,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z560,(R (R Z4024 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1428 91),Z4666,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2251 108),Z6290,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u108 Z3097 108),Z7233,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z715,Z4186,Z715,Z715⟩,⟨(R u27 Z1554 27),(R (R Z4822 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2380,(R Z6618 u54 54),Z2380,Z2380⟩,⟨Z3270,(R (R Z7511 u18 18) u82 82),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,Z4412,Z1095,Z1095⟩,⟨(R u108 Z1846 108),Z5462,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u52 Z2657 52),Z6908,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3763,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4570,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2059 u72 72),Z6064,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u57 Z2918 57),Z7067,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u80 Z608 80),Z4062,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1500,Z4698,Z1500,Z1500⟩,⟨(R u108 Z2267 108),(R (R Z6371 u18 18) u82 82),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3149 121),(R Z7269 u54 54),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4234,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1596 91),(R (R Z4861 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2429,Z6725,Z2429,Z2429⟩,⟨Z3289,(R (R Z7534 u18 18) u82 82),Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3598,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1151 21),Z4456,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1891 101),Z5770,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2732 101),(R (R Z6950 u18 18) u82 82),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z455,Z3874,Z455,Z455⟩,⟨(R u27 Z1372 27),Z4600,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2122,(R Z6158 u54 54),Z2122,Z2122⟩,⟨(R u121 Z2945 121),(R Z7142 u54 54),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z666,Z4106,Z666,Z666⟩,⟨Z1517,Z4730,Z1517,Z1517⟩,⟨(R u101 Z2307 101),Z6449,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3197,Z7332,Z3197,Z3197⟩⟩,⟨⟨(R u80 Z822 80),Z4276,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u80 Z1646 80),Z5020,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u80 Z2465 80),(R (R Z6765 u18 18) u82 82),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3310,Z7644,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1212,Z4502,Z1212,Z1212⟩,⟨(R u101 Z1935 101),(R (R Z5899 u18 18) u82 82),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u119 Z2834 119),Z6992,(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨Z506,(R (R Z3990 u8 8) u72 72),Z506,Z506⟩,⟨(R u27 Z1395 27),Z4634,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2160,(R Z6224 u54 54),Z2160,Z2160⟩,⟨(R u121 Z2980 121),(R Z7185 u54 54),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z698 80),Z4146,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1538,(R (R Z4792 u8 8) u72 72),Z1538,Z1538⟩,⟨Z2348,Z6501,Z2348,Z2348⟩,⟨(R Z3233 u55 55),Z7369,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u91 Z973 91),Z4318,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1734 u38 38),Z5320,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u80 Z2481 80),Z6820,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3351,Z7700,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,Z7786,(R u65 Z19 65)⟩,⟨(R u21 Z1046 21),Z4380,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1817,Z5413,Z1817,Z1817⟩,⟨(R u119 Z2632 119),Z6873,(R u119 Z2632 119),(R u119 Z2632 119)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3722,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1250 u72 72),Z4546,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z1997 101),Z6026,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u119 Z2887 119),Z7045,(R u119 Z2887 119),(R u119 Z2887 119)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4032 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1447,Z4674,Z1447,Z1447⟩,⟨(R u108 Z2255 108),(R (R Z6355 u18 18) u82 82),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3110 57),Z7242,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z724,Z4196,Z724,Z724⟩,⟨(R u27 Z1565 27),(R (R Z4828 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2389,Z6669,Z2389,Z2389⟩,⟨Z3274,(R (R Z7516 u18 18) u82 82),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z35,Z3547,Z35,Z35⟩,⟨Z1109,Z4422,Z1109,Z1109⟩,⟨(R u108 Z1853 108),Z5508,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u52 Z2661 52),(R (R Z6918 u18 18) u82 82),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R Z326 u5 5),Z3835,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1331 u18 18),Z4578,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R Z2063 u72 72),(R Z6092 u54 54),(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u121 Z2930 121),(R (R Z7086 u18 18) u82 82),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z619,Z4078,Z619,Z619⟩,⟨Z1504,Z4706,Z1504,Z1504⟩,⟨(R u108 Z2272 108),(R (R Z6379 u18 18) u82 82),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3161,Z7282,Z3161,Z3161⟩⟩,⟨⟨Z764,Z4246,Z764,Z764⟩,⟨Z1606,(R (R Z4869 u8 8) u72 72),Z1606,Z1606⟩,⟨Z2433,(R (R Z6734 u18 18) u82 82),Z2433,Z2433⟩,⟨Z3294,(R (R Z7541 u18 18) u82 82),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1182,Z4464,Z1182,Z1182⟩,⟨(R u101 Z1895 101),Z5776,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2781,(R (R (R Z6956 u18 18) u54 54) u82 82),Z2781,Z2781⟩⟩,⟨⟨Z466,Z3880,Z466,Z466⟩,⟨(R u91 Z1380 91),Z4608,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2140 u44 44),(R (R Z6177 u18 18) u82 82),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2950 57),Z7158,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z671,Z4114,Z671,Z671⟩,⟨Z1521,(R (R Z4756 u8 8) u72 72),Z1521,Z1521⟩,⟨(R u101 Z2316 101),Z6459,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3201,Z7337,Z3201,Z3201⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4288,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u80 Z1651 80),Z5141,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2469,(R Z6776 u54 54),Z2469,Z2469⟩,⟨Z3315,Z7654,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3661,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1223,Z4512,Z1223,Z1223⟩,⟨(R u101 Z1939 101),Z5961,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u119 Z2840 119),Z7003,(R u119 Z2840 119),(R u119 Z2840 119)⟩⟩,⟨⟨Z510,(R (R Z3998 u8 8) u72 72),Z510,Z510⟩,⟨(R u27 Z1399 27),Z4642,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2170,(R (R Z6237 u18 18) u82 82),Z2170,Z2170⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7205 u18 18) u82 82),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z702,Z4160,Z702,Z702⟩,⟨Z1542,(R (R Z4796 u8 8) u72 72),Z1542,Z1542⟩,⟨(R Z2354 u38 38),Z6566,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u119 Z3245 119),Z7383,(R u119 Z3245 119),(R u119 Z3245 119)⟩⟩,⟨⟨(R u91 Z982 91),Z4326,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1759,Z5375,Z1759,Z1759⟩,⟨(R u121 Z2529 121),(R Z6826 u54 54),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3372,Z7736,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3445,Z7807,(R u65 Z23 65)⟩,⟨(R u21 Z1055 21),Z4390,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨Z1822,Z5431,Z1822,Z1822⟩,⟨(R u52 Z2649 52),Z6889,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z290,Z3746,Z290,Z290⟩,⟨Z1254,Z4554,Z1254,Z1254⟩,⟨Z2011,Z6038,Z2011,Z2011⟩,⟨(R u119 Z2894 119),Z7052,(R u119 Z2894 119),(R u119 Z2894 119)⟩⟩,⟨⟨Z593,(R (R Z4040 u8 8) u72 72),Z593,Z593⟩,⟨Z1470,Z4682,Z1470,Z1470⟩,⟨(R u108 Z2259 108),(R (R Z6362 u18 18) u82 82),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3123 57),(R Z7254 u54 54),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z744,Z4214,Z744,Z744⟩,⟨(R u27 Z1572 27),(R (R Z4847 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2404,(R Z6679 u54 54),Z2404,Z2404⟩,⟨Z3278,(R (R Z7522 u18 18) u82 82),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1141,Z4436,Z1141,Z1141⟩,⟨(R u108 Z1862 108),Z5668,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u52 Z2665 52),Z6923,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z352,Z3858,Z352,Z352⟩,⟨(R Z1355 u82 82),Z4586,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u121 Z2093 121),(R (R Z6113 u18 18) u82 82),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2934 121),(R (R (R Z7092 u18 18) u54 54) u82 82),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4086,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1508,Z4714,Z1508,Z1508⟩,⟨Z2276,(R (R Z6383 u18 18) u82 82),Z2276,Z2276⟩,⟨Z3186,(R (R Z7309 u18 18) u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u80 Z806 80),Z4256,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1629 u16 16),(R (R Z4887 u8 8) u72 72),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2438,(R (R Z6750 u18 18) u82 82),Z2438,Z2438⟩,⟨Z3300,(R (R (R Z7554 u18 18) u54 54) u82 82),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u119 Z1194 119),Z4474,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u101 Z1899 101),Z5783,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2794,Z6973,Z2794,Z2794⟩⟩,⟨⟨Z478,(R (R Z3974 u8 8) u72 72),Z478,Z478⟩,⟨(R u91 Z1384 91),Z4616,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2147 108),Z6189,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2956 57),(R Z7171 u54 54),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z679,Z4126,Z679,Z679⟩,⟨Z1527,(R (R Z4766 u8 8) u72 72),Z1527,Z1527⟩,⟨Z2325,Z6470,Z2325,Z2325⟩,⟨Z3205,Z7347,Z3205,Z3205⟩⟩,⟨⟨Z936,Z4296,Z936,Z936⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5156,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 Z2473 108),(R (R Z6796 u18 18) u82 82),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3321,(R Z7664 u54 54),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z183,Z3670,Z183,Z183⟩,⟨(R Z1227 u8 8),Z4520,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u37 Z1959 37),(R (R Z5973 u18 18) u82 82),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u119 Z2852 119),Z7011,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4006 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1404 27),Z4650,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2194 u44 44),Z6249,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7210 u18 18) u82 82),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z707,Z4168,Z707,Z707⟩,⟨Z1546,(R (R Z4802 u8 8) u72 72),Z1546,Z1546⟩,⟨Z2362,Z6581,Z2362,Z2362⟩,⟨(R u119 Z3257 119),(R Z7396 u54 54),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R u52 Z1008 52),Z4344,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1763,Z5379,Z1763,Z1763⟩,⟨(R u52 Z2544 52),Z6842,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3378,(R Z7745 u54 54),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4402,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u52 Z1830 52),Z5443,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2653 52),(R (R Z6903 u18 18) u82 82),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨(R Z297 u72 72),Z3754,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4562,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6048 u18 18) u82 82),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2901,Z7058,Z2901,Z2901⟩⟩,⟨⟨(R u80 Z603 80),(R (R Z4048 u8 8) u72 72),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R Z1495 u85 85),Z4690,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2263 108),(R (R Z6367 u18 18) u82 82),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3138 121),(R Z7262 u54 54),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z752 80),Z4222,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1586 91),(R (R Z4855 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2416,Z6714,Z2416,Z2416⟩,⟨Z3282,(R (R (R Z7528 u18 18) u54 54) u82 82),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1145 u85 85),Z4446,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1885 37),Z5716,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2700,(R Z6929 u54 54),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z434 65),Z3863,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1363 27),Z4592,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u121 Z2106 121),Z6130,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2941 121),Z7119,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z645,Z4096,Z645,Z645⟩,⟨Z1512,Z4722,Z1512,Z1512⟩,⟨(R u37 Z2291 37),(R (R (R Z6392 u18 18) u54 54) u82 82),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3193,(R (R Z7314 u18 18) u82 82),Z3193,Z3193⟩⟩,⟨⟨(R u80 Z813 80),Z4266,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1635 80),(R (R Z4901 u8 8) u72 72),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6758,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3305,(R (R (R Z7565 u18 18) u54 54) u82 82),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1205,Z4486,Z1205,Z1205⟩,⟨(R u101 Z1904 101),Z5854,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2802,(R Z6979 u54 54),Z2802,Z2802⟩⟩,⟨⟨Z497,(R (R Z3982 u8 8) u72 72),Z497,Z497⟩,⟨(R u91 Z1390 91),Z4624,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2156 108),Z6209,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2976 121),Z7178,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z689,Z4138,Z689,Z689⟩,⟨Z1533,(R (R Z4786 u8 8) u72 72),Z1533,Z1533⟩,⟨Z2336,(R Z6484 u54 54),Z2336,Z2336⟩,⟨Z3209,Z7357,Z3209,Z3209⟩⟩,⟨⟨(R u91 Z964 91),Z4306,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5193,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u80 Z2477 80),(R (R Z6801 u18 18) u82 82),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3333,Z7688,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3692,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1234,Z4530,Z1234,Z1234⟩,⟨(R u37 Z1971 37),Z5985,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u119 Z2856 119),(R Z7024 u54 54),(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4014 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1424 91),Z4658,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2203 108),Z6269,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u52 Z3070 52),Z7228,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u80 Z711 80),Z4178,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1550,(R (R Z4811 u8 8) u72 72),Z1550,Z1550⟩,⟨Z2376,(R Z6591 u54 54),Z2376,Z2376⟩,⟨Z3266,(R (R Z7504 u18 18) u82 82),Z3266,Z3266⟩⟩,⟨⟨(R Z1036 u82 82),Z4354,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1787,Z5401,Z1787,Z1787⟩,⟨(R Z2588 u116 116),Z6848,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3385,(R Z7760 u54 54),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35317 ok35317)
