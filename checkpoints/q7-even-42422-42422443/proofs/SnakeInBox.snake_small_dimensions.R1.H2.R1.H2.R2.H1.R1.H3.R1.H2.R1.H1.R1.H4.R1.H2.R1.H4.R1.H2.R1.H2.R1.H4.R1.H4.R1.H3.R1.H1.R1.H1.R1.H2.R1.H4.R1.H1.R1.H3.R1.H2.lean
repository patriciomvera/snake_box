import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s15092 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13154107460) (lf 57349) (lf 57349)) (lf 6936804533563976614036) (lf 2023639) (lf 9297996781644673400884)) (node (lf 148436083138566) (lf 17114325167) (lf 3326217) (lf 792708304429236232)) (node (lf 121508719730837) (lf 68725718605909) (lf 3342685) (lf 882782499087351820)) (node (lf 3020201997) (lf 7583899689) (lf 1035953268285292644) (lf 103364025614356))) (node (node (node (lf 1409359877) (lf 15838593132) (lf 1409359877) (lf 1409359877)) (lf 1368215) (lf 141304224653501) (lf 1035937872975020104)) (node (lf 83418980840616371656237060) (lf 11953940565910645915652) (lf 3244315) (lf 9127706632)) (node (lf 1351717) (lf 69825364451359) (lf 3449251) (lf 81368558239758)) (node (lf 103915728511117) (lf 16913375404) (lf 8412471988117571960860) (lf 882786898207604756))) (node (node (node (lf 11074183301) (lf 8707854091473201627184) (lf 11074183301) (lf 11074183301)) (lf 16711688377) (lf 2105473) (lf 12013600776)) (node (lf 12416393365) (lf 13490495625) (lf 3244337) (lf 74774173237256)) (node (lf 11342766243) (lf 134706081079493) (lf 837761899331797032) (lf 17180917774)) (node (lf 1450033) (lf 7584194609) (lf 9371783745845017919518) (lf 792718204194914330))) (node (node (node (lf 7379382255801213173892) (lf 120953661800540) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 68723839311917) (lf 70926084087873) (lf 1466462)) (node (lf 51129237069845) (lf 14430134423) (lf 3342661) (lf 9395814412)) (node (lf 828759099802173604) (lf 6913040457) (lf 1135006071808557108) (lf 1062957271447273486)) (node (lf 864788446778294416) (lf 8121131061) (lf 7084333445201925619756) (lf 103365904662576)))) (node (node (node (node (lf 548871) (lf 14764703814) (lf 548871) (lf 548871)) (lf 93696104730989123072213014) (lf 1153058410315284664) (lf 1008911877164236864)) (node (lf 97316510998665) (lf 106115691421873) (lf 3260685) (lf 81372987424776)) (node (lf 990895282651873428) (lf 12839492374438441861148) (lf 3195245) (lf 76972122750988)) (node (lf 7315234829) (lf 893035) (lf 126453501788262) (lf 9932881940))) (node (node (node (lf 2483134469) (lf 882795693226885156) (lf 2483134469) (lf 2483134469)) (lf 4362543157) (lf 9445872513900345131196) (lf 1117015860944175200)) (node (lf 7822230220957885309074) (lf 1026937276696404100) (lf 3195173) (lf 8117306057544056471560)) (node (lf 88255274414894044026257412) (lf 17248821469) (lf 3359103) (lf 1153002877057400846)) (node (lf 130304812884133) (lf 69826572574767) (lf 8486276978811053899804) (lf 96767358402586))) (node (node (node (lf 1006706695) (lf 882808888440160316) (lf 1006706695) (lf 1006706695)) (lf 105016045559963) (lf 70927023808625) (lf 1466382)) (node (lf 10404224882845128286226) (lf 181426532859970) (lf 3424565) (lf 1152996279988240392)) (node (lf 15503515811) (lf 1099008066820260004) (lf 1116985076229275688) (lf 990882084149297166)) (node (lf 62126769446959) (lf 2056437) (lf 8486285992607378423848) (lf 882790196742488090))) (node (node (lf 7379454317793767399556) (lf 106115557073053) (lf 141304224751809) (lf 135801497960496)) (node (lf 33537050976269) (lf 15101239449) (lf 3293511) (lf 9396142092)) (node (lf 828759099802157192) (lf 7584145449) (lf 1116994971833925690) (lf 129749620408334)) (node (lf 417811) (lf 16712114357) (lf 8486313016404165951532) (lf 129754184122416)))) (node (node (node (node (lf 1106053) (lf 17180917830) (lf 1106053) (lf 1106053)) (lf 1515671) (lf 2072701) (lf 1135012667536048192)) (node (lf 96766755176584) (lf 1153027620096901296) (lf 3211535) (lf 90169080578056)) (node (lf 52228882915343) (lf 123709890928797) (lf 3162479) (lf 76973196689420)) (node (lf 59927477755949) (lf 13429788193594314408036) (lf 138548129792112) (lf 7231862348601457147924))) (node (node (node (lf 4630814725) (lf 882802288686039088) (lf 4630814725) (lf 4630814725)) (lf 8120639529) (lf 2089087) (lf 9150621013826612281444)) (node (lf 2080579607) (lf 12027736550504384708614) (lf 3162411) (lf 8117360100739585015816)) (node (lf 125906229502117) (lf 15504007331) (lf 83572548304920) (lf 11811553294)) (node (lf 1433647) (lf 13503584177088541540398) (lf 1026906484464451612) (lf 120956614574106))) (node (node (node (lf 11208302727) (lf 990899677543759940) (lf 11208302727) (lf 11208302727)) (lf 35738222026805) (lf 70927023743041) (lf 16577101844)) (node (lf 10404369013426501148690) (lf 117661972979858) (lf 3375425) (lf 6493920523659648335884)) (node (lf 1384489) (lf 7449927751) (lf 1035923581471342638) (lf 990888681219162126)) (node (lf 11216124835161333661736) (lf 2023603) (lf 9150485872852442087464) (lf 103365099356196))) (node (node (lf 147337511141389) (lf 4362592315) (lf 3162371) (lf 630578719320277000)) (node (lf 86322065875085) (lf 1008923978503880856) (lf 3244363) (lf 7231916387398939181068)) (node (lf 1342130966965370924) (lf 8121098341) (lf 1116998270368809024) (lf 7382745102)) (node (lf 1466515) (lf 16443547829) (lf 9298023798844391161900) (lf 12617039932)))) (node (node (node (node (lf 1335431) (lf 140752253354076) (lf 1335431) (lf 1335431)) (lf 1466519) (lf 68726792364093) (lf 9372081002112122585152)) (node (lf 7748434236364146507923) (lf 55531042054213) (lf 3277077) (lf 9127378952)) (node (lf 12751986838) (lf 138553499295900) (lf 3309935) (lf 738671705165299726)) (node (lf 59926403915789) (lf 13429788193594314358828) (lf 6641539521041959993372) (lf 8707655917696434176020))) (node (node (node (lf 13221568645) (lf 882802291370393648) (lf 13221568645) (lf 13221568645)) (lf 12416622745) (lf 140754603163894) (lf 1135043453861691504)) (node (lf 1253401) (lf 4899528713) (lf 3309867) (lf 882780300064096264)) (node (lf 8412526037914533249156) (lf 7315693605) (lf 1026907586123563038) (lf 14764703758)) (node (lf 7449468943) (lf 8657969263) (lf 7084333437505344225310) (lf 140747824168986))) (node (node (node (lf 9740205152083657170950) (lf 1062970465587003462) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 68723570860085) (lf 70926889525313) (lf 98416626221082)) (node (lf 102265185853586) (lf 14832804037) (lf 3195205) (lf 90169349013516)) (node (lf 3288670217) (lf 16510673062) (lf 1026919680751468596) (lf 103358791122958)) (node (lf 97318390276241) (lf 1859763) (lf 1035920280788975656) (lf 11006623780))) (node (node (lf 85771571798148) (lf 8523341871) (lf 3318163) (lf 9445363544462503018504)) (node (lf 121506572230797) (lf 6376104027) (lf 3178845) (lf 792710507613519884)) (node (lf 4094042157) (lf 8120999977) (lf 1135017066924834888) (lf 84672327663636)) (node (lf 93091568025198314593337364) (lf 974935) (lf 8486511175887282241582) (lf 12617367612))))) (node (node (node (node (node (lf 286725) (lf 129755526299716) (lf 286725) (lf 286725)) (lf 9002857885867424759972) (lf 2039929) (lf 9298023803242437673012)) (node (lf 148437156880390) (lf 1581121) (lf 3178765) (lf 846751500762988552)) (node (lf 121508719730829) (lf 68725987057693) (lf 3318163) (lf 882782500161093644)) (node (lf 7315234853) (lf 8120770601) (lf 1117018061578109028) (lf 107762072190996))) (node (node (node (lf 2483101701) (lf 17180917870) (lf 2483101701) (lf 2483101701)) (lf 2023575) (lf 141304224522429) (lf 9150620998433449492552)) (node (lf 117108525703317) (lf 125908377182341) (lf 3277083) (lf 140746616209416)) (node (lf 55528894308389) (lf 1843297) (lf 3187075) (lf 990873288056143886)) (node (lf 130304812916909) (lf 138554371768492) (lf 756690506821730332) (lf 1062930883168223252))) (node (node (node (lf 13221666949) (lf 990888682427482160) (lf 13221666949) (lf 13221666949)) (lf 12416524441) (lf 70927023841401) (lf 1112492471180820488)) (node (lf 12416393353) (lf 1646729) (lf 3309873) (lf 8707854069482969071624)) (node (lf 11745435815) (lf 134706081079461) (lf 864783497096069160) (lf 792723697592205326)) (node (lf 26941189365801) (lf 70926084186161) (lf 864777997390446622) (lf 8707709964190497603610))) (node (node (node (lf 7379454313395251101828) (lf 1062970465721352284) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 68723570810925) (lf 141304359002361) (lf 15839158380)) (node (lf 33537051025421) (lf 135254360342678) (lf 3162439) (lf 120955675049996)) (node (lf 792726454291169416) (lf 6913040425) (lf 1026922979286351930) (lf 107759522054158)) (node (lf 434227) (lf 7852564533) (lf 783720900679024684) (lf 107763951239216)))) (node (node (node (node (lf 286739) (lf 770118) (lf 286739) (lf 286739)) (lf 1515699) (lf 8523833403) (lf 9150593972437638709312)) (node (lf 9731940489) (lf 106115557171377) (lf 3293453) (lf 84671522357256)) (node (lf 990895282651873420) (lf 12839492372788973043740) (lf 3244397) (lf 1152998479011299340)) (node (lf 26941055082509) (lf 909419) (lf 1135033559599251558) (lf 129752305074196))) (node (node (node (lf 4630618117) (lf 882795694300626980) (lf 4630618117) (lf 4630618117)) (lf 3825639465) (lf 9445872513899808129212) (lf 1144037459111051360)) (node (lf 7822230218758660702340) (lf 125358554259588) (lf 3227941) (lf 738665111987978248)) (node (lf 88255274414894044227608580) (lf 17248821469) (lf 3383707) (lf 10334978062)) (node (lf 130303739076749) (lf 13503584177088541573222) (lf 8486313007608072929308) (lf 103364428267546))) (node (node (node (lf 4764803079) (lf 990899676335620164) (lf 4764803079) (lf 4764803079)) (lf 1126004373065261234) (lf 70927023808609) (lf 2023438)) (node (lf 10404368998033204142098) (lf 1646737) (lf 3359031) (lf 1062924286232985608)) (node (lf 15503581351) (lf 1062975421309026468) (lf 1134999474738790440) (lf 1062939679260966926)) (node (lf 62126769446953) (lf 2007267) (lf 8412616109902717845544) (lf 1062934181703106586))) (node (node (lf 1155085) (lf 139101174472861) (lf 141304224555201) (lf 120958292312156)) (node (lf 51129237020685) (lf 16711852185) (lf 3342663) (lf 140746884644876)) (node (lf 3154485283) (lf 8121016393) (lf 1026926277821235264) (lf 1062970465587003406)) (node (lf 1482931) (lf 16980549861) (lf 9297969755648862617644) (lf 11812061232)))) (node (node (node (node (lf 1204357) (lf 14764720220) (lf 1204357) (lf 1204357)) (lf 2023609) (lf 70926889492573) (lf 1144019866925006912)) (node (lf 1812111379) (lf 565315) (lf 3244303) (lf 96766150443016)) (node (lf 104464276209814) (lf 139103053717661) (lf 3211631) (lf 1152998479011495948)) (node (lf 59926672416781) (lf 13429734148749317144620) (lf 139647641436272) (lf 7231916391796985692180))) (node (node (node (lf 9463472261) (lf 8117450194722365145136) (lf 9463472261) (lf 9463472261)) (lf 8120639513) (lf 70927023726687) (lf 1117018059967430756)) (node (lf 10671562903) (lf 1646665) (lf 3195179) (lf 8707655911099364409352)) (node (lf 6641602578041397330052) (lf 126459139874978) (lf 900805697045331996) (lf 12616957966)) (node (lf 3288719375) (lf 7584211053) (lf 6420223629252828135454) (lf 10335535130))) (node (node (node (lf 91269532549255) (lf 107759522267204) (lf 91269532549255) (lf 91269532549255)) (lf 35738222026797) (lf 70927023611969) (lf 1112485874916261908)) (node (lf 86871888846994) (lf 1744981) (lf 3408193) (lf 84671790792716)) (node (lf 26940786647049) (lf 16510673122) (lf 95667176210478) (lf 1062946276330831886)) (node (lf 97318524526761) (lf 2056419) (lf 8486529186987256873000) (lf 107763145932836))) (node (node (lf 1206988891270258692) (lf 4228341807) (lf 3227907) (lf 8117197971152999383048)) (node (lf 103914386186389) (lf 1117015867253227672) (lf 3260747) (lf 792710504929165324)) (node (lf 1342130966965354530) (lf 7584129097) (lf 1035937875122503752) (lf 129749754937358)) (node (lf 1482805) (lf 16443416757) (lf 1035922479812231212) (lf 120958896275516)))) (node (node (node (node (lf 1335443) (lf 15838576734) (lf 1335443) (lf 1335443)) (lf 1564839) (lf 139105067180253) (lf 8486529204579442917448)) (node (lf 1220629) (lf 11953940565910847266882) (lf 3375385) (lf 120955406614536)) (node (lf 1335331) (lf 1135030266232471708) (lf 3342703) (lf 792714901499052046)) (node (lf 103915728511141) (lf 139104127590573) (lf 7084261378811794538524) (lf 792714905660030996))) (node (node (node (lf 10000375941) (lf 990888681219342384) (lf 10000375941) (lf 10000375941)) (lf 16711622837) (lf 1153061709118619838) (lf 1144050653250650224)) (node (lf 1261038683667218452) (lf 4899512329) (lf 3326251) (lf 8707745983091911983112)) (node (lf 8412526040113556504708) (lf 6778560549) (lf 86871083188254) (lf 770062)) (node (lf 11812593830) (lf 7584210993) (lf 8486285987109820284958) (lf 7231916395095520575514))) (node (node (node (lf 9740205152083657170948) (lf 129749620604998) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 68723570860077) (lf 70926621089889) (lf 12013928496)) (node (lf 1286173) (lf 16443482325) (lf 3227973) (lf 96766418878476)) (node (lf 97318121824393) (lf 135255434215590) (lf 1035926880006225972) (lf 990895278289027086)) (node (lf 797232803100295312) (lf 1728691) (lf 9150620980841263448104) (lf 129753378816036))) (node (node (lf 94567664820356) (lf 12953575611) (lf 3178761) (lf 666607512983814152)) (node (lf 121508719730843) (lf 6241869851) (lf 3244381) (lf 846753700457709580)) (node (lf 3288702989) (lf 6778593321) (lf 116557897138260) (lf 693635713857699860)) (node (lf 103916265447573) (lf 2040055) (lf 1035923579323858990) (lf 140750105870396))))) (node (node (node (node (node (lf 155655) (lf 13154238532) (lf 155655) (lf 155655)) (lf 9002857885867424759956) (lf 13872528070710259515448) (lf 9298194940028278063156)) (node (lf 148437157003279) (lf 70922862567473) (lf 3195149) (lf 882780298318823432)) (node (lf 846763051944411276) (lf 12839492374438441861204) (lf 3309929) (lf 9445615748240659480588)) (node (lf 4094009357) (lf 13282160192310947151912) (lf 1135032460087623780) (lf 9932685332))) (node (node (node (lf 4630585349) (lf 792723699068698660) (lf 4630585349) (lf 4630585349)) (lf 9076653869361316282518) (lf 139104664527069) (lf 1117002666804641864)) (node (lf 6641530511650192507012) (lf 116561655931012) (lf 3293467) (lf 6493992579054663139336)) (node (lf 88255274414894044227608610) (lf 70925010329693) (lf 3219847) (lf 1062930883167813646)) (node (lf 130304007577741) (lf 138554371768492) (lf 9297915703657241051164) (lf 81371243003924))) (node (node (node (lf 13221798021) (lf 1062946276331208752) (lf 13221798021) (lf 13221798021)) (lf 16711622825) (lf 70927023841393) (lf 12013633548)) (node (lf 828746454143238280) (lf 876611) (lf 3326257) (lf 990866692194926600)) (node (lf 11342766215) (lf 130307497435301) (lf 1026913083681701928) (lf 882795691481792526)) (node (lf 35737416622121) (lf 8657969201) (lf 6420241649148895789096) (lf 882790194058133530))) (node (node (lf 7379454317793297612932) (lf 139101174472891) (lf 141304359002305) (lf 16577822828)) (node (lf 51129237069837) (lf 14430052505) (lf 3211591) (lf 9396011020)) (node (lf 828755251310133384) (lf 8121098343) (lf 1035930178541109306) (lf 1153029265336860686)) (node (lf 483379) (lf 16980582645) (lf 6862999537914772619308) (lf 11811733552)))) (node (node (node (node (lf 548899) (lf 15838576710) (lf 548899) (lf 548899)) (lf 1564857) (lf 17114833147) (lf 9371954901322555981888)) (node (lf 11879456909) (lf 1153027620231151800) (lf 3326221) (lf 6493947543058389352456)) (node (lf 990895282651824268) (lf 12839492374438441811996) (lf 3309933) (lf 990868891218182156)) (node (lf 59926672416805) (lf 1941613) (lf 1144040758854008934) (lf 9933013012))) (node (node (node (lf 2483200005) (lf 90167336026148) (lf 2483200005) (lf 2483200005)) (lf 8120705081) (lf 9335178535360133824700) (lf 9372063005305799114848)) (node (lf 7822230220957683957892) (lf 12027664485213765386246) (lf 3309861) (lf 7231916385199915925512)) (node (lf 125905692565667) (lf 2105569) (lf 3441023) (lf 792718200033984526)) (node (lf 130304812884109) (lf 13503521126143666995246) (lf 8412616103305648078876) (lf 107762474844186))) (node (node (node (lf 4764852231) (lf 107758448328772) (lf 4764852231) (lf 4764852231)) (lf 1126003273486450842) (lf 70927023808577) (lf 135802839924750)) (node (lf 10404369013426501156891) (lf 15034024080) (lf 3424567) (lf 9395355660)) (node (lf 15503515783) (lf 1099004218327990436) (lf 900814493138354220) (lf 882802288551657486)) (node (lf 11216124826914795126824) (lf 2007219) (lf 8486403086197690269736) (lf 84669777887258))) (node (node (lf 147336437276676) (lf 103915996946589) (lf 1157564759124213952) (lf 76974940848136)) (node (lf 51131384569877) (lf 16711950537) (lf 3162443) (lf 738667309400621068)) (node (lf 1342104577880981538) (lf 8121016361) (lf 1035933477075992640) (lf 120953661784078)) (node (lf 1532083) (lf 16980549813) (lf 7084387488397454164012) (lf 140749300564016)))) (node (node (node (node (lf 1335429) (lf 129757136912476) (lf 1335429) (lf 1335429)) (lf 1564851) (lf 70926889492541) (lf 9298276011418640646208)) (node (lf 10403094675) (lf 581699) (lf 3293455) (lf 103363220307976)) (node (lf 10671571094) (lf 138553499295956) (lf 3244399) (lf 693635708220506126)) (node (lf 33538124849165) (lf 13429788193594314407980) (lf 1135043455203901560) (lf 792714902975676436))) (node (node (node (lf 10000343173) (lf 882802290296651824) (lf 10000343173) (lf 10000343173)) (lf 12953526453) (lf 115457138711704186634747966) (lf 1117019159479058534)) (node (lf 14429642899) (lf 4899528773) (lf 3244331) (lf 792708308590264328)) (node (lf 8412526040113757855906) (lf 1876069) (lf 783713206245113886) (lf 13153894414)) (node (lf 7449485359) (lf 70926084202605) (lf 7084306415907579953182) (lf 129752707727386))) (node (node (node (lf 9740205143286557491204) (lf 1062957271581818948) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 68723839311931) (lf 70926889590897) (lf 12013748250)) (node (lf 102265185861787) (lf 51132995510293) (lf 3440961) (lf 6493947545257412608012)) (node (lf 3288670245) (lf 135255434215590) (lf 1116988374764159022) (lf 96764405612558)) (node (lf 106114751783085) (lf 2056371) (lf 1026913081534218280) (lf 11006427172))) (node (node (lf 95118293082253) (lf 8523341883) (lf 3252619) (lf 630578720930889736)) (node (lf 121506572230805) (lf 1117010369560772760) (lf 3293515) (lf 8117360102938608271372)) (node (lf 1417261) (lf 7584129065) (lf 109960827371592) (lf 1153051255569743886)) (node (lf 33538661720085) (lf 991351) (lf 810743597954924590) (lf 12617236540)))) (node (node (node (node (lf 89070240841860) (lf 901214) (lf 89070240841860) (lf 89070240841860)) (lf 1564823) (lf 139105067180221) (lf 1026930673720262728)) (node (lf 15944596496403) (lf 11953868501719538221060) (lf 3162395) (lf 9127575560)) (node (lf 303139) (lf 53332690001951) (lf 3252619) (lf 846758097832804366)) (node (lf 97318390243469) (lf 16913375460) (lf 9297870667660967264284) (lf 882786895523250196))) (node (node (node (lf 11074117765) (lf 96763332050992) (lf 11074117765) (lf 11074117765)) (lf 12953526441) (lf 140754603131070) (lf 1144052852273938544)) (node (lf 10268893321) (lf 1646789) (lf 3178801) (lf 882780301137838088)) (node (lf 8412526040113757855876) (lf 59930162274341) (lf 1116979578671136798) (lf 15838576654)) (node (lf 12752126127) (lf 70926084202545) (lf 783713204097630238) (lf 792718201510559770))) (node (node (node (lf 92918464454791) (lf 7382745158) (lf 92918464454791) (lf 92918464454791)) (lf 35738221977645) (lf 70926621089857) (lf 13154803780)) (node (lf 15944730714125) (lf 14832803989) (lf 3260741) (lf 103363488743436)) (node (lf 97318121808009) (lf 7584145509) (lf 98965711093812) (lf 107756837699598)) (node (lf 864788446912544912) (lf 9224480056518695862450) (lf 1116985074618597416) (lf 11006754852))) (node (node (lf 94568470151309) (lf 12953575583) (lf 3211529) (lf 9126920200)) (node (lf 103914386137229) (lf 6376087579) (lf 3277149) (lf 882782497476739084)) (node (lf 7315267629) (lf 8121098313) (lf 123154966904928) (lf 90169885884436)) (node (lf 103915996881045) (lf 2089207) (lf 9150620984139798331438) (lf 13153910852))))) (node (node (node (node (node (lf 286727) (lf 140750642741316) (lf 286727) (lf 286727)) (lf 9002857884217955877012) (lf 17249018041) (lf 9298023806540972556346)) (node (lf 1215997190170861574) (lf 96718788228421268288241712) (lf 3244301) (lf 74771488423944)) (node (lf 990878240020267148) (lf 12839366271999406669852) (lf 3178861) (lf 990868890010042380)) (node (lf 7315365933) (lf 7449976939) (lf 1144039659342381156) (lf 120956211920916))) (node (node (node (lf 1409392645) (lf 846766894597242916) (lf 1409392645) (lf 1409392645)) (lf 1515577) (lf 139104127525053) (lf 1144024264971518024)) (node (lf 7822122132367603810436) (lf 125357748953220) (lf 3326235) (lf 6936714436824497684488)) (node (lf 88255274378863047984037892) (lf 1843421) (lf 3416479) (lf 81371242594318)) (node (lf 103915460010125) (lf 69826572574823) (lf 7379472334386467536924) (lf 90170288537626))) (node (node (node (lf 1105927) (lf 1062946276465541168) (lf 1105927) (lf 1105927)) (lf 4094124059) (lf 70927023841345) (lf 135799618306062)) (node (lf 1269787) (lf 876635) (lf 3391797) (lf 74774173433864)) (node (lf 15503532199) (lf 1099008066820260036) (lf 92368641327144) (lf 90164651393038)) (node (lf 62125695688745) (lf 2023669) (lf 8412499016312405999656) (lf 882790195668746266))) (node (node (lf 7379454317793767399558) (lf 139100906021037) (lf 141304224751841) (lf 1466478)) (node (lf 51131384569883) (lf 16711950549) (lf 3227975) (lf 129751768203276)) (node (lf 828759099802173576) (lf 7584145481) (lf 102264245977146) (lf 6308806670)) (node (lf 417827) (lf 16712114405) (lf 7084360466799689891884) (lf 120958090969136)))) (node (node (node (node (lf 9518817198302440767492) (lf 901190) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1515687) (lf 16980598971) (lf 1116998268758130752)) (node (lf 11879456905) (lf 1153027620231151792) (lf 3162383) (lf 9445426594857286320136)) (node (lf 1302559) (lf 139103322218709) (lf 3342701) (lf 9445723834631716569100)) (node (lf 33538393350157) (lf 68726792429613) (lf 136349106503792) (lf 140747421515796))) (node (node (node (lf 4630683653) (lf 90167336222756) (lf 4630683653) (lf 4630683653)) (lf 3825541145) (lf 9445872510601273245884) (lf 1035953266137808996)) (node (lf 7822230220957885309060) (lf 12027736542807803314182) (lf 3326245) (lf 792708305905909768)) (node (lf 125905692598437) (lf 15504023779) (lf 1144001175226966046) (lf 11006148622)) (node (lf 1062952877763625100) (lf 13503584177088541573166) (lf 900805694897848348) (lf 10335338522))) (node (node (node (lf 10134560903) (lf 107759522070596) (lf 10134560903) (lf 10134560903)) (lf 1126004372998078618) (lf 70927023743073) (lf 12013699092)) (node (lf 10404369013426366930962) (lf 14430134419) (lf 3350935) (lf 81373255860236)) (node (lf 8486285992611741450374) (lf 1099008066820014244) (lf 1026916382216585262) (lf 96761721257998)) (node (lf 11216124835161333678124) (lf 2056439) (lf 900812291967615016) (lf 96768029491236))) (node (node (lf 147337511018500) (lf 139100905971869) (lf 1157564758855778496) (lf 7231754255613330292744)) (node (lf 51131384569869) (lf 16711950489) (lf 3195211) (lf 738667311011233804)) (node (lf 1342130966160048162) (lf 6912811049) (lf 105562780860480) (lf 1153042459476590606)) (node (lf 1466531) (lf 16443547861) (lf 9297996777246626889772) (lf 107764756545596)))) (node (node (node (node (lf 1204359) (lf 14764851292) (lf 1204359) (lf 1204359)) (lf 1466535) (lf 70926889361469) (lf 9372062987713613070400)) (node (lf 14161207443) (lf 1613893) (lf 3326223) (lf 107761266884616)) (node (lf 12751986842) (lf 123160135106716) (lf 3285391) (lf 9932275726)) (node (lf 59927477723173) (lf 13429788191944845590572) (lf 1144050654458658936) (lf 792714904586289172))) (node (node (node (lf 11074084997) (lf 8707746005082144538672) (lf 11074084997) (lf 11074084997)) (lf 12416622761) (lf 115457138711704186634616894) (lf 1144040757645934694)) (node (lf 14429642887) (lf 40136939708425) (lf 3260715) (lf 8117450172732132589576)) (node (lf 8412490009117514285188) (lf 7315693637) (lf 900806796556959774) (lf 573454)) (node (lf 61026184060943) (lf 62129856946225) (lf 756691606333358110) (lf 10335666202))) (node (node (node (lf 9740205152082650513412) (lf 120952588042310) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 33539064504365) (lf 70926889590849) (lf 1112485875318915098)) (node (lf 102265051635858) (lf 14832804051) (lf 3178821) (lf 693631315811188748)) (node (lf 2751766537) (lf 135255434215590) (lf 864790094165835828) (lf 882808885621522446)) (node (lf 106114751766697) (lf 1859795) (lf 9150611973642008690728) (lf 120957285662756))) (node (node (lf 774704907479523460) (lf 4228243487) (lf 3293443) (lf 630578722004631560)) (node (lf 103914386186381) (lf 1117015867118911640) (lf 3342667) (lf 792710506539778060)) (node (lf 3288703013) (lf 8121000009) (lf 1117002668415320136) (lf 140746079191054)) (node (lf 93089501971846011145191444) (lf 1040503) (lf 9298023799943902789678) (lf 129754989428796)))) (node (node (node (node (lf 872488965) (lf 17180917854) (lf 872488965) (lf 872488965)) (lf 2023615) (lf 141304224653533) (lf 9150611991234194735176)) (node (lf 46731190542357) (lf 11953940559313576148996) (lf 3195163) (lf 129751499767816)) (node (lf 15235063971) (lf 69825498701855) (lf 3424633) (lf 882786895388639246)) (node (lf 130304007577765) (lf 15906668716) (lf 7379454319987958022172) (lf 882786897133862932))) (node (node (node (lf 13221601413) (lf 1062946276331012144) (lf 13221601413) (lf 13221601413)) (lf 12953526425) (lf 140204511772862) (lf 9372081032898448162936)) (node (lf 10268876937) (lf 13490495625) (lf 3211569) (lf 1062924286098456584)) (node (lf 3154452519) (lf 130307497681061) (lf 810740301567524904) (lf 901134)) (node (lf 12752117926) (lf 8657969261) (lf 9371729702649489375262) (lf 8707655920994969059354))) (node (node (node (lf 92919001391241) (lf 129749754937414) (lf 92919001391241) (lf 92919001391241)) (lf 68723839311925) (lf 70926620958785) (lf 1466438)) (node (lf 33537051025429) (lf 14295802005) (lf 3293509) (lf 107761535320076)) (node (lf 101716168319113) (lf 8121016421) (lf 1116991673299042356) (lf 107758448312334)) (node (lf 864788446912512144) (lf 8121131093) (lf 1144006672785473576) (lf 140748495257636))) (node (node (lf 94568470126724) (lf 12819325087) (lf 3227913) (lf 738665108095483912)) (node (lf 121506572181645) (lf 1810525) (lf 3293533) (lf 8117450174931155845132)) (node (lf 4094009381) (lf 8121098281) (lf 1117015862554853472) (lf 96766955749396)) (node (lf 134702859460757) (lf 2023655) (lf 7084387492795500675124) (lf 120959433146436))))))
set_option maxRecDepth 524288 in
private def p15092 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x231e0bd806e8a33007c0ab89230a32231a4a5c343067e252a4a4c47d090a25224a5c319062e106c16b494982f6232a4a3c0eb05aa22d24a2c2b51275250e43788709283001c156493f883e0e7221bc48b090612e44368436927b001c041493b86760a7a49cc2d5053924de21a8491090a01c249ac1a5113d24ce241807292630cd41cf492f82b20aec02b8519053924b617e84f7094e032a495c4e112531234036492786760ad4490492589c6135a491c33b05760a7a490c29f06a2135c27182ac858300e416f82c080d301a4272491f90da020248ec08710d205ba030c01700c1246e08e816e9233135c17d8476922f0cd4093491589660e240d984ed122700340b7491188ee141a487c16f097613da486c03f00f1242e024888092130dcc1ba8056920f06e40b7490585f213da481c0eb004e01ca480c2d5054123fe28183ac91fb0d4415648fb855a23e61d688f78a0613a2464c01f00d921961c484768a4b012404045238326232a290c0490372020a28ec049010514460db8870800b044445d8005010113d61c381b7075d13ce0038086899f0124241886d010510de041800702dd10d60d98870880b06cc041438585260e1210dc0dd04350a76149829c85430a4c150429b85260a6a14fc293053d0fde1fa840486bf0fdc21b42b187ee10d2157c29505610ab614a82ae83ef0d7c43241e383c607da143c295055909c61388286881f07b420742098a42082225dc4cf097512be26784ae894f133c2534497899e125a276c52509d912a629284a888e7147423944e78a3a139a23bc52308ed11c6291847089e3148c28842c989e60b22277c4f1059113b627782c8899b13d4164447789da0b22104c4cd0411003e23b800e88e711cc007447188e2003a448c29305760cdc01288ec87ff00e4153435787fe0d5a0b4c3ff02d110e615d889087fb0ff421c424f83da093a21fc3fd087d10f61fe843c813307c404c420583d608120a5c3ff02950d4e1ff835286ab0ffc1aa435987fe0d62171c40105c50f461e888c88a33136423e405b8526016a281c5030a3123d61c481890a1923ce21983ae91e300e416c82c185820a9202dc18900b523be0278051044923b614f88d58a160e4a240c4cf090101a6242806c80cf019c0088068827b0b6402282a4826b04f400a813488db11b446a846e893f149424f48eb803602aa36ec6dd0fe603943d548e988fa1216292848491b701141534517803e238227ec4fd0a2e13720e8c28503a1225e20c839483a3007c0ac806f112e0742258c8db0961239e47380ef01ce1b4a473c6e301c61ec2472c41508321dba471c41508322062262c4cf098923860ac887c91bf033c005817288eb006409b405b80560cdc23a405980b6000402c48dd8126033a46dc52309ad092e0f6824a91b305f41ca48d78172029a46ac3e50859103e207824a91a70c9418448d19126141a246c4cf0919233e25885230979233604a80d29197007c03748c9842e0f641aa4385870a0a7a463c01f00ad128e28b84a29137055444d48c3918601ba27fc43b09fd23160f881ef0039230e43383948987140c26148b5805622d2460c01300fd1436013807310ce0e4a21dc5030a1910a61fe843a84cf099c2078428855300e416082a889570474255448f891e148c23d48bf8db603943f344f789ee0b2245ec05708ff147423f452b8922142629285088a5310bc0fc44d189a214ac29448bb85fa044406548b9916601ba26cc52509b122de2718506916b01b414e88b3891a133c27048b189ce147424948af90de0202456c0bf00c1132629084c891571cd408887ac86af051c1ab48a9843a0312215c3fb08550b5e16b83dc8287050c0df48a787f60914215440987f60914204463987f610220fcc1e303f1147e1fe840d087112661ff8498898f148428f423587da08d2103c1eb040d08d60f582350409045e16e84c6822b045410e81168a4f1eb415a87ae89a7038436944cb864e0c5a263c3270629126e1fd83e90476102224cc32f06ad10be2698527098d02ee05d82090996126a215c3e50811086e0728786840707ac10141bd817e01920ddc1bb043606f21e5c517093108060f58200869f10bc1e4842a849b07b4207824c86970fac21683d306910cc61ff814906620d52148c34b07960d3a147c291041a0a3a315c60d0c5611743164505841a086c0b244478c1e18e4223863a87df0fbc1a340a3814611e601d8078870b137c1c284790a0922960d5803d00f5142e28584db8a3a136a451c03b01fe01e2450c03f054d227e01f807a913b067403d4169828e0d620b1c163041e05a244dc029031601bc44cc1cd112f121429284be90fb0ae443e48958782223a449c523096122461498337004a0a7a23ac06f090e11d426d829e911f0cdc1c9488d8912222e28b84fc91130a4c19e8031053d221e011815700ad12e623c84b8910b00c4149829f0252220e26f84ad8a0612b2259c525096522060db808290ff020c434c869096512ae01484ab00dd21f6025805690f70e2c0da816e90f300c40aa833b024d138e29184e290ef0edc1c9487587120e4a265c52b099521ce0ae806290e30134041486f890621b6291848e893b148c24e486b893e21a6292849090cf1434281848a8957049c243835b8a3a12aa0a5c14b06b521961ae83610c490a1e1148251050d) (q (ReplayFast.packedGroup 6 0x4d617e847680b307f42f581350172054402c4a3785f20e2c23b4a3583e207b406b423d87920f4c1a641db83b6077411e816494670d441dc84330c6d28761dc8a1c934b07f409a48838062220a48ac17d122926860cc89a4924f00c449344f5876e13d21fac02f07e9176e0be89a08ba3176c2e849478526251a480c02f1201235646a829e9463109c1d24a2f884e068c1d04a2d856a23f2059c0b3023126e625c89b893530edc1d648738a0e0e5a0fdc181121d030606081fa83d300dc43941e783d2079c01589a91369278e02089e2916700ac45989b694570a4c45a4a29807e01fa513c0f51199289615f83fe90ef063443b4873811e21ca511c2b512c521c60268870944300dc439438586a20e1250fc02b118d28761a885888563022c1584a1b86b612d202ac0f500a925c6012818912e201ba4cec2bb02b2267421c4a19857a228228bc01f0a2e23a449449a78572269a509c08d1269220e441829e80af054c02480231426015a143c2b7050d285e01f82d90549285601d807e942711ec4368404933b26742704a1185f211da473c2b911f91b761c383b30725102e049886a87c71eac08887f483f30f8c0fc435f91ce1b7213ac27506bd080e1f68202835f05740d7427987521144205827885030a0421e4171915e2322067c893093a05c40b682c70016033a507c221037d25ce00f804912e6015a506c33512c50d7e205831f06bd08ee11d8204941708ec1f48202941310841d04a078012020a49bc17b126d2606045898091770b7417848ad806a22b21f3c3e7081121ae08888bb10d6175a134c269051d268e4d181ce940b040c4fc4a0381f201fa500c11d10f511e6078847893fb242c0db89fc93ff10144fec9a3039927e601e89f893f700f40d3807a93f3069c03f49f783660732100c239040127d61c5811d03020eb44f7816e92cf259c04149f3809a23f223ac0bf00cd0046008847492cf125428183ae91f3008c4b342ad91f20ab2275c4eb092e020a4f8c3ad13df12ec28d4353865e0d4a4c0c03300f521f602582b9130221f24f6c1b7113201c24f5c491090a26da252c4a513d312e40b949e781f20ac24f2c2370401278e0fe813293c306b403e49df811a22724eac02b0539146615d80490a310ab602582ac9253064c037492389be10ec1c84501865a0b32184c3091252140248fc9c500e5090e07c831680bf017c12180c491d703a43fb48a981c626d22f8c0e3000917be01f82aa8bdb0b0c05f82f68bd70104475813a847f08fc454828c8bcf00c449145e5812622ea1fbc1110a490fd6074806c87bf065403940a9820202a2119c3df07ed08261fa8233016208222e8c9d50ba20d942e6425f8092247c02b425584aa17c42f582510bdd095612a85ed04b2179a12ac25504be17924eec02b00dd276e211831a800b1274436800493b30124026867092c700ac4b149d7816a00722ebc04d010d0de62eb837893ab0dfc1b486228bb70d9c1be83810bb5274e01588b905391abe02680490d5d27460248056939f0104052492f804a24ba4e6c0931397257c43588ba8baf272c4e6838106e6175a4e6c9cb0bba0dec31949cb86fa0e0c1bb85d486f3272c4e6861d06f218924e6c37506fe187a4e5c5cf0ba20dc42e548af809222ba4e4c193076e0e524e3c0eb136e271644683069387136449c49c1809a0ab225ec17d0366073c25f84bd096621b42798996861b222c18649878066261a4dfc103034201f2143c04d050d26f601f82a4937713f418541fb83f602924dcc38902e526de01380eb00d926d6015806c856300cc03c427984f20ac24d2c029067226924d9c08d00f9234e17c88d287e3044417e83f10101269e14a89a69363067403f441f8652107a4d7c0db02ea01ca44ec03d113926b623f80549313262446649ab807603fc03f491f923e11ea182c2c911160c124d4c473090d21be4378520895f12bc28749a791fa0e1c27744ab830212aa20fc41f062926961c9886790ce01ba496c0931259268e43684bc90f312d41ad887891db0a4c19b83c111d9019600b806487e3125c27b413187e204c247fc11d024d133647f84cc93430e241e08890933f06344cf4945823a00c44a2499f870e244443b48839106049a4bbc17d12ed267624080569337249414f499980620cf415048d7809a0202277c4e709dd0156012829d00aa0b4c46b41318262080a042c1b70109265e1c4817d02dd26560d98993871205ba4b4c0d712d2034a4c8c0f900f121c60db88710926139c47e498f9272135c4c6c86d131706e44384945928a220c43c498984fe035a49cc02f1271261e0448985834a01ea4c1c1b91239260623d897f89c623f24bec90710d221c24bdc3ad12f3140c24a4877867a030e1c38876817b030c05e822492ef0e2444a4975847208124aec95d00e525ce23e8485119125c624384db087125be1c5816e837b00d40de496d812a00d416e80bf014d25ae040886f00d925a613f840e92cf055c43e4965809201524b1c95d00d925860d5803d00fd22ce459890092b7256c438495f822202124aec8b3053d256e248848500dd253601581b3129a21c24acc3f1040d255e0998137068608124aac41f0741254e0c08907871604744834951871613b24a4c9490a2d253e1a288da815f0d440dc82ad116221c2054c0af002602a24a6c491090a) (ReplayFast.packedGroup 6 0x694514460d832606cc49e460b90da22022d2c387076e225a2a5c5a500ea152a230c0f713f1116e0bb8a62868b0d14512444f88b6113c30584510c59113e22784610c2d116e22e845b0892183209dc04103fa04ea468ca4d0921233e15a8870816b03940364099859e02d404c48b7807a26c2253c4a70976237a065c49f0195059e10b820b02ce07aa45ac00310f507be27189c083d707bc0f5803d035604ca447c17b017521f643d81b50f87233c0e646fb83662342332c03f11890db608e802d06d914a60d081088693061405d41e7833e05740f342ab86920aaa274c2510a5209c2198c185149d09ee52f827b000225fc283413782d20d4c1988136821b0434274439587660e5203bc03b00ed198e0d0889e82d705ac243404b8096239a312c04b134d1536011854c8b5f008c0ab887c8b4f012c51689250871016e15a805a8b3f068407b89b28a9b0664037848708fe23e2299c18300960e1c15c8339076623f445b83928a1b0e1c1d685130a2a12cc2738941132512c61a88474894b12bc1c943df80520f7a0fdc38b023a07ea23ac38b13e225ba211c373070223fa05ec33901790e1617e80df048e04741c5817f094a23721b6c1f5025101de0d080768603137c256829b830623fa124c301053508060188200841f144c28a84d909ce0a7c00088fc8403060c52f41e7806e278a0ecc17f0df506be19d838482d7136c150411f8402019a086c503075503ee25883468193109c07d40bd83320e1c1d9850c815b108c07d409f841e1a2202cc1850d29015653c8738802f1744312862106da173a002c01700b2015400240818192033400582c702e50156047805b005601ac037848709b60a7c161854d07f222d404f810d035e0fba002ca8100b2005c002805b017a047a002c05b000a1a7c02d88b5013600ac037848708fe120c271886d0526012453981e701022032002c0ad00b61a7c020802b00de121c26d847f0906016c024805502d61ed4002881a82d7223c3da409f8a66169c0ec85af06ea167a02cc0170492066c02c808f0586153202cca810492066c00b805b005601644e9816b023e1a7c04f8a7288e309b40554249802e02b602d802b00de121c26d83470fb502760268926802f02b40ba809d002e258c19a805b04920574008847484930cec3ed401780b6005c05ec8eb0f15005e02d8a6901b6199433187b514fe057404782c31442019c00b8051049202f20b5c05b0f15027602d8a81013a047e34f802b00da120c271896300b625cc1b189c1101902760568a8100b600ac14980db0d3e01243c58947102a0c9c18b82d3053a135c270886d0902259404e816b08e102b653f805b14a205740568963066a269408f40ad830a0a5c0ba80db015a22d4447896d0f8529460ba8a8114fe016408f48b58fee03bc40a411f80b606143fb405980b600ac149811f12c601b445a8335090e0b4c23f80590d3d047e0fe804100b600ac06d869f023e11f426c829f053a0cd41698a5095070b7420744cb85ba132a056c15d01592a0602d873c8a3b0b0c166420f81d21a520b5c16b0a3902c610780b0941b0e94506831885c30b8416843f9811e0a1e1618327059908be0728004810300ac4e8828707f20202058c20d037d020611780490a3a020409f80b094f303bc3994a3b805603bc51d8277882e234a05dc38b14f102c605882770175283606d8a0c94ff016c0c087da823f00ac08f815113a129f60ae808f07dd23be07988cc85130a244774a79805629ba4f1c1eb03de04ca23ac2c303d10fbe16184748493092406b4055812a015208fc02b134a07f44f1833500360a7c4e784e1017212044b2405983360162056c04103fa26944f1801b023e0fbc0564a75943623fa52fc387066e0ecc46a4a4f946e03bc49944b1896225ba20ac41514e9137619e8a5e879706e4479430b882629d2050c4dd07960282182ca4f09150b26164888b06150a66209838705260c9417c8a11060a141c14c8a7894f710cc4b34919923224e253cc387076a0e4253bc38707660e4253ac3b514a529ce46588e912c926960cd89a494e30e1c1d9889094df06e421bc43700dd24f6037848b090612e4436893d13250b5e16d82d681f703ec18c4a4183fa2902067c247019d276e080831a911f038c3fb440f8202276a13dc3870766223a132c27b04ca103a536c15910f9291e0158929148e122a44cc899125129ae05f82dd05ed220e19d888294d303743c548d98822236227fc4ff0731299e1c4817d11d9299620882d30635298e0da838b023a243a530c4ed0a25297e14f8a5d8a160e5a52dc38714212966208831a839f21ec46781ce81530b74054430d861a137252bc47d09b2179a52ac11f066523661c488d894a70e1c1ca41cf836a05e40e74a51815a006c09d4a49866e00bc524829e949f10ec1cc49979126265a526c4b3132524ee19b8398868f00c449d407781fa01da09cc1eb03de0f341ec8347027128f61a8838b1479292e00d8132815307f405448978322225a43ac17d10e9292626f8a47887625da522c38911fe267e257839691a306341c488d092370a4c4cf48d1947e234448d4a4388760e5a520c09501e6273a06ac0f901a928fe19e818d072528f60da83ac8437086c51e80eb0f6128f610d8778947722340394a31834628c251cc33b023a220a4b7c11d12dd))) (q (q (ReplayFast.packedGroup 6 0x44409f40538cb6014c022821704320c42029c2190416010c06282bd00f201ac1ec8217042a0f6c0f681f102ca0c7c1aa82e305e2046416c80d9020e080c0eb80530546231218fc2170416059415e83d9079a0cb431c8355002d0c4602988c480f301e432242ab842a08640f681f10086046406c810680f3085410c81ed03e200fc3328a13011a01dc4ef889f00f20684155831f0622042408c80d8863f085c10c82cd057e014a155c3d9079a0aaa146c4310892186211bc02505761484248849309b211fc11b829e84f30a542774275837212c2139c95310d21482138c4cf1195094600f8a6c846f0d8c4e84233925e12e424a8510846306dc4ff422d90ea14ac202422b90ea141c287886d091a23dc49442298916089c21d82d314b20e62031c05100c5089e01588b90541084639781b90fb90286017890105aa0282104c04d1459080e10d86e309a61b3a0fcc0370022018a0ebc1f9028a075c2d141f98b4216b41c085b083c7077c0f141f781c61eb20f2c3870c79005e0f280170ba20dac1c185d883cb005c2e8863506de17720efc1f703be188c1b8862083c7078c0f2862f06fa18c20f2c36b06ce18ca0f1c61f0c360d9430e41df86e60ddc31a41d5828a07540eb85d906c2173a0ebc36306f618820eac1450baa18741b7862e828b05140ea83690702186a0eac1450b960d9c2e9414586ba0dd41b985cc8257051409541d38826234a0b5c157057628e20a0c04d056a02ba095c1410039049619e816a82470a4c51b40a38256000c0924077807602344c288a300f611e403c817501b6028c091807682e70e2c4c1412393be048c3ed87b5023a206c410873d101a0e2c02681b902222472091c9df08321f5c3d88389023a091c409817305fa12dc25180cd02221ce203bc08d08f2228c03b87f30f560bec09187f90e661fc449e804d0372124404341b1837211720a5c211043a0a320a3c03109b904fe0dc85bf0b760e9c2de40b181621f6c19d880282470f8c39940b1866e0ce43e940a3811a11e401d807b114601dc4c289df0382026c091834f049a1104051813f029610b420680b10b1e164c233857d0ace045429d831f14161fd4128855c816307041a78441029610b40ba80b103a6051a0a5c3eb07ca07542b48583045206c20a3c3d3081a051c1a7844106960d5c0eb835d0aca15440a5858c83af158c2a78587029709c42688278828f08dc0b4834b0ab60d742ac40b1850607040ef814703aa10b41e980b1141614fc0a583690ab502c6058855e83ab0f941f6855e828f0d3c2208229028e10b41f583e50ad2160c0d8c27104a210bc0fc4147845206c41a78441028e09c412884d50fee13240fc81e3023a264c1c4889310e5051e1e9854102960da42b2413f81460a0c04688a300ee00ec4c2834f088211e412689df0382026c0ea81df03ae051c09f837f0a81051e04d824d03ae0a0c0a3837f0a7d051e201834f07da10b4206814683af0d3c2208567027e1574058c0b1040504fe116813e83ab028c116808d114601dc01d8985069e110423c824d13be070404d823703aa159c09f855c83ab277c0468077046e028c11688a3007626141a7844108f209340e0809b06e20d2c2b18559027f0f8427440a3811a228c03b803b130a01ec4ef80a303ae15bc1a581690ad60d742b640a3811a228c03b803b130a0d3c4ef813f0146089c118822b0406157c2348556827f0d3c2a1854708d215241b8834b0a89028e04688a300ee00ec4c280a30ade077c09f837f0ae1051e196846e827f15bc1a7846308ce11b41e9814b06d215b2051c08d114601dc01d8985069e110423c824d00f611940ea846b08d20454051858f0a7a165c2aa857f07520c7c40e40a3811a028c1bf855281470234051837f0acd028e09f808d08f204540f2827306fe15f429d859304ea14b42638209046614c4051857a824702340918595007601e406d807b0b22051c2a5837106ca16142c58245865e0d5a0a3c08d0b22048c1bf8594824700ec046898513be048c2bc89430b220dcc2c24123811a277c03b803b00f2036c03d89850246152c2c881470b16250c1ae8584828f09140a382c302c9048e50585611286161409180430fa60cdc3ed494380860a4222bc0fd08ad250602488eb804a2672300c38b077623aa034c01f00d227022ffc4d9135906660c1890682d706640b54457835a2852223ca5713a108de11b820284fb09f408c426384c6096c2ff425d84a6098412e8600888710c422384570c2510c6218844284f70ad413d493d852a2542497c177140124ae04a898889df0e2c277804a921311fc26d8909053d04f615e813c924b0aec0024903856a001245dc327117523fe0dc840a91fb012449740e1812603844e548f9870e26a247bc001080921f61dd887c91d70d440da82ac91cf0e1c4e4489b877606dc44d48df836e250a036c02b00da0b7e4c684828087010c16f463f857a285a31ec18914dd185604589e684930cdc1c382930a121364276824914ed018600980608c230b5407589c5120511764f988f708b30ecc1a883870759005600c801500c5112622b8447088b115c22c4443888a111c22b8442888b112422884450c29116622c863e88af1174226845688871124221861088af115c31e416b805605ac0394897805624ac15042df857a0b7c152462d81f2) (ReplayFast.packedGroup 6 0x1f840fa871a81e300ec078807e82d705fc0b5418f831e1bb40c28826831f06040ec4167920213f40b64161831e28ea095c2d50751046610383f306820aa2016c12b02c1003e016811d048e05fc08c8093001d017601e88a503d6059c02e88c488c705ec1134451856a251a1aac1a903fa17aa00ec01d06a911264e184e487b31c341ec8702888f004c4b4443581921f821ecc8f10ced09de24189b681df03bc13b422b84560644353400f801e0b1c4f443d1804210d41ec84928233037c049811d048e11cc25088dc81cf039c08c4225925608921b6c6d5144e1b42032c01300c90b1602682c4868f037c02d40e581ca016a105c4850966082a162c1b9071623ea0f7c17f120d047e4f2811e83970d1c44184d706d207ba068c38902fe072a005c1b3048e0bf4088895f0922127c259800b01a1049e46c8318801b003416284a5024d05b616a83068017002c0b641af806206ba10cc4b3125d072e4cf836c82330e2c17d8247094e0462065c0df0195072601183d0838f05fc1b641c5836a054c0bb8218829b0444072896a829305242da85b9038e170a0a4c1490b6607242db4149838a072c2de401d8292053400e4445917e016a0a7c051029d08ae0cb822a88830f041d98842887f06dc015895a885f26642858a3e885b0cf43e7440d83220382202c02b12b9100e0d18a0882330a5408c426385721802130c26104c50fb6228844487d300ac14f4375857e0dd21f2c11100b50e9e1d381b9036a1d321f1c7ef050a1f8a040c24701010f8624885ff09250f7e4b9806906c6258a1edc15902510f6623f88e087ab060c52243d182ae0aec22343cd81d20f7a1d8c2d511f90ea64dd8900874f20e40d987628473172424c85c682bf0edc0c98231036e000444c401582be00dc0338015047204ca1d1c337100d097e0ac825e87031e0c06e86de832b06844c040298052065403740f581ea132a0e7c28502f2073a0b7c193036618341c48003000205bc434840486ff29d4497437d869a0e8a1bbc27b056a1dec52487c086eb00e4152400990da0e1c23b8009110106be0aa81ae821b10cc1a8810d00950dc615b800481bb037402d436781f204521b0c471014d03f607e89f886bf0ad4533435d81ee0684514435785aa0c1c27d84db12622402197c3b5063f104c27f81d2862306e40c1897c84830e1c120430f8326030c283850f10da12344408001125108de29084950a06124c00f8049071606e415d823712120eb212cc175017508ae0c687e0821706340a9810a81c303840bc87f681970fdc08882fd0126032c24840e182f61b9c0ba81770fb600f4070805b01ee01fa070c73d02ea05ec37381770fb6281440a803d036601fc07e878b01c2206a10dc2bd129d016e02d87a9045605f43da817b0da605e43d584570ef205d44c0868b00421cac0ac821b04b21eba10dc05b0f5208ac0bb87a702fa1ed415982bb04350c06015886712ed08ae3db872b0f5e08ac02d88710f510b661dd815913f90aae0db8433076108ae115852685470eec151425993a2123c12c422b85561b4c16c87b500b61ea43d785170d161cac1e08a25066a08aa16cc05b0f521cac3db82d90f4e253c15988710f5d0b6602d87a9036e0eec15586d302aa00a44fe89ff039a1a2c00384bf144a12a448b42ab857a22843d7805b0f521cac3db835303760eec1a881b70bf50a8e1a881b508e9096602d84350f5108ee4f7887a8437253c3d642198f8624ba094c04913a2123c440410b876e27f2050c1f30141016e02d82c3057a1a2c11d87ac817b227c294890c80b7016c3d6804302161ed412c868b00b61eb43db8039054a08643d381290da61de405e82d90435016e08587b502521b4c02d87ae82530964345872b04321e9c08587b500ee260401987790f6e05d40d0802d023a241c3d584b503ea0d6c0948335067a0a9c3d642598f5e08643d3810b0f6a14cc3db42418766268211dc2190f4e042c3da833d0062055c18085e684331edc3d78351052a042c3da83b3070e277c36987b30e56240c3d6821902ea06e428684cd05720be434588f10f61086608589df0da6240c3d6804506a21ed41d98137031217ca085c7b70e561ebc02682190d16261c369810b0f4e067c1a2839f0f5a149c19a802b1241042e10c868b130e1b4c047872b0f5e01343db802906a2249c3d682bf144a00e4166834106a60a94085817512a606e425a89f506b6139c21189f282171b4c3d983a100f20c3c3dc84210f560d7c08581950b5108663d7872b0f6e085e29088b1009508562138a0c841705ec45a88c68407090431c41f187d208ea05bc0b713ad07b628f83a083cf10441d041e3820627820ebc0a7015607f4085407988820ee4219851f0c4e18dc1b5836f0c7610242ef405380a601e432e4119871613da03cc1f103da086410a811901b201e414986610cbe199c32a82fd09dd01e603c8640837f0e1c27b4147830e047419e83891112051c44284df04b226e20b2c1b90052060421b4107830228e203cc2c307a20f641e6805300f20d3410581070cb604e6047850080f3014c32d81e702ba00dc09c40538cb6014c0218078820f18e40f14079807201e403583d9042e023c15f82cd06aa0a9419182d307f20aac3278215042e06fc51a8219023219241ea8215087e041c335865905f6271a083c6550cce)) (q (ReplayFast.packedGroup 6 0x1ffc3f183270a2205ec248848500e60e0407480c90fdd074e45989b7100a237c3f1418b80de026c035816508e60fcc0b9c17b087d05963f5894d100901be01388f102ca05cc037881682cb013410d816502e703ac4db848310da262c49b87ea82cb205c3eb818b0fcd00e61618139011e03ec0b98375007223c4169806303a6086c166832305ce059440c881707720a320b2c9c705f2059440e41d391e203ec0fd80eb136e12244458277104620740e9882084ef0b7c4db41fb902e000440a4173866a05cc40288b303030fe440b417382720a541fc81730ffe09dc400417387f203ec0478139066a22cc40c8353143904e619a81390ffa22cc40483f908ee203a09cc80b11e220244db84830886203a07dc2c30271024619382bd11e2024416640ef83720a4c4a9818103f6047425a80fb02e60c841ad842301dd130615b893888930a4c0df42458092220424a84c302b20eec122410d870e0ecc086436b877229ea146c28d0b1e0dac2c44277946e09da21aca2d056a112206ec0dd01d210d2050c335014204ca0e2c3b70389116e17d829508b5000e0ac84c1000621f2260c1b5077605640e6887d0982001c45e400f8092003a266c0f70561132624b847a898f0b0c05f803505ba0c9c53588bb093602dc05544bf8fca250434c422f90761ef4117883c8903036c169889687c3012415b83e111ad015e15d805688f70a4c482417d85fa0e240be81b3122a243c24884f284bf284412f443b92821dfa0e1c2b7004a0124121828b05a6104414e84df09ae138421d886d0902020c4e881c31275097e283825e863f0cdc18f4031856a00c2067c179019e11ea25ec11d132912de347800b0d91033e0d980ce82af10640ab44b18312230a254c3bf063d0a6e0c6811d0536286c4ca4391803e148c0ac88e913a1097e20983bf0721008614187830fc6008412f42918be224ca125c1a51365072e1e184bc83370a4429c41838336092a018c389066e00c40c1811d03962352253c46b0ff912963c28783013a1df2251c7e50f9e02743f144a18f0a09fc3f840ed8ffa1f543c280ed0fe111ce3c186df004e11ca24cc08b0d6100262788008889b03fc15843f380021fa20f2c04b10b100060dc81e50312000c000844c86c7068c1b1420792b2081c1f985ee8333066437742118d3e084434c4437909a1fd43cf8829086e1f1a1eac19105b10ce619e8999032e29720abc3390046055c1ea448f906e06c441840b381e602ca069c62d01a502060718080841f0ad41074099802602620d7c3bb035d11fe28f831488ef082c3f2406f902a01bc3f3439793d61482138c1b904e100361c3802306720ecc0ab8397001a244223ac5af0fc911ce401806f0fc509062d78241101911c60878a2707c911be04689be88db009415d83da833306e443f8198815b0cac056446b836e1444234c97908b1119e1c388ed112a000430585068433086424843e38d2e200c08587d2877b201c1de83e2882b103420a43e3836e1a5c40387ef12160f8c20689a2885f0edc21744659162242a0f0c695140a1a42057c04d015d050e0a181e088bf06dc22e42c587720b12107c337041d0ab629987d284230e1c1d982110572117a108c35108be14cc10882ac88bf1a4413a867c888b082c3f14385870a016a1e9c1290fc50f2619d827e858f0f9402d82fd0889092e12581e081db065c16a80ed058d0df6005805a84630cf411840758bd216ac03a855a851703e418c428987222994150421d843a283a13fc1ef1436071a044c0890cc5092e145828882530554094416582ca1f62004c86d001108b60d9822d10e904a608e817710f9035e0ac80d6813326ac501809881af008409440d381f222dc0d288c101a625a406b827f04960f241e9837c88ab06e44af41dd89ae24020a1c14303b9111e07c8991088e0c62229c38b07e1113e17c827887970e2c1e5444d91a2020a225c3e50a4905961c58164888721b40dc8a07146d050e2828142886f0a54007407d834a261403e803b021102ce05988ee861b0c3415042c788320cf44cc843709be0b1c52144379376266220ec8e50eb5057e44787a480df064c0af806e835f0ad40d74363883a0e82118c9231201057e0af848a841706dc1c5817b041610dc248836283170eec0c58155046108a615a898e83ef08a44ee415f8a06057a038c0710dbe07dc3f740b3925602cc520442f870e10ba1d6c33712ee06cc116c22d0a0e001c4cb436380022202194c3730489021614984431215002600484f506420212122c17b13ed018e24c824500c502de00d80b6861f0ca4541415f876e0e1c0db830f02be0d8c1d64445810a110e24b81be860b00ac0c9830512510bb617382ed137902060c280808863038c46443ed8416144a1d7c8af119503be1c581b912a627bc1d7402980522234077417f823a0e2c0dc817f121d0956227825507da117c229863a87db095422786130896183a1efc3510bf50ea61dd8a3c86cb01ac22242a382ee0a8a05bc013016d0cfe19f8a5486830b744ed41d78082075a167c2b907bd0aae1498918839f0ef40e742a9877a0aaa146c5750aee0d942b940b7859e02dc171428391562002130c01314950956227862b0c52113430441eb83d60954130860304ae181a12ec431051a110c1f684550c2d07ae141825d04a9002e0bc800a83b3) (ReplayFast.packedGroup 6 0x20437b405980b2000436d806f012a000436c892f0966144c1d486e0812b0254000821b0dbd0256000838b08f6125c4c586e080df0004374405980021ba403781b900021c2404a835101f61c4c1dc805880df01bc000844f0dc101be00080a50dc2000407d86eb052a0be403740a5800219b204ac00113b219d438484eb009502461c5847a80df0ee41c58a61079501a6107845880cb0cdc53b405983720e2c4bd898a80a706e4028c4691315011e15a83510589009e04a80f30182089200dc049036e259a000c001008e009c3c6801b011e0fbc0a88a7d008e0144029884f00b220b2029c01b011e0fbc0a88a7d008e01443ee80911009011e028801b004e014c04782c30f12200453e88ad0fb2011c493880a80a7009c02987850036023c1618a7d115a011c3fe87d5005603ba029c04d0036009c02980fb0f1e201c53e89270fbd014e02980650036023c16180270f061294481815d033e07e2032c0530036023c161806f07dd014e21983b906a2006c07d82c3004e0d4c0298a7d047a0ff431b40538f060ad43104051803603ec0478027008628941a980690f1e28743c2401b816a006c029805102a2019415a8091015e1f72048c2b5020d019602c882d04162092028c0530122006c02882c3017e00d40de80650032029c03580171416029405580bb01b60b4c19a833b1456051415a882501520dec0c789ec814f031c053833503a9029e14b80bb016607fc169834d06c2029c13783a4818f0ccc19a80bb01660b4c06380a6816700ac14b82a1044e13842468a1f094602ca063c26f04da0e8205dc0a5090202aa028c2c302d20d6402881bc8037006c05ac053004e02d44a6815e816b009c3cd81410f29006e029801b111e02a64a6880e8037006c3f587e10692014a00dc0b50586024402980bf015229040d4806b00360b4c1aa81d70686019405b82f505e20cb4204401b83fa006c09d833508c5006e05f801b0032273c0de80db02a226d451588970916130c19440b58122014c05f80a914820d9405a835505a628ac4da8483056a08ba05ac0bf148202a4029833506ca288c3f24091816a06243f48091111e014a05ac05301760242059c17b0fd5024602987eb148e2082040c511092a140c1d44053804e010402980810086082c4024081804e1e0c3c5878d068a226c3be405382de009c020c77f00861f8a000c0010166010c048808100a604e402080b5108a20dc3df80f501d2210205ac0b30086024401c81388167024401380010f150246048821b0086009c3be804104e604e2048c091027208dc020409180a6016c09c804104e204e40208027012202d405985210926139c025879c816b04e402082730fa502460c287ee81030104122813880a7014c09c8041016a0fdc17e8491092e121426c80810526232c4da81bf02ea038c3fb839f066a0aec1f44081827202d4048804300a61fbc1fb84910966127c0888080816b04e4020805310de10c43fa409180a6031c09c8027022a1e24063806b020a009c3c083f70922127c17e8111003e038c14880cd04b6095c129859d0b3208d42cd4053827201044378101016a0c9c04881c10272010401380530f1219441fb82fd092e09cc3be813d0f060a4c4da81bf01b61e2c4a58a30820302d4193809100860b74187834108fe109c06381150272012402081011002201c141880308660e1c29783f08203249409c40b58272007c05a80410202204c149804908a5040608080430272007c05a87fe820304e400f80b5020102460488139003e02d408080430ffe287c3f34101804e1e1a048c06b020202440b24101864e0b74080831682cb04e4020802702ca1e4c128879c82cb009c50f877e827304e434c4001800201020a6c8710d6504e60268041029a124c2738a2d02721a5a0a6c98b008104e601380430d1103a61c584c90a41027e21383408083010440b881d0d4201a419380f505ba11c40b883af01b60c6c02d80e30ff20624213882080d3009c3c64041804e1e3440786a1013e01a4074880500b6010404a82cf01b60f8408788cc81d3201428c87dc813f1a8400f8049029a2072034c02700861e3202cc33b095500e64928802804f009c01c880f00b22084034854d0fb901a601c8027101e016415c882107221fac1b88805057a04f446d8817066a03ac4b9806906d223d202cc039101e009c15c804900b2201428c82cf08a225243ee80e9102e1fac0cf87f9064e085202cc06b04361f74443847d090a26dc1e688170ff228bc0484039804e085c02c80270072202404f8a2f0fe204e4248848507ea0f343fe813d0fa904e62908026813f090440687d512e204f43fe4059804e09143f28217004d00e61cb802780721a8401380010d3d009e01c86990272009c04d81650d3628bc04f81730922121402c807282e7262c350416584ee1a8209cc6a100d61a4c0b985110d2e12440488485136e1a6a06ec299000903264068229100501b63ea87db0fbe1f6414a838704bd00e601c8a2500da203c40280c908a20602064ca2502c901b601c806d144a03240a0844481931ff444787e480db289403687fd0002203412c839e80db023c161806d00df05a41a885730b020dcc2c4406d811e0b0c033837905de0b3201cc139007201bc0b2833500de074c0c580c902e61f9c19380dd00d90326013809b00d6)))) (q (q (q (ReplayFast.packedGroup 6 0x25c17040178356277c02e80af12aa10a401e88a5140a26ac5018079051e06ec10d8113002e229c0a4828307ca11b440e4017815e06ac4b088a50116281419389ab007a280c4ef805d12aa0a3c06680b3084a0f7416b80790436033c04c801d002e0bdc1598255004211b4411401785ca017c00b40cf85a20bcc02f8260819b10041118213043e0f1c1e783fb040a031412782f3062607aa03cc1bb0fc201e43298657019619a203cc0b300f2032620d83a0816704dc19f407992aa1fb416b839f064e0d0c18a82cb026e1fac03c83b9107a06e41ef40af801a277c3f388a50116003434d80a90436003423687fe8153003440b4095901a011c4ef8095011627ec3fb808b0152228c30a82b101b602bc42387bf0f3223fc42240af86fa206a054c00d1029025602389df001a025443186c3108211940f24095808e277c09e80250d760ad404a40258fd20ae4012887110a9009601283db104102560a686ca808f011c00086e6808f011c048c00d00021b8a023c001008e1b6c054806f036e011c10d81bb0a22125428183bb015e02441a882a9012902be49f835307bd0246288849309ce00041048704808f01bc048821b0002067c1fc89550cde19c4023867881230004374821b000202bc048846d04c61bf2048c0010de2024437940af83720e2c0cf821712aa0124000870906d61c2a048c2bb015d01f600086d900fa024431f800d0fad02463ee87d50fa6233c3e7407d8fb600343eb87d9049606944aa846f01f20e840f687df0fba1f4402d8115049a0f9421982470b81004e04689850026092c0d2898713be050c135826500fa02cc0ed8221012102ce10e809184fa036201fc3510bf100b64758852801b00fc0068091016600b402c80cf0d3225043fe40598d261f8c2d387e4807f0324006802d007e1a4c15c87e4807f02cc04883b300b200fc06682a7066a08b2067c0b308d60242064c02d0166024400680c90086033c0d887e4819f06dc22e869901ae1e12066c00d012202cc01682b3057a032606487e308be1ff2064c24909ca082425f400d816602441c3802d00b201dc4ef800d05660af4252806d0556016c2cf822901d9003602c808d012202cc016850100b202344ef838d00ee03341c3800d05260a5c0718a1103ba1292006c059017a277c006806d8d2e0ab43fe400d80b202344ef838d00ee033417c803f054e227c19a817500da003410840918166016404880e10fd2031c4ef87db01920a5c01f82bd054e0cd406740e1812202cc02c80e10fca01dc4ef8a130496069425287d50ffa036c405833b05f2079c09540e181c2085c05940e1812202cc01680590d3e1a4c03b8a130d121a5c1148698812302cc01680ef01c21a7c10d869d01e6125c04840f3805a02cc288869881c302cc485849309ce03bc23682d90096038410d87fc81df02cc01680ef0d22242c24984e700961f52078c219121503be09480b2810b0f8c48d80850d2103a63f687df02161a8a071c293070e0cf450886910faa1df426b84c0817b01dc04682ff0826106440387fb0b3e02f2067c05900ee023417f8803017a0d7407440cd85fe1f6440d881f0f120e1c20983b50462200401f82a7017a0cd41ae80d10fe902460488696816b0ef43f140b38166201402c80b50fba277c3f5802d0d4203344a08820819b016405a87dd019a1e3407e87f9005a1a844ef87eb0166201401281ab12c203c406d805b02b20aec06789d0819b016405a87dd13be1fac0598805005a0ec435040b58166201401681c90d4102ce02c82ff007e010c15e82a70f1a0cd405987eb011a277c5098501017a1f74410882306ba104c06887f88167203c01686a100860f443c6402d80b2022c4c082c302ea02cc016880f104206ac0d689870fba1fe40dd87eb036625144028043059a04643c6832d03ea208c1e285f4805b02cc02c802d101a013406680b5086a233c06340cd81660164016880d009a03341618981011628941ba80e313be04b409787e903760d4c033814f036e0e2c1a883bb05d608e447d83830bf9038e059802d00861e2c066805913021f6c07187e9034203a613f87f681c702cc01687db05462032016c05900660b0c4c0808b035606b44c380e301d202d41668a2506ea0cb4176828f07360ba40308067005a083421e825d0fda0a8c3ef40e981c601644c3898103560a5c46784a281c701644c081ad0356033440587d50fe212841c581ef008612ec23d80b4819b02cc161805913020cd445080c101c60334406880b035606b417c87d502fe1fc2071c05905860cd445080b50166260441081ab06761f72066c04d00b20b0c19a88a1016a02cc4c08435119e031c0d589870945031e3f480770f1502d6059805913021ff440188050356261c3e982a30fc502ce161805901660cd445080b501830a4c14a87fc816b016416180b3066a228405a80c1066e2002060c2c3066a22840458501130205d41c38a110a0e0c2c1d140b580b20b0c059833511420cdc40240b380b20b0c045850100b20ac406d898102ea02d4059829510160cbc40840b58562036c4c08175103a12a441140b3870e01644c081750dba141c2788a11101606e422c40a980021b8202cc0010dc20004374805300b10196032850b0871029e00086de80b3000402c86e6814b014c338405980b2000437240958002) (ReplayFast.packedGroup 6 0x8402882b101b6004c03680470c7e0b0c08a83e50102024c03e8831074e21aa03ec07d1009020600780810f761f2423587c48103022c04087cd056a14da040c98102ea022c0dd8081036e14d2040c00f06ee1ef2028c05b00da020434980130042011c17e8081022218fc007838d01060e1c34b808505262814028869481071a84040c01305fa044401080470c7e01b4007838d0a4a032c24b808101061f8c3f78a0507c5020e224800e810318fc00787eb12822012036c04700360cac010808d059a0acc23789df0026003c1c6863f01f6016c06080b100da00bc14f84d7093a04d42f2838701be1fe2036c06d001d006e0238021001e0e3404082970036277c0468059022a0f9419b819a80b30c9c043401b80260204017800f0526011c0108083070e0c9c00d87ed076a01641f2805b00a224b409a87e101b6141c26b8a05085a0a2202cc0830036011c0078081052e008430a80588037003c041838701020a4c0238021071a0edc0db8095086623cc00d85130a1213b443b841505fa016c30a81e0812b003c041838701020a4c0238021002602543fd809707ca014204bc083001e0edc02383270102008430a86a30386204204ac00f140a040c15880e88107020c040800f0fd6208c3ee83c30df5020e0238021001e0e3401e87eb064e020c08783e501aa090c1458a0305b6099a041c00f1046011c0108a050ff20a140e54081812a020c0238021001e0e3431f80790fa6281405a87e30562185406d8080812b020c023802113be18fc3e94083808e008431f809500f20484010800f071a020a04ac121008e0084007863f07f201b60368804810f11bc04684468107020c15883e30042011c31f87e281070084023863f01b603e43f18081802601f60db805b08161ff203cc047004218fc402406f801e0cf418b82d30726142c4cc404780de011c010800f071a003405487e710320e1c1db81b7086623cc00d851b0d36125c40489810562175c13483e501ee0d3c3f988e3050a186414085f680df02a4023806f001e00343f3845f101101be196800d0042011c00787e7101206dc026835108b20ad40dd85150a361ffc273849714320abc0438353063a17e2023c0470042277c00687d70152003c299800d1011015e2578398808f008404689df001e003402b8047130202a43eb881902ea01e4404405780ae003c00680fb0a020af436282b304021ada02bc00d01f61aa2029c17504f620ea028c05b068e24b2018c24305160b4c20883388013003c52980090a0d005e026802f002d00960db800f00020144370402180021ba4010800f0002009423586e0804b000400780530de50086006800100421b8a00ec38700390086012806f000203ec018802100ae04f436c4031801e0094037800101f60292012c0010dd20fe4000866d0062009202bc00f00021b7c2d386e08063003c000810d0dc1009600086ea803b0d4410783aa802f28b419b82b51335004e00086cf00fa009403e801d002e00c4009809d0f09005e31f801700ad01f603e81c1003a003c31f843b0f0501f63c6801d001e1a2431f861501820b1a03cc3b504e9017e01e8a028027004c0074017801e005c3d040578c7e1e42018c77d004b277c3bf401d801a1e1a00bc3110f39004e01887a4801f003c0dc801700260c9c02f8025003a01e403e804900ae02340418491096607bc3f08103084e0c6202bc07900ae004c00b8121001e017c012801d03c6228c04087e107921dfa040c3271146078c31f81a5049625541d0839f028610941898203047e0d3417983d702960b8a03ec69300ee11bc06986890d3a0e1434a407980ae003c00b811d125e05dc43c4057803a004c00b800f0c7e017c012869700920f4c31f812100ee11bc0698783086e0e143f7400f80be004c00e80170c7e003c04686a1100a015c3f5400f80260c9c00e863f00be009400b81e31146111c35087f90f1a0304007805a80bf004c00e808b050d004e012801d002e003400989870fce02a415188088027004c023c00d0d35004e054800d008e00743f38025034a004c1d0404781e2005a012c00d102a011c3f4802501022082012c025003a217c35f81b701160ac44f388a301b6216c3e589cd0f4500960238017004a20fc078885e804b011c00e863f0049017607f84ca808f003440a801d0c7e11bc3fb81c1002e208406383c9100500760068001003a1b8a010c0210cd9007600e83f9002e01bc000866d000200862d786e0803b01bc00b80010db608cc370401780fa011c4ef803d012a22940d5896100ba022c0578a05064e26ac5018955051e032400b805f0166008400e405f819a190a010c017114a277c0458693015e06ac4aa88a50116281419380170d2a258450289df051e00f40d581bb14062294045836703da12dc12a849b114e04cc0a4811b07ca073c36340178356277c0578a0512aa00f40dd8a0312c2005c09b83670fea07b41f2813f0ff1007616b8314802f02bc0d580c913be00f40d588a5011602bc1938961140a26ac501805d12aa0a3c06680b305ae0c544ef805d015e00f40d588a501160c9c4b08a051356280c4aa828f019a02cc16b8425002e07c44ba8020802f277c02e80af007a06ac452808b064e258450289ab1406255414780cd01660b5c21283dd003a005c106842b018a008616582f6803b)) (q (ReplayFast.packedGroup 6 0x6b40d580a7011600cc0ba801900b20afc51280630582022c0538049003201641a882b101b603bc1038074803304743f0833b00320ad40778884807b015c06784750079015e094803d83560092001c2bb00050066451847901a6039c0594011803202840084013800202f40098099007a00944ef8461001e01b42d2850709c6012c020403d817a004c04c803d0b3e0714007403d817a0264000815700d9004e02d8001017a0bec04c862500810006004863f012a000431f8057007a040c2ed838700b21f841d98012807b18fc04a805f00ae00f40ba8a70807b01fc01e802480bf0ecc0008387001218fc02b8095112206340074057817a0262000c00108de0022000c0bd0002015c02f819700f209ec05440798002017c0cb8a7100ad017e00080bd01da14cc03c40018002277c05e809d014a169c0114057800202f402f8533008d0006046889f02ea277c03b82bd0c7e140450c8021000202bc04980c9066a0ed402b81c6817b03dc07c80c301e601dc4c0819d057e228419a8297011614040368025018a02f406840c3801e03dc15f88a1066a26040ba80c30a0e13c407ec3a9008103e61588981034e1334081819500120104007805b08b6009207bc98102ea025413d804081e718fc00440f186a628ca000c001083903be00081d881db0004341405580020152074c0010c99038e00086cc81c300043b540df80021da206cc0010ec1035e000875281ab000439e40d380021d42067c0010d01033600087288197000439240c980021c8a063c0010e29031600087168183000438e40b58002191a059c0010e5902be000875a815b000439040a980021a1a053c0010e8502960008744813b000433f409b80021c6204cc0010cf9025e0008740812b000439a409380021dba048c0010e3d021e0008726810b00043b8408380021d52040c0010eed01f6000873e80f700043b6407980021d62037c0010ead01b6000873280d300043b2406580021d8a02fc0010d090166000874c80a700043b3405180021cea026c0010ebd0126000874e808f00043ae404180021cda01dc0010ee500c6000867a805b00043a5402580021cba011c0010e8d00860008748803b00043ba401b8002192a00bc0010c9100561dd800f80021cc2006c2c3011e29f40f4815d006e067c00c8183002a255a005c17b04760ea2004c7390003002c0008009001e0034430846b10ad0006007801d0036005c005800900021c441db83ac803b005c0058009001e000447887110cea04f408586ee8037029c00bc009103a005c0058009001e0e1c1db863f064e006c3fa8103140a0ac435586b9031a01ba00dc63f00122004005800f0322002c00781b7070e225428384f111f2143c26283b708ce0dbc0e640178016002400780170fea0f54005800f0012012431f802c802f002c004800f140a005c417863f0046054c429833d0535005e081800b001e0edc48584910a120c9c093400b8042002400e800b064e005c3cb80ff0061005e0108009003a002c00d863f106a003c00b883c8043002c1fc801d001618fc00d8009001e1a7440085a71015007600480010e12013400480010016006c007801d0e0204f40cc401d8282006e00480010e221fac0058009001e217431f846f13be214c3fa882f056a051a009c1871121002e004800d10250026009801b0092003c475800b0012010c00687fe801700240108013003626ac0ba82d900120084009801b01ea112c24884b3135605d4021800f0016007425e882a803b004c00d8941001d002e010800901ea010c009801b0092003c50288eb00361f2400588488037002400d801d0002010c36f401d80360004374800f0526004c024838707e2006c00680010dc6002407a805a8037002404d80770082002400d84710026149424884d90872003a00dc00900ee00343f340138036004c004800f008601dc00e80ff01ea0ac435a868d0d5a0e1c14986af07e1007600d800900ee010c01d8013001e003424c88431066014c03d401b80260024007800d0002010c00d86f50e1a19cc37f80fb0e1e0ecc219801d0e0d006e00980010cda002407a80010086026c0078287022a023c1b686f10df20bf414981bf092e1152009c0090086004c004809101ea003c006800108e200941ec86d7052605f2009c009001e0034009801b008e11ac4254047801203fc158869680370034428844d0d79004e00983e5022a0704007800d0036011c22086c5011614ea023c05d0011006e004805d003500c616e8316803706dc007800d00d22022009c009001a03d423c808b0d350026010804700a21854004863f0d2e008402380130c7e00240288059001e0e3400d88310572123a00dc0130012129c007401380f2002602380510042016400487eb0042011c028805900121f94009800f0042011c028801b0656016405680090fc20e1c018828b0822185403286a48027011c0108051001e00f4501817504f50026023802100a2006c195828b082202b402c8615001e004c1db806d038600240ba805f045501b6023801b06560084028824305a6003c21783b705161044056800902ea0644501803d104d004e009802f0042011c00d832b00a2090c169861500da0d7c007406d91fa1b02028c0470042004c007806d0c7e014415882c3022a0f9406d808100fa0a4c1c4892c80fb) (ReplayFast.packedGroup 5 0xc40b34021803a014400080170122021c01080e30006004c065402180be03ec0668087016a0084006809b015a00a4060802d86c6068c1fe80f1073d008606e80ca803b0144000801d018a025402f82f90042038c158803101b605b427c812305260be4432803a80430b5407580d5006601f200ec0510002031400180e3003a019402c89b70916120c25c83a7071628dc0bd8912803b000c07182d50089000602880410042001c15e806301c6000c50c800100be022c4c0801d025e22740dd806706a60ba4018807d0026035c0da803e803b01f40018013005a007415180d6803b000c009802d0196001c000805f0116286415e808901f6047c3fb8353069600740fa8351082e1812000c00300f600040704063800e0024169804585f2031401889c68043001c1ba809900be01ec15e82a5008a16bc010400780fa001c0318099008204f403c406391e2001e0038063012a010403a82b707f2026203ac04100fa000c071802b07f2026402584e5064e01d2031c095000e0bfc00a80e300c601f200ac9030081001e04a800f000e024c06a8015018a0f0419b832703ee036c47a4093800e038c06a808d802601f200ac00f002a038c06a840d031a01b45028024802b05ec00740078082000c071800f056a01f400a800680ff01040078025012a06bc03e40798b5e009203ac48509b20fa44ea833505a60e7c4d7831680c7000406a405780fa014417c805680bf014417c809900fa015e13c804080930bfc0ba81a300aa247a01ec32b081d00ce17c8387052600ac23d8a5b0592123426b8073071e0a82003c38b036a0d44003401f803e0262005c00301a9001e005800711f500c6028803100fa010404b80330006038c01e800f07da03f201ec00301c60a5407d8403013201b400f833080670104018809700fa0be406a8033001e03ec3128098806701f402082950026038c52d84830a0e0e1c1db819311ce148c1c9830301320cd44da82c307fe0252018c32500a100660218094800701f400189870132000c0468935012a006400189df00da05ac01240198006261c03b859f08de006401880c9018e0bec13c80ac8033000c4c380990006023449a859f08de018c04a40038006017c012803d001e000c0dd80191302054c0bb81630b89000e01e8033001e012422b806d02f2000a024c961003206ec007805700ea04244aa804880eb281402b803d00660314031c00900b60e2c15d82aa80bf06d4007405788c200640dd800f00da06d40bc83bb0bc50126147806d012e06d40bc82850bc100f600c8981013100ce01e8033001d00f610d80948033015c00c40338252009200cc03d0092))) (q (q (ReplayFast.packedGroup 4 0x1e0008043012a001c196800305fe0004006801100be00d405f82c30116038c0158055136a122444580d50062014417c8309060e1044169839d074217b41788335080e02dc09880ba8017002c071401180060cb428e805e801b003404c80fb0002001c02180d508420e840d4807e801b015c00140078002001c03b80fb01c602644b8800980320002003c007011a038a003c001008602540c48301001d000e0048003000e0044006800105ba010c20f801d81b2240c06f400d802201f400180010086003404c80390006003404c800101ea0c9c021809f0082012c2728485012a016c454806c8023003c03e800300020b7419380d502f60eec04f841f00da003404b81d1013100362638000800f01f4004800300020c9c1c3800706820ecc208800d003e12c2006c00105ba00f426340078012000c0008189000e104408b4007800601ac00080f50086001c287848d13ba01c2003c3870729000e071805d00030004003800880030144000801d0042000c04a400580be03ec034806501d2003402380a5005200b4037400385f2000c071800501d600bc16a803100920d5a002c00301c603ac02f808f05f2001415980fb006600dc0ae81e900ce02e400881750c220c9404b403381d60b54012812501a9000e02f82f900060ac44ef80db0162) (ReplayFast.packedGroup 3 0x3c0478a7d00ce22b40188005073e0e840ad804f00560cd41f3841107d6006c1a683d705c60bd4169830c801b003c001805f0586000405f8035000e010c00b808f14fa019c03088ad006205440ad8169009e006c0068005800a013200dc001006a000c17f801700aa039400d8026801b00ac00080730916121c24484ad09b6222c00682d3015607cc24d81df080a028c15a8022803b0004021801d01ad00660bd80090056006403e8025067605541bf401980120a4c001805f000202fc0038097003201b40b08050803301f40008a4100b603f41c582fb14c100461df83370006104c182400d853a0c1c15a82f900a5)) (q (ReplayFast.packedGroup 1 0x25a000c00300be0004021807700260ac44c080810106019404280db02ea0f1418f40058016000c02f82c3000202fc0038043002e006400e800d02ea) (ReplayFast.packedGroup 0 0x1c002800101c6000c004838d0029000e0038005001e000407180090022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15092 : (runProg 6 (evenMask 217) (s15092,get4 s15092 0) p15092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h80 h85 h102 h103 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s15092 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z7448 u16 16) u80 80) u111 111),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1354,(R u121 (R u91 Z3041 91) 121),Z5596⟩,⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R u91 Z1597 91),Z3359,(R Z6736 u71 71)⟩,⟨Z716,Z2335,Z3749,(R Z6996 u111 111)⟩,⟨(R u21 Z1101 21),(R u52 Z2666 52),(R Z4889 u8 8),(R (R Z7191 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z7486 u16 16) u80 80) u119 119),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z1390 91),Z3199,(R Z5779 u120 120)⟩,⟨Z485,(R Z1737 u38 38),Z3445,(R (R (R Z6791 u16 16) u80 80) u119 119)⟩,⟨Z883,Z2398,Z3861,(R (R Z7044 u71 71) u99 99)⟩,⟨Z1135,(R (R (R Z2803 u102 102) u117 117) u120 120),Z5082,(R Z7255 u119 119)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7675,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z1427 91),Z3264,(R (R Z5970 u16 16) u80 80)⟩,⟨(R u108 Z607 108),(R u108 Z1859 108),Z3547,(R (R Z6854 u99 99) u119 119)⟩,⟨(R u91 Z964 91),Z2584,(R Z4787 u8 8),(R (R (R Z7081 u16 16) u71 71) u80 80)⟩,⟨Z1201,(R u52 Z2872 52),Z5257,(R Z7341 u119 119)⟩⟩,⟨⟨⟨Z189,(R (R Z7835 u111 111) u119 119),Z189,Z189⟩,Z1515,Z3284,(R (R (R Z6330 u16 16) u80 80) u111 111)⟩,⟨Z678,(R u108 Z2200 108),Z3641,(R (R (R Z6937 u16 16) u80 80) u99 99)⟩,⟨(R Z1037 u116 116),(R u52 Z2650 52),(R Z4836 u8 8),(R Z7134 u71 71)⟩,⟨(R Z1253 u120 120),(R u57 Z2950 57),Z5420,(R (R Z7423 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z7455 u16 16) u80 80) u99 99),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u27 Z1377 27),(R Z3100 u116 116),(R Z5734 u120 120)⟩,⟨Z391,Z1634,Z3376,(R (R Z6749 u16 16) u80 80)⟩,⟨(R Z720 u80 80),(R Z2353 u38 38),Z3811,(R (R Z7004 u99 99) u111 111)⟩,⟨(R u21 Z1105 21),(R u37 (R u21 Z2710 21) 37),(R (R Z4894 u8 8) u120 120),(R (R (R Z7197 u16 16) u80 80) u111 111)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7526 u111 111),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u27 Z1395 27),Z3206,(R Z5847 u120 120)⟩,⟨Z508,(R Z1762 u97 97),Z3489,Z6800⟩,⟨Z908,(R u108 Z2473 108),Z3880,(R Z7052 u71 71)⟩,⟨Z1139,Z2815,Z5097,(R (R Z7295 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7695 u119 119),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1476,Z3269,(R (R (R Z6110 u16 16) u71 71) u80 80)⟩,⟨(R Z639 u5 5),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z3566,(R Z6877 u111 111)⟩,⟨(R u91 Z977 91),(R Z2589 u116 116),(R Z4796 u8 8),(R Z7089 u71 71)⟩,⟨Z1210,(R u121 Z2931 121),Z5335,(R Z7360 u119 119)⟩⟩,⟨⟨Z193,Z1540,Z3303,(R Z6476 u111 111)⟩,⟨Z688,(R u108 Z2262 108),Z3649,(R (R (R Z6944 u16 16) u80 80) u119 119)⟩,⟨(R Z1041 u116 116),(R u52 Z2654 52),(R Z4846 u8 8),(R (R Z7142 u71 71) u99 99)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R u121 Z2976 121),Z5438,(R (R Z7431 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z7460 u16 16) u80 80) u99 99),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z1381 91),Z3158,(R Z5748 u120 120)⟩,⟨(R (R Z400 u71 71) u80 80),(R Z1658 u80 80),Z3384,(R (R Z6779 u16 16) u80 80)⟩,⟨Z739,Z2368,Z3818,(R (R Z7029 u111 111) u119 119)⟩,⟨Z1110,(R Z2774 u38 38),(R (R Z4899 u8 8) u120 120),Z7205⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7643 u99 99),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z1403 27),Z3211,Z5854⟩,⟨(R u27 Z518 27),(R Z1791 u39 39),Z3517,Z6823⟩,⟨Z927,(R u121 Z2529 121),(R (R Z4747 u8 8) u120 120),(R (R (R Z7070 u16 16) u71 71) u80 80)⟩,⟨Z1148,(R Z2831 u39 39),(R Z5179 u120 120),(R (R Z7301 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7757 u119 119),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1501,Z3273,(R (R Z6176 u16 16) u80 80)⟩,⟨(R Z644 u5 5),(R (R Z2112 u97 97) u109 109),Z3614,Z6905⟩,⟨Z989,(R u52 Z2600 52),(R Z4821 u8 8),(R Z7112 u71 71)⟩,⟨(R Z1227 u8 8),(R u121 Z2938 121),Z5379,(R (R Z7400 u16 16) u80 80)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R u27 Z1554 27),Z3317,(R Z6722 u99 99)⟩,⟨Z702,(R u108 Z2271 108),Z3665,Z6972⟩,⟨(R u21 (R Z1066 u5 5) 21),(R u52 Z2658 52),(R Z4856 u8 8),(R (R (R Z7165 u71 71) u111 111) u119 119)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u121 Z2981 121),Z5462,(R (R (R Z7435 u16 16) u80 80) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7478 u16 16) u80 80),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z1385 91),Z3178,Z5752⟩,⟨Z455,Z1726,Z3417,(R (R (R Z6784 u16 16) u80 80) u99 99)⟩,⟨(R (R (R Z775 u71 71) u80 80) u111 111),(R (R Z2379 u102 102) u109 109),Z3824,(R Z7039 u71 71)⟩,⟨Z1114,(R Z2779 u38 38),Z5060,Z7235⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7650 u119 119),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z1423 91),(R (R Z3258 u111 111) u119 119),(R Z5869 u120 120)⟩,⟨Z565,(R u52 Z1828 52),Z3524,(R Z6843 u111 111)⟩,⟨Z933,(R u52 Z2554 52),(R Z4778 u8 8),(R (R (R Z7076 u16 16) u71 71) u80 80)⟩,⟨(R u21 Z1164 21),(R u52 Z2864 52),Z5224,(R (R Z7306 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z7784 u99 99),(R Z166 u8 8),(R Z166 u8 8)⟩,Z1507,Z3279,(R Z6274 u111 111)⟩,⟨(R (R Z670 u69 69) u109 109),(R u108 Z2154 108),Z3633,(R (R Z6932 u16 16) u80 80)⟩,⟨(R u52 Z1008 52),(R (R (R Z2645 u99 99) u116 116) u119 119),(R Z4832 u8 8),(R (R Z7119 u71 71) u99 99)⟩,⟨Z1239,(R u121 Z2943 121),(R Z5408 u120 120),(R (R (R Z7406 u16 16) u80 80) u111 111)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R u27 Z1571 27),Z3326,Z6730⟩,⟨Z706,(R u37 Z2278 37),Z3742,(R Z6980 u119 119)⟩,⟨(R u21 Z1097 21),(R u52 Z2662 52),(R Z4866 u8 8),(R (R Z7173 u16 16) u80 80)⟩,⟨Z1330,(R u57 (R u27 Z3015 27) 57),Z5567,(R (R (R Z7442 u16 16) u80 80) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z7450 u16 16) u80 80),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1355,Z3052,Z5606⟩,⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z1606,Z3372,(R Z6737 u71 71)⟩,⟨Z717,Z2345,Z3756,(R Z6999 u119 119)⟩,⟨(R u21 Z1102 21),(R u52 Z2667 52),(R Z4891 u8 8),(R (R Z7192 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z7488 u16 16) u80 80) u119 119),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z1392 91),Z3200,Z5780⟩,⟨Z498,Z1758,Z3446,(R (R Z6792 u16 16) u80 80)⟩,⟨Z898,Z2435,Z3866,(R Z7047 u71 71)⟩,⟨Z1136,(R (R Z2804 u102 102) u117 117),(R Z5084 u120 120),(R Z7262 u99 99)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7676 u119 119),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z1428 91),Z3265,Z5988⟩,⟨(R u108 Z611 108),(R u108 (R u104 Z1862 104) 108),Z3550,Z6871⟩,⟨(R u91 Z967 91),Z2585,(R Z4788 u8 8),(R Z7083 u71 71)⟩,⟨Z1202,Z2874,(R Z5264 u120 120),Z7350⟩⟩,⟨⟨⟨Z190,(R Z7840 u119 119),Z190,Z190⟩,Z1518,Z3291,(R (R Z6338 u16 16) u80 80)⟩,⟨Z679,(R (R Z2222 u99 99) u111 111),Z3642,(R (R Z6940 u16 16) u80 80)⟩,⟨(R Z1038 u116 116),(R u52 Z2651 52),(R Z4843 u8 8),(R (R Z7135 u71 71) u119 119)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u57 Z2955 57),(R Z5427 u120 120),(R (R Z7424 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z7456 u16 16) u80 80) u99 99) u111 111),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z1378 91),(R u57 Z3118 57),Z5735⟩,⟨(R u104 Z392 104),Z1643,Z3378,(R (R Z6764 u16 16) u80 80)⟩,⟨(R Z721 u80 80),(R Z2354 u38 38),Z3813,(R Z7008 u99 99)⟩,⟨Z1107,(R u37 (R u21 Z2716 21) 37),(R Z4896 u8 8),(R (R Z7199 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7529 u119 119),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u27 Z1396 27),Z3208,(R Z5849 u120 120)⟩,⟨Z509,(R (R Z1763 u97 97) u102 102),Z3491,(R Z6801 u111 111)⟩,⟨Z909,(R u104 Z2475 104),Z3881,(R (R (R Z7053 u16 16) u71 71) u80 80)⟩,⟨Z1140,(R Z2827 u39 39),Z5122,(R (R Z7296 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7735 u99 99),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1495 u85 85),Z3270,(R (R (R Z6112 u16 16) u71 71) u80 80)⟩,⟨(R Z640 u5 5),(R u104 (R u103 Z2044 103) 104),Z3572,(R Z6881 u119 119)⟩,⟨(R u91 Z980 91),(R Z2590 u116 116),(R Z4797 u8 8),(R Z7092 u71 71)⟩,⟨Z1219,(R u121 Z2932 121),Z5376,(R Z7367 u99 99)⟩⟩,⟨⟨Z247,Z1542,Z3306,(R Z6654 u111 111)⟩,⟨Z689,(R u108 Z2265 108),Z3651,(R (R Z6945 u16 16) u80 80)⟩,⟨(R u21 Z1043 21),(R u52 Z2655 52),(R Z4853 u8 8),(R Z7160 u71 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u121 Z2977 121),Z5441,(R (R (R Z7432 u16 16) u80 80) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7474 u16 16) u80 80) u111 111),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1382 91),Z3172,(R Z5749 u120 120)⟩,⟨(R u1 Z411 1),(R u37 (R u1 Z1666 1) 37),Z3385,(R (R Z6781 u16 16) u80 80)⟩,⟨(R (R Z771 u71 71) u80 80),Z2374,Z3820,(R Z7030 u111 111)⟩,⟨Z1111,(R Z2776 u38 38),(R (R Z4900 u8 8) u120 120),Z7228⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7646,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u27 Z1404 27),Z3219,(R Z5857 u120 120)⟩,⟨(R u91 Z544 91),Z1818,Z3519,Z6826⟩,⟨Z930,(R (R Z2537 u97 97) u117 117),(R Z4758 u8 8),(R (R (R Z7071 u16 16) u71 71) u80 80)⟩,⟨(R u21 Z1151 21),(R u52 Z2860 52),Z5194,(R (R (R Z7302 u16 16) u80 80) u111 111)⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),(R (R Z7761 u111 111) u119 119),(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,Z1502,Z3274,Z6188⟩,⟨(R (R Z666 u69 69) u109 109),Z2117,Z3615,(R (R Z6917 u16 16) u80 80)⟩,⟨Z1001,(R (R (R Z2641 u99 99) u116 116) u119 119),(R (R Z4822 u8 8) u120 120),(R Z7115 u71 71)⟩,⟨Z1228,(R u121 Z2939 121),Z5403,(R (R Z7401 u16 16) u80 80)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R u27 Z1564 27),Z3321,Z6725⟩,⟨Z703,(R u108 Z2272 108),Z3666,(R Z6973 u99 99)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R u52 Z2659 52),(R Z4863 u8 8),(R (R Z7170 u71 71) u119 119)⟩,⟨Z1307,(R u121 Z2982 121),(R Z5499 u120 120),(R (R Z7438 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z7480 u16 16) u80 80) u111 111),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1387 91),Z3192,Z5774⟩,⟨Z459,(R Z1733 u38 38),Z3432,(R (R Z6787 u16 16) u80 80)⟩,⟨Z830,(R Z2381 u102 102),Z3825,(R Z7041 u71 71)⟩,⟨Z1132,Z2797,Z5062,(R Z7236 u119 119)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7654 u99 99),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z1424 91),(R Z3260 u111 111),(R Z5870 u120 120)⟩,⟨(R (R Z588 u16 16) u44 44),(R u52 Z1834 52),Z3525,Z6845⟩,⟨Z934,(R u52 Z2557 52),(R (R Z4780 u8 8) u120 120),(R (R (R (R Z7077 u16 16) u71 71) u80 80) u111 111)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u119 119),(R u52 Z2866 52),Z5230,Z7333⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z7788 u99 99) u111 111),(R Z167 u8 8),(R Z167 u8 8)⟩,Z1509,Z3281,(R (R Z6302 u16 16) u80 80)⟩,⟨Z671,(R u108 Z2155 108),Z3635,(R (R Z6934 u16 16) u80 80)⟩,⟨Z1021,(R (R Z2646 u99 99) u119 119),(R Z4833 u8 8),(R Z7122 u71 71)⟩,⟨(R Z1250 u120 120),(R u121 Z2944 121),Z5409,(R (R Z7408 u16 16) u80 80)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R u91 Z1580 91),Z3351,(R Z6731 u71 71)⟩,⟨Z707,(R u37 Z2285 37),Z3745,(R Z6983 u99 99)⟩,⟨(R u21 Z1098 21),(R u52 Z2663 52),(R (R Z4872 u8 8) u120 120),(R Z7186 u119 119)⟩,⟨Z1345,(R u121 (R u91 Z3029 91) 121),(R Z5577 u120 120),(R (R Z7443 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z7451 u16 16) u80 80) u119 119),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1356,(R Z3075 u44 44),Z5645⟩,⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z1621,Z3373,(R Z6738 u71 71)⟩,⟨(R Z718 u80 80),(R Z2350 u38 38),Z3799,Z7000⟩,⟨(R u21 Z1103 21),(R u52 Z2670 52),(R Z4892 u8 8),(R (R (R Z7193 u16 16) u80 80) u99 99)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7503 u99 99),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z1393 91),Z3201,(R Z5783 u120 120)⟩,⟨Z506,(R (R Z1760 u97 97) u102 102),Z3447,Z6794⟩,⟨Z905,Z2438,Z3868,(R Z7050 u71 71)⟩,⟨Z1137,(R (R Z2805 u102 102) u120 120),Z5086,(R (R Z7263 u99 99) u119 119)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7679 u111 111),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z1429 91),Z3266,(R (R Z6042 u16 16) u80 80)⟩,⟨(R Z612 u80 80),(R u37 Z1883 37),Z3551,(R Z6872 u119 119)⟩,⟨(R u91 Z970 91),Z2586,(R Z4793 u8 8),(R Z7085 u71 71)⟩,⟨Z1206,(R u52 Z2877 52),Z5313,(R Z7353 u99 99)⟩⟩,⟨⟨Z191,Z1530,Z3294,(R (R Z6340 u16 16) u80 80)⟩,⟨Z680,(R u108 Z2258 108),Z3644,(R (R (R Z6941 u16 16) u80 80) u111 111)⟩,⟨(R Z1039 u116 116),(R u52 Z2652 52),(R Z4844 u8 8),(R Z7136 u71 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u121 Z2973 121),Z5431,(R (R (R Z7425 u16 16) u80 80) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z7458 u16 16) u80 80) u99 99),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u91 Z1379 91),(R u121 Z3132 121),Z5737⟩,⟨(R u104 Z395 104),(R Z1655 u80 80),Z3380,Z6767⟩,⟨(R Z723 u80 80),(R Z2355 u38 38),Z3816,(R Z7025 u119 119)⟩,⟨Z1108,Z2753,(R Z4897 u8 8),(R (R (R Z7200 u16 16) u80 80) u119 119)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7537 u99 99) u119 119),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z1401 27),Z3209,Z5851⟩,⟨Z510,(R Z1787 u39 39),Z3495,Z6819⟩,⟨Z916,(R u108 (R u104 Z2478 104) 108),Z3883,(R Z7056 u71 71)⟩,⟨Z1141,(R Z2829 u39 39),Z5151,(R (R Z7297 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7736 u99 99) u111 111),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1498 u85 85),Z3271,(R Z6132 u71 71)⟩,⟨(R Z642 u5 5),(R (R u104 (R Z2063 u102 102) 104) u120 120),Z3575,(R (R (R Z6886 u16 16) u71 71) u80 80)⟩,⟨(R u91 Z982 91),(R Z2591 u116 116),(R Z4803 u8 8),(R Z7108 u71 71)⟩,⟨(R Z1224 u8 8),(R u121 Z2934 121),Z5377,(R (R Z7368 u99 99) u119 119)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z1543,(R Z3314 u120 120),(R (R Z6716 u16 16) u80 80)⟩,⟨Z690,(R u108 Z2266 108),Z3661,(R Z6950 u99 99)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R u52 Z2656 52),(R Z4854 u8 8),(R (R Z7161 u71 71) u119 119)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u121 Z2979 121),Z5443,(R (R Z7433 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7476 u16 16) u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z1383 91),Z3173,Z5750⟩,⟨(R u65 Z437 65),(R u37 (R u1 Z1672 1) 37),Z3388,(R (R Z6782 u16 16) u80 80)⟩,⟨(R (R (R Z772 u71 71) u80 80) u111 111),(R (R Z2376 u102 102) u109 109),Z3821,(R Z7037 u71 71)⟩,⟨Z1112,(R Z2777 u38 38),(R Z4901 u8 8),(R Z7229 u99 99)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7647 u111 111),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 Z1421 91),Z3233,(R Z5863 u120 120)⟩,⟨(R u91 Z554 91),(R u52 Z1821 52),Z3521,(R Z6827 u119 119)⟩,⟨Z931,Z2541,(R Z4770 u8 8),(R (R (R Z7072 u16 16) u71 71) u80 80)⟩,⟨(R u21 Z1152 21),Z2861,Z5197,(R (R Z7304 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z7766 u119 119),(R Z163 u8 8),(R Z163 u8 8)⟩,Z1504,Z3275,(R (R Z6234 u16 16) u80 80)⟩,⟨(R (R Z668 u69 69) u109 109),Z2135,Z3616,Z6920⟩,⟨(R u52 Z1002 52),(R (R Z2642 u116 116) u119 119),(R Z4823 u8 8),(R (R Z7116 u71 71) u119 119)⟩,⟨Z1229,(R u121 Z2941 121),(R Z5404 u120 120),(R (R (R Z7402 u16 16) u80 80) u99 99)⟩⟩,⟨⟨Z287,(R u27 Z1566 27),Z3322,(R Z6726 u111 111)⟩,⟨Z704,(R u108 Z2273 108),Z3668,Z6976⟩,⟨Z1095,(R u52 Z2660 52),(R (R Z4864 u8 8) u120 120),(R Z7171 u71 71)⟩,⟨Z1324,(R u57 (R u27 Z3003 27) 57),(R Z5517 u120 120),(R (R (R Z7439 u16 16) u80 80) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R (R Z7481 u16 16) u80 80) u111 111) u119 119),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u91 Z1388 91),Z3193,(R Z5775 u120 120)⟩,⟨Z460,(R Z1734 u38 38),Z3441,(R (R (R Z6788 u16 16) u80 80) u111 111)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2389,Z3854,(R Z7042 u71 71)⟩,⟨Z1133,(R (R (R Z2800 u102 102) u117 117) u120 120),Z5071,(R Z7248 u99 99)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7655 u99 99) u111 111),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z1425 91),(R (R Z3262 u111 111) u119 119),(R Z5871 u120 120)⟩,⟨(R u108 Z600 108),(R u108 (R u104 Z1855 104) 108),Z3545,(R Z6846 u119 119)⟩,⟨Z935,Z2560,(R Z4781 u8 8),(R (R (R Z7079 u16 16) u71 71) u80 80)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u119 119),Z2868,(R Z5231 u120 120),(R Z7334 u99 99)⟩⟩,⟨⟨⟨Z173,(R (R (R Z7789 u99 99) u111 111) u119 119),Z173,Z173⟩,Z1511,Z3282,(R (R Z6310 u16 16) u80 80)⟩,⟨Z676,(R u108 Z2156 108),Z3637,(R (R Z6935 u16 16) u80 80)⟩,⟨Z1027,(R u52 Z2648 52),(R (R Z4834 u8 8) u120 120),(R (R Z7128 u71 71) u99 99)⟩,⟨(R Z1251 u120 120),(R u121 Z2945 121),(R Z5412 u120 120),(R (R (R Z7409 u16 16) u80 80) u119 119)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R u91 Z1585 91),Z3352,(R (R (R Z6733 u16 16) u71 71) u80 80)⟩,⟨Z714,(R u37 Z2291 37),Z3746,(R Z6992 u99 99)⟩,⟨(R u21 Z1099 21),(R u52 Z2664 52),(R (R Z4885 u8 8) u120 120),(R (R Z7188 u16 16) u80 80)⟩,⟨Z1350,(R u121 (R u91 Z3038 91) 121),Z5578,(R (R (R Z7444 u16 16) u80 80) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z7452 u16 16) u80 80),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1358,(R u108 Z3097 108),Z5661⟩,⟨(R (R Z326 u5 5) u39 39),Z1628,Z3375,(R (R Z6739 u71 71) u99 99)⟩,⟨(R Z719 u80 80),(R Z2351 u38 38),Z3810,(R Z7003 u99 99)⟩,⟨(R u21 Z1104 21),(R u37 Z2703 37),(R Z4893 u8 8),(R (R Z7196 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7513 u99 99),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1394,Z3204,(R Z5785 u120 120)⟩,⟨Z507,(R (R Z1761 u97 97) u102 102),Z3449,Z6795⟩,⟨Z906,(R u108 (R u104 Z2472 104) 108),Z3875,(R (R Z7051 u71 71) u119 119)⟩,⟨Z1138,Z2811,Z5092,(R (R Z7293 u16 16) u80 80)⟩⟩,⟨⟨⟨Z88,(R Z7685 u119 119),Z88,Z88⟩,(R u21 Z1455 21),Z3268,(R Z6104 u71 71)⟩,⟨Z618,(R u37 Z1885 37),Z3564,(R (R Z6876 u111 111) u119 119)⟩,⟨(R u91 Z971 91),(R Z2588 u116 116),(R (R Z4795 u8 8) u120 120),(R (R Z7086 u71 71) u99 99)⟩,⟨Z1208,(R u121 Z2930 121),Z5334,(R Z7357 u111 111)⟩⟩,⟨⟨Z192,Z1535,Z3302,(R (R (R Z6342 u16 16) u80 80) u119 119)⟩,⟨Z681,(R u108 Z2261 108),Z3645,(R (R Z6943 u16 16) u80 80)⟩,⟨(R Z1040 u116 116),(R u52 Z2653 52),(R (R Z4845 u8 8) u120 120),(R (R (R Z7140 u71 71) u99 99) u111 111)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R u121 Z2974 121),Z5432,(R (R Z7428 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z7459 u16 16) u80 80) u99 99) u119 119),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u91 Z1380 91),(R u121 Z3138 121),(R Z5747 u120 120)⟩,⟨(R u104 Z398 104),(R Z1656 u80 80),Z3382,Z6778⟩,⟨Z724,Z2367,Z3817,Z7026⟩,⟨Z1109,Z2771,(R (R Z4898 u8 8) u120 120),(R (R Z7201 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7559 u111 111) u119 119),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z1402 27),Z3210,(R Z5853 u120 120)⟩,⟨Z511,(R Z1788 u39 39),Z3496,(R Z6820 u99 99)⟩,⟨Z922,(R u121 Z2516 121),Z4251,(R (R (R Z7068 u16 16) u71 71) u80 80)⟩,⟨(R Z1146 u85 85),(R Z2830 u39 39),(R Z5153 u120 120),(R (R (R Z7298 u16 16) u80 80) u99 99)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7739 u99 99) u119 119),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1499 u85 85),Z3272,(R (R Z6174 u16 16) u80 80)⟩,⟨(R Z643 u5 5),(R u121 Z2106 121),Z3613,(R (R Z6902 u16 16) u80 80)⟩,⟨Z985,(R Z2593 u116 116),(R Z4820 u8 8),(R (R Z7109 u71 71) u99 99)⟩,⟨(R Z1225 u8 8),(R u121 Z2935 121),(R Z5378 u120 120),(R (R Z7399 u16 16) u80 80)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z1545,(R Z3315 u120 120),Z6721⟩,⟨Z691,(R u108 Z2268 108),Z3663,(R Z6954 u111 111)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R u52 Z2657 52),(R (R Z4855 u8 8) u120 120),(R Z7162 u71 71)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u121 Z2980 121),Z5452,(R (R Z7434 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z7477 u16 16) u80 80) u119 119),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z1384 91),Z3174,Z5751⟩,⟨(R u65 Z447 65),Z1712,Z3390,(R (R Z6783 u16 16) u80 80)⟩,⟨(R (R (R Z774 u71 71) u80 80) u111 111),(R (R Z2377 u102 102) u109 109),Z3823,(R (R (R Z7038 u16 16) u71 71) u80 80)⟩,⟨Z1113,(R Z2778 u38 38),(R Z4902 u8 8),(R Z7233 u111 111)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7649,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z1422 91),Z3234,(R Z5865 u120 120)⟩,⟨(R u91 Z558 91),Z1822,Z3522,Z6842⟩,⟨Z932,(R u52 Z2553 52),(R Z4774 u8 8),(R (R (R (R Z7073 u16 16) u71 71) u80 80) u99 99)⟩,⟨Z1158,Z2863,(R Z5204 u120 120),(R (R (R Z7305 u16 16) u80 80) u119 119)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z7782 u99 99) u111 111),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1505,Z3277,Z6248⟩,⟨(R (R Z669 u69 69) u109 109),(R u108 Z2144 108),Z3632,(R Z6930 u119 119)⟩,⟨(R u52 Z1005 52),(R (R Z2644 u99 99) u116 116),(R Z4827 u8 8),(R Z7118 u71 71)⟩,⟨Z1238,(R u121 Z2942 121),Z5405,(R (R Z7405 u16 16) u80 80)⟩⟩,⟨⟨(R Z294 u69 69),(R u27 Z1570 27),Z3325,(R Z6729 u119 119)⟩,⟨Z705,(R u108 Z2275 108),Z3670,(R Z6977 u111 111)⟩,⟨(R u21 Z1096 21),(R u52 Z2661 52),(R Z4865 u8 8),(R (R Z7172 u71 71) u119 119)⟩,⟨Z1328,(R u57 (R u27 Z3012 27) 57),Z5540,(R (R Z7441 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z7482 u16 16) u80 80) u111 111),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u91 Z1389 91),Z3198,Z5776⟩,⟨Z472,(R Z1735 u38 38),Z3443,(R (R Z6790 u16 16) u80 80)⟩,⟨(R u65 Z866 65),Z2392,Z3860,(R Z7043 u71 71)⟩,⟨Z1134,(R (R (R Z2802 u102 102) u117 117) u120 120),Z5078,(R Z7252 u111 111)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7657 u99 99),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z1426 91),(R (R Z3263 u111 111) u119 119),Z5872⟩,⟨(R u108 Z606 108),(R u104 Z1857 104),Z3546,(R Z6853 u99 99)⟩,⟨(R u27 Z941 27),Z2574,(R Z4786 u8 8),(R (R (R (R Z7080 u16 16) u71 71) u80 80) u119 119)⟩,⟨(R (R (R Z1200 u71 71) u85 85) u119 119),(R u52 Z2870 52),Z5234,Z7340⟩⟩,⟨⟨⟨Z184,(R (R Z7794 u99 99) u119 119),Z184,Z184⟩,Z1513,Z3283,(R (R (R Z6314 u16 16) u80 80) u99 99)⟩,⟨Z677,(R u108 Z2158 108),Z3639,(R (R Z6936 u16 16) u80 80)⟩,⟨Z1029,(R u52 Z2649 52),(R Z4835 u8 8),(R (R Z7132 u71 71) u111 111)⟩,⟨(R Z1252 u120 120),(R u57 Z2949 57),(R Z5414 u120 120),(R (R Z7410 u16 16) u80 80)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R u91 Z1591 91),Z3353,(R Z6734 u71 71)⟩,⟨Z715,Z2329,Z3747,Z6995⟩,⟨(R u21 Z1100 21),(R u52 Z2665 52),(R Z4886 u8 8),(R (R Z7190 u16 16) u80 80)⟩,⟨Z1352,(R u121 (R u91 Z3040 91) 121),Z5587,(R (R Z7447 u16 16) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15092 ok15092)
