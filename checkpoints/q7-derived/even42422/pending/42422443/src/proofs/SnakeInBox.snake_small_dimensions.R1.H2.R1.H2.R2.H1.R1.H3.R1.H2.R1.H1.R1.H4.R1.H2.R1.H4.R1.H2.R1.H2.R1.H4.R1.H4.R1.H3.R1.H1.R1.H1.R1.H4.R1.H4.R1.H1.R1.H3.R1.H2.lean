import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s31937 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277083) (lf 57349) (lf 57349)) (node (lf 10625756967207516209176) (lf 139651063988344) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557187741) (lf 16577593424) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890928797) (lf 114361826410556) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 110512261177481) (lf 3490133) (lf 110512261177481) (lf 110512261177481)) (node (lf 22542605918217) (lf 8412426949922274918424) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 1112511167039520838) (lf 1630403) (lf 1630403)) (node (lf 1035953273856082082) (lf 7674728330355460833316) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1204243) (lf 116561319952468) (lf 1204243) (lf 1204243)) (node (lf 11745419407) (lf 1008893185466564638) (lf 11745419407) (lf 11745419407)) (node (lf 14027432077) (lf 7674737322161552801800) (lf 14027432077) (lf 14027432077)) (lf 1007667)) (node (node (lf 88521223397517) (lf 107213927415852) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515699) (lf 846751500763291656) (lf 1515699) (lf 1515699)) (node (lf 1761367) (lf 107761669537806) (lf 1761367) (lf 1761367)) (lf 16980598973))) (node (node (node (lf 1335443) (lf 3424553) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624773784) (lf 1144000076923781148) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9298023808194401697964) (lf 792721503333777440) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69825364418591) (lf 7231862351899992031258) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 774704907479523460) (lf 3490145) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11342749833) (lf 6641539521041959993372) (lf 11342749833) (lf 11342749833)) (node (lf 98530627489893313900199942) (lf 8117197971152999383048) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 8117504237917893689392) (lf 1892455) (lf 1892455))) (node (node (lf 14429659287) (lf 1035935126880305176) (lf 14429659287) (lf 14429659287)) (node (lf 11216124835161333678120) (lf 9298113870836938735660) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6375989263) (lf 107761535320076) (lf 6375989263) (lf 6375989263)) (lf 8389599349)) (node (node (lf 1302559) (lf 1035935128759353396) (lf 1302559) (lf 1302559)) (node (lf 4362543157) (lf 806234502648332300) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 7231862345302922264590) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114816703))) (node (node (node (lf 13221798021) (lf 3277117) (lf 13221798021) (lf 13221798021)) (node (lf 55528894308389) (lf 1144008873016803372) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325087) (lf 1112496871106445348) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918370892693662) (lf 8191291202118238208026) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 113811198828687) (lf 3539315) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538124849165) (lf 9297933718055750565916) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512069) (lf 108860778528776) (lf 13490512069) (lf 13490512069)) (lf 876643)) (node (node (lf 12416458905) (lf 1035935127148740636) (lf 12416458905) (lf 12416458905)) (node (lf 864788446912512144) (lf 900825486107148352) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 123709085573265) (lf 7231844329804901122060) (lf 123709085573265) (lf 123709085573265)) (lf 991351)) (node (node (lf 86441664369572064459407374) (lf 1135014321366990912) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1531963) (lf 9530433550) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 87971265249306) (lf 1794139) (lf 1794139)) (lf 3326211))) (node (node (node (lf 13355901063) (lf 3211591) (lf 13355901063) (lf 13355901063)) (node (lf 1368103) (lf 1135023663994601556) (lf 1368103) (lf 1368103)) (node (lf 106115691323553) (lf 1112496872717058108) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321377) (lf 8117450185926272122912) (lf 15101321377) (lf 15101321377))) (node (node (lf 88520417976457) (lf 3359103) (lf 88520417976457) (lf 88520417976457)) (node (lf 11879686285) (lf 8264898036627138740254) (lf 11879686285) (lf 11879686285)) (node (lf 14027399305) (lf 8117288043145546956808) (lf 14027399305) (lf 14027399305)) (lf 8523751471)) (node (node (lf 981871590655615122) (lf 878300894658461736) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447589) (lf 806221308240166920) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698602707) (lf 7305757406889440149516) (lf 14698602707) (lf 14698602707)) (lf 16980599003)) (node (node (lf 8191210140627843104918) (lf 117660831383638) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064438813) (lf 16577232932) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846119067) (lf 122056528871456) (lf 16846119067) (lf 16846119067)) (lf 3260685)))) (node (node (node (node (lf 286727) (lf 3490079) (lf 286727) (lf 286727)) (node (lf 106113677910169) (lf 756690508969213980) (lf 106113677910169) (lf 106113677910169)) (node (lf 103916399599773) (lf 14898937907) (lf 103916399599773) (lf 103916399599773)) (node (lf 9298167940976811344028) (lf 114362363281476) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 7379454317793297612932) (lf 3539287) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 31338833158153) (lf 8264916047727113371672) (lf 31338833158153) (lf 31338833158153)) (node (lf 55531042054213) (lf 999913478498795600) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876195) (lf 8191246171619522560036) (lf 1876195) (lf 1876195))) (node (node (lf 14161207443) (lf 126456924602470) (lf 14161207443) (lf 14161207443)) (node (lf 26941189365801) (lf 9371720700947792756776) (lf 26941189365801) (lf 26941189365801)) (node (lf 1810637) (lf 8191345235418162102280) (lf 1810637) (lf 1810637)) (lf 2056437)) (node (node (lf 121506572230797) (lf 900827139535339566) (lf 121506572230797) (lf 121506572230797)) (node (lf 2023609) (lf 891811141637423112) (lf 2023609) (lf 2023609)) (node (lf 12618104422856248672278) (lf 122055320911886) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980549853))) (node (node (node (lf 1089541) (lf 3309873) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 1134993977180651550) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 882793495881351200) (lf 4362592303) (lf 4362592303)) (node (lf 105785658228184424395685918) (lf 7231916395095520575514) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 918828892453707908) (lf 3391845) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 6789194545579406164104) (lf 8486213928416270598172) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8486466157489772093634) (lf 5903597689503081414664) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15503777959) (lf 8117450201319434911804) (lf 15503777959) (lf 15503777959))) (node (node (lf 7895918115861830975622) (lf 1144021517937393688) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97318524526737) (lf 9298167914032467279916) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027448463) (lf 122055186694156) (lf 14027448463) (lf 14027448463)) (lf 8389566565)) (node (node (lf 52229017165847) (lf 1144021519816441908) (lf 52229017165847) (lf 52229017165847)) (node (lf 4362543129) (lf 1112492471449255948) (lf 4362543129) (lf 4362543129)) (node (lf 15101255833) (lf 7231916388498450808846) (lf 15101255833) (lf 15101255833)) (lf 17114833089))) (node (node (node (lf 4764803079) (lf 3408193) (lf 4764803079) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 98965711093812) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 990882085961695268) (lf 17114325151) (lf 17114325151)) (node (lf 53332690051105) (lf 7305649331493499338784) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 927837191354318991) (lf 3424633) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1450157) (lf 9371756723147742019612) (lf 1450157) (lf 1450157)) (node (lf 114912455614601) (lf 5903651732698609958920) (lf 114912455614601) (lf 114912455614601)) (lf 15369609389)) (node (node (lf 32437673631771) (lf 1144021518205829148) (lf 32437673631771) (lf 32437673631771)) (node (lf 483379) (lf 1008916275747618888) (lf 483379) (lf 483379)) (node (lf 941365585509941392) (lf 6493992581253686394892) (lf 941365585509941392) (lf 941365585509941392)) (lf 2089207)) (node (node (lf 88521357582479) (lf 1035937878545055816) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685107355) (lf 806241099852414990) (lf 12685107355) (lf 12685107355)) (node (lf 6241869851) (lf 107762474844186) (lf 6241869851) (lf 6241869851)) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 3457353) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342766243) (lf 125353990160484) (lf 11342766243) (lf 11342766243)) (node (lf 12953559225) (lf 891820490371940420) (lf 12953559225) (lf 12953559225)) (node (lf 1843421) (lf 8191246169420499304480) (lf 1843421) (lf 1843421))) (node (node (lf 114909770817677) (lf 107212585435160) (lf 114909770817677) (lf 114909770817677)) (node (lf 12684992653) (lf 7895981169550786134046) (lf 12684992653) (lf 12684992653)) (node (lf 876635) (lf 8117306057544056471560) (lf 876635) (lf 876635)) (lf 8523669551)) (node (node (lf 1286173) (lf 954870334661230632) (lf 1286173) (lf 1286173)) (node (lf 1098979476296319140) (lf 12013600776) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1744981) (lf 8191237151226128269324) (lf 1744981) (lf 1744981)) (lf 16846119099)) (node (node (lf 18144022470681) (lf 123152819290123) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738221977629) (lf 16577331248) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555816989) (lf 108862657576996) (lf 53332555816989) (lf 53332555816989)) (lf 3211535)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277089) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521223381137) (lf 864776900026302492) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115557138589) (lf 846761396367941658) (lf 106115557138589) (lf 106115557138589)) (node (lf 1826911) (lf 120959567364166) (lf 1826911) (lf 1826911))) (node (node (lf 122891) (lf 3342685) (lf 122891) (lf 122891)) (node (lf 92919941079177) (lf 8264979098121896673304) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940565910645915652) (lf 76974940848136) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2007269) (lf 7231970450385677025328) (lf 2007269) (lf 2007269))) (node (node (lf 1677910035) (lf 139651064135806) (lf 1677910035) (lf 1677910035)) (node (lf 62126769446959) (lf 864783495485456424) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465223) (lf 7231763265011608305676) (lf 5436465223) (lf 5436465223)) (lf 2056419)) (node (node (lf 121508719763613) (lf 107214061633582) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564839) (lf 990866690986631176) (lf 1564839) (lf 1564839)) (node (lf 14430134471) (lf 6051252710184853962766) (lf 14430134471) (lf 14430134471)) (lf 16980353213))) (node (node (node (lf 2483134469) (lf 3522869) (lf 2483134469) (lf 2483134469)) (node (lf 1368227) (lf 783720902826508332) (lf 1368227) (lf 1368227)) (node (lf 8523341883) (lf 936847139521822752) (lf 8523341883) (lf 8523341883)) (node (lf 140202699612375) (lf 8117414153830718210074) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 9961593097067773902854) (lf 3285391) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11678351522) (lf 6420241642551826022428) (lf 11678351522) (lf 11678351522)) (node (lf 8486466157489704943750) (lf 8117206978352254140424) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503794345) (lf 8117504248913009967172) (lf 15503794345) (lf 15503794345))) (node (node (lf 1261038684137005078) (lf 878297595318222876) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 106114751766697) (lf 1008901981559586862) (lf 106114751766697) (lf 106114751766697)) (node (lf 999913480378695822) (lf 7231817308207136849932) (lf 999913480378695822) (lf 999913480378695822)) (lf 7852433461)) (node (node (lf 52228882915343) (lf 107214866939962) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120639513) (lf 1112496869495832588) (lf 8120639513) (lf 8120639513)) (node (lf 14295834777) (lf 8191147080333092323342) (lf 14295834777) (lf 14295834777)) (lf 17047716032))) (node (node (node (lf 79187223900077411688054791) (lf 3547567) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 125906229469349) (lf 1008908580776837178) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738222010401) (lf 1112497971423395888) (lf 35738222010401) (lf 35738222010401)) (node (lf 1585320401457250336) (lf 7231916398394055458848) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 97316511015053) (lf 3539321) (lf 97316511015053) (lf 97316511015053)) (node (lf 12684992653) (lf 900805694897848348) (lf 12684992653) (lf 12684992653)) (node (lf 14027399365) (lf 7305604282303086018568) (lf 14027399365) (lf 14027399365)) (lf 15302492332)) (node (node (lf 85232590957988797898440714) (lf 954870333990141982) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1532083) (lf 1144037459111051360) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 8117306059743079727116) (lf 1728595) (lf 1728595)) (lf 1693419988264583224)) (node (node (lf 87421577519247) (lf 1144024269602144328) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227824150620029082) (lf 10335182874) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967087323) (lf 122056126218266) (lf 14967087323) (lf 14967087323)) (lf 3211529))) (node (node (node (lf 9740205152083657170950) (lf 3342667) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11745419427) (lf 138548129792112) (lf 11745419427) (lf 11745419427)) (node (lf 106115288670369) (lf 990899676335603763) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101304993) (lf 7305703376888051138596) (lf 15101304993) (lf 15101304993))) (node (node (lf 114910844559497) (lf 107213659177000) (lf 114910844559497) (lf 114910844559497)) (node (lf 3288719375) (lf 8264925058224903012382) (lf 3288719375) (lf 3288719375)) (node (lf 1794253) (lf 7674638242969750470664) (lf 1794253) (lf 1794253)) (lf 13503584177087937364014)) (node (node (lf 33537051025421) (lf 1135014319756378152) (lf 33537051025421) (lf 33537051025421)) (node (lf 466967) (lf 720650710592782344) (lf 466967) (lf 466967)) (node (lf 1531287650685304900) (lf 8117504218126684389388) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 68727329235005)) (node (node (lf 53328528793625) (lf 126456924340326) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570810925) (lf 16577429564) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725987057693) (lf 103365904662576) (lf 68725987057693) (lf 68725987057693)) (lf 3326223)))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 1597573) (lf 1597573)) (node (lf 123708011454621) (lf 1008892088102420508) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100905971885) (lf 990876586591281178) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690001951) (lf 122060555403356) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1206988890263601156) (lf 3318163) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 97318121808009) (lf 1008889886931681304) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412634141899923931268) (lf 6493884492663606050824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 8191237171017337569328) (lf 16443547813) (lf 16443547813))) (node (node (lf 5838659603) (lf 878300893584719896) (lf 5838659603) (lf 5838659603)) (node (lf 62126769446953) (lf 8264925065921484406828) (lf 62126769446953) (lf 62126769446953)) (node (lf 6375989319) (lf 87970325725196) (lf 6375989319) (lf 6375989319)) (lf 1859763)) (node (node (lf 990895282853224602) (lf 878307492533633076) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2023591) (lf 16577036300) (lf 2023591) (lf 2023591)) (node (lf 14430036119) (lf 8117288046444081840142) (lf 14430036119) (lf 14430036119)) (lf 2089087))) (node (node (node (lf 11074084997) (lf 3506487) (lf 11074084997) (lf 11074084997)) (node (lf 55528088969251) (lf 1008900884195442732) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575599) (lf 1112511164489383968) (lf 12953575599) (lf 12953575599)) (node (lf 9371954918371161194702) (lf 7674737332057157451802) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 96217938927759) (lf 3359091) (lf 96217938927759) (lf 96217938927759)) (node (lf 1417261) (lf 7822194192156302082076) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 90169080578056) (lf 44535120453641) (lf 44535120453641)) (node (lf 126459139653800) (lf 8191291226307494019142) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 10805780631) (lf 900827138327379996) (lf 10805780631) (lf 10805780631)) (node (lf 7084346957107568115856) (lf 8265006138411358617658) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1513262256791076936) (lf 8191048000041778364428) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16443547861)) (node (node (lf 86441664234464075638292494) (lf 963877535526600768) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12953526441) (lf 1112510063635562508) (lf 12953526441) (lf 12953526441)) (node (lf 123159665344664) (lf 8117450176030667472910) (lf 123159665344664) (lf 123159665344664)) (lf 16913268928))) (node (node (node (lf 13355786375) (lf 3260741) (lf 13355786375) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 105562780860480) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208975238779502624) (lf 1112510066051481648) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15101321437) (lf 7231970441589584003104) (lf 15101321437) (lf 15101321437))) (node (node (lf 114908697059465) (lf 3391869) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318390243469) (lf 9371954881531346681884) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490495625) (lf 6493974564656153624584) (lf 13490495625) (lf 13490495625)) (lf 8523751531)) (node (node (lf 102814874558611) (lf 107212987891742) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538930286629) (lf 135800692301860) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839151123) (lf 7674638245168773726220) (lf 5839151123) (lf 5839151123)) (lf 8389615675)) (node (node (lf 122606218043535) (lf 116561319755860) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311931) (lf 16577200160) (lf 68723839311931) (lf 68723839311931)) (node (lf 14967070931) (lf 107762877497376) (lf 14967070931) (lf 14967070931)) (lf 3326217))) (node (node (node (lf 84122371432581) (lf 3293521) (lf 84122371432581) (lf 84122371432581)) (node (lf 15503515783) (lf 6346391613663047041048) (lf 15503515783) (lf 15503515783)) (node (lf 7121298999747529801888) (lf 936857586157355078) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101206689) (lf 7231970443788607258660) (lf 15101206689) (lf 15101206689))) (node (node (lf 7674638247921714299016) (lf 107214464483380) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12819243183) (lf 864777997927317534) (lf 12819243183) (lf 12819243183)) (node (lf 119860593524930) (lf 8117414143935113560072) (lf 119860593524930) (lf 119860593524930)) (lf 958515)) (node (node (lf 51129505521677) (lf 878304193461829676) (lf 51129505521677) (lf 51129505521677)) (node (lf 516135) (lf 806234502379896840) (lf 516135) (lf 516135)) (node (lf 14832804037) (lf 87970459942926) (lf 14832804037) (lf 14832804037)) (lf 1711436586065559612)) (node (node (lf 53330676293657) (lf 13087211632) (lf 53330676293657) (lf 53330676293657)) (node (lf 95509714830349899919622172) (lf 13289021510) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 12839492374438441861148) (lf 120958090969136) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3490073))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 155653) (lf 155653)) (node (lf 88521357631633) (lf 702645114417414168) (lf 88521357631633) (lf 88521357631633)) (node (lf 139101174472891) (lf 14764703795) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103322218653) (lf 120958896275516) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 6198790635083801870468) (lf 3359063) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663433) (lf 711652312061558808) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728707) (lf 990906273405468723) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 8117450188125295378468) (lf 1876069) (lf 1876069))) (node (node (lf 1812127763) (lf 117660831580246) (lf 1812127763) (lf 1812127763)) (node (lf 12819226767) (lf 1008893186003435550) (lf 12819226767) (lf 12819226767)) (node (lf 14832738501) (lf 8117459179931387346952) (lf 14832738501) (lf 14832738501)) (lf 679987)) (node (node (lf 103914654638235) (lf 1135014320024813612) (lf 103914654638235) (lf 103914654638235)) (node (lf 1564857) (lf 882803942382665736) (lf 1564857) (lf 1564857)) (node (lf 52232641470535) (lf 108861181181966) (lf 52232641470535) (lf 52232641470535)) (lf 16980599005))) (node (node (node (lf 1597587) (lf 3457321) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624773776) (lf 756691608480841758) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9298023808194401697948) (lf 846764694902824992) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 105785658228184424664186958) (lf 7305649328194964455450) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 918820095555379332) (lf 3514795) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416589993) (lf 7084261378811794538524) (lf 12416589993) (lf 12416589993)) (node (lf 98531217785703672605851654) (lf 8190984947447971807240) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913024071) (lf 8191291214212866113584) (lf 6913024071) (lf 6913024071))) (node (node (lf 14429642899) (lf 107212585173016) (lf 14429642899) (lf 14429642899)) (node (lf 11216124835161333661736) (lf 8265105209906579554348) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 647183) (lf 108861046964236) (lf 647183) (lf 647183)) (lf 8121131109)) (node (node (lf 18144022454287) (lf 107214464221236) (lf 18144022454287) (lf 18144022454287)) (node (lf 3825639449) (lf 806241099718197260) (lf 3825639449) (lf 3825639449)) (node (lf 14430150857) (lf 7305649321597894688782) (lf 14430150857) (lf 14430150857)) (lf 17114587327))) (node (node (node (lf 882795696314450053) (lf 3309885) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 88253503491431971867082756) (lf 95667176210478) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325179) (lf 936838887815667748) (lf 17114325179) (lf 17114325179)) (node (lf 9371950412022486253726) (lf 8191345245313766752282) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 783713206245908614) (lf 3252619) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11879686309) (lf 6641611578635998052380) (lf 11879686309) (lf 11879686309)) (node (lf 13490512069) (lf 114358336749576) (lf 13490512069) (lf 13490512069)) (lf 1007723)) (node (node (lf 12416393353) (lf 107212853608476) (lf 12416393353) (lf 12416393353)) (node (lf 864788446778294416) (lf 1008911877701107776) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709085524113) (lf 7674566187574735667212) (lf 123709085524113) (lf 123709085524113)) (lf 1040503)) (node (node (lf 88521357615255) (lf 954873085252239432) (lf 88521357615255) (lf 88521357615255)) (node (lf 11585104751533025091634) (lf 16577052686) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6376104027) (lf 90170288537626) (lf 6376104027) (lf 6376104027)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 3227975) (lf 13356032135) (lf 13356032135)) (node (lf 3154452519) (lf 117657408766038) (lf 3154452519) (lf 3154452519)) (node (lf 12953575601) (lf 990895278289027123) (lf 12953575601) (lf 12953575601)) (node (lf 123710025113761) (lf 8191237162221244547104) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 97316510998665) (lf 3383707) (lf 97316510998665) (lf 97316510998665)) (node (lf 103915460010125) (lf 6420241643651337650206) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646729) (lf 8191075019440519381000) (lf 1646729) (lf 1646729)) (lf 8523702375)) (node (node (lf 981886983952629915) (lf 878304193193394216) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846777897163571364) (lf 1112466082901360648) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430134419) (lf 8117414146134136815628) (lf 14430134419) (lf 14430134419)) (lf 16980598971)) (node (node (lf 8191210140627843104910) (lf 1135024766928781398) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570860077) (lf 11811577904) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956933029675162) (lf 96768029491236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293453)))) (node (node (node (node (lf 548871) (lf 3522847) (lf 548871) (lf 548871)) (node (lf 123705863954585) (lf 774704907478728732) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100906021037) (lf 720660606197432346) (lf 139100906021037) (lf 139100906021037)) (node (lf 9298167940976811278492) (lf 120959433146436) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 7379454317793767399558) (lf 3178845) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 31339370061833) (lf 774702706307989528) (lf 31339370061833) (lf 31339370061833)) (node (lf 11953868501719538221060) (lf 1112511167710609488) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15369789637) (lf 8117504231320823922724) (lf 15369789637) (lf 15369789637))) (node (node (lf 14161240211) (lf 13087408240) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688749) (lf 6862999535715749363752) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832738445) (lf 78074720927756) (lf 14832738445) (lf 14832738445)) (lf 2007267)) (node (node (lf 121508719730843) (lf 954870335063883822) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564851) (lf 1112497968739041288) (lf 1564851) (lf 1564851)) (node (lf 12618104419007622332438) (lf 6051225688587089690638) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16980549821))) (node (node (node (lf 872488965) (lf 3375413) (lf 872488965) (lf 872488965)) (node (lf 10699552943005363372067) (lf 774711504548495400) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 4362592287) (lf 1112496870838009888) (lf 4362592287) (lf 4362592287)) (node (lf 123710025195679) (lf 7305703371390492999706) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1171471) (lf 3457381) (lf 1171471) (lf 1171471)) (node (lf 12550791341) (lf 711654510547943452) (lf 12550791341) (lf 12550791341)) (node (lf 7896134315035445444742) (lf 6051171642093026263048) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108012517094375590) (lf 8117459208518689669180) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1253401) (lf 878288799225069596) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 9371954890327439704108) (lf 106114751783081) (lf 106114751783081)) (node (lf 14966972615) (lf 5903651734897633214476) (lf 14966972615) (lf 14966972615)) (lf 8389566549)) (node (node (lf 34636831121423) (lf 878307492936286266) (lf 34636831121423) (lf 34636831121423)) (node (lf 8120705081) (lf 882782497342382092) (lf 8120705081) (lf 8120705081)) (node (lf 14430052505) (lf 7305703364793423233038) (lf 14430052505) (lf 14430052505)) (lf 17114603713))) (node (node (node (lf 1543626759) (lf 3440961) (lf 1543626759) (lf 1543626759)) (node (lf 99517145063587) (lf 1135006071808557108) (lf 99517145063587) (lf 99517145063587)) (node (lf 1581121) (lf 999889283538378788) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 7674584212968361459744) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 927837191354310790) (lf 3449251) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12684992677) (lf 7084387479601361141788) (lf 12684992677) (lf 12684992677)) (node (lf 1646791) (lf 6493947543058389352456) (lf 1646791) (lf 1646791)) (lf 16980222125)) (node (node (lf 85231410240267290920763402) (lf 878296495940796446) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 417827) (lf 1008923971792142422) (lf 417827) (lf 417827)) (node (lf 1008921229322190992) (lf 7231862344203410636812) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2023655)) (node (node (lf 105014166282383) (lf 109964249923656) (lf 105014166282383) (lf 105014166282383)) (node (lf 16845873339) (lf 882783596854009870) (lf 16845873339) (lf 16845873339)) (node (lf 6376087635) (lf 108861986488346) (lf 6376087635) (lf 6376087635)) (lf 3424519))) (node (node (node (lf 9740061028098481635332) (lf 3162443) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745435815) (lf 1135032460087623780) (lf 11745435815) (lf 11745435815)) (node (lf 106115557105825) (lf 1112497972765573188) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101304993) (lf 8191291205416773091360) (lf 15101304993) (lf 15101304993))) (node (node (lf 114910844559501) (lf 85771571191836) (lf 114910844559501) (lf 114910844559501)) (node (lf 1433647) (lf 8264916051025648255006) (lf 1433647) (lf 1433647)) (node (lf 12175328519692063621130) (lf 8191093033839028895752) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 13503584177088205996110)) (node (node (lf 18143888236557) (lf 1035935127954047016) (lf 18143888236557) (lf 18143888236557)) (node (lf 1098981675319574692) (lf 9127780360) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 51132995625029) (lf 7674737324360576057356) (lf 51132995625029) (lf 51132995625029)) (lf 1144052860663316666)) (node (node (lf 35736342749213) (lf 123158389522528) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723839311925) (lf 12616958003) (lf 68723839311925) (lf 68723839311925)) (node (lf 51133398294557) (lf 114360215797796) (lf 51133398294557) (lf 51133398294557)) (lf 3244303)))) (node (node (node (node (lf 1106053) (lf 3326241) (lf 1106053) (lf 1106053)) (node (lf 106113677893785) (lf 900805697045331996) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472885) (lf 936833390257528858) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332690034775) (lf 122059079008326) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 221195) (lf 3162463) (lf 221195) (lf 221195)) (node (lf 11342766245) (lf 837753101628162072) (lf 11342766245) (lf 11342766245)) (node (lf 117111747289221) (lf 5682227753418909384712) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876165) (lf 7305793455477668479024) (lf 1876165) (lf 1876165))) (node (node (lf 2080579607) (lf 878287699444989976) (lf 2080579607) (lf 2080579607)) (node (lf 35737416605737) (lf 900812291967615016) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376005711) (lf 8117206980551277395980) (lf 6376005711) (lf 6376005711)) (lf 2056403)) (node (node (lf 121508719730829) (lf 1135014320159031342) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564823) (lf 1112510063367127048) (lf 1564823) (lf 1564823)) (node (lf 14430134423) (lf 6493974567954688507918) (lf 14430134423) (lf 14430134423)) (lf 16980549853))) (node (node (node (lf 4630618117) (lf 3359031) (lf 4630618117) (lf 4630618117)) (node (lf 1859747) (lf 810742500590780460) (lf 1859747) (lf 1859747)) (node (lf 4228243487) (lf 1112503467907874848) (lf 4228243487) (lf 4228243487)) (node (lf 140202699612319) (lf 7305793443383040573466) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 9961593105863866925062) (lf 3309935) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12483674284) (lf 6641602571436743295004) (lf 12483674284) (lf 12483674284)) (node (lf 1646665) (lf 8190993954647226564616) (lf 1646665) (lf 1646665)) (node (lf 15369576617) (lf 8191291225207982391364) (lf 15369576617) (lf 15369576617))) (node (node (lf 1261038683667218440) (lf 878300893853155356) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 97318390276241) (lf 1008901982096457774) (lf 97318390276241) (lf 97318390276241)) (node (lf 1712209) (lf 7305604284502109274124) (lf 1712209) (lf 1712209)) (lf 16980549861)) (node (node (lf 52228882882575) (lf 1135014320964337722) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953526453) (lf 891811141905858572) (lf 12953526453) (lf 12953526453)) (node (lf 15101141145) (lf 7231970431693979353102) (lf 15101141145) (lf 15101141145)) (lf 139654889996480))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (node (lf 125906229502117) (lf 102264245977146) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738221944865) (lf 936845484885434416) (lf 35738221944865) (lf 35738221944865)) (node (lf 1585320401323032608) (lf 7674638256163890004000) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 114908697059469) (lf 3187075) (lf 114908697059469) (lf 114908697059469)) (node (lf 1548461) (lf 8265105201110486532124) (lf 1548461) (lf 1548461)) (node (lf 14027399365) (lf 8117261021547782684680) (lf 14027399365) (lf 14027399365)) (lf 16913105068)) (node (node (lf 85232590957989897410068490) (lf 963877533244899358) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1466531) (lf 135798813253640) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 8191093036038052151308) (lf 5839167571) (lf 5839167571)) (lf 206716307161144)) (node (node (lf 122606218076311) (lf 1008922877850550356) (lf 122606218076311) (lf 122606218076311)) (node (lf 1548349) (lf 10737836064) (lf 1548349) (lf 1548349)) (node (lf 14832853203) (lf 90170691190816) (lf 14832853203) (lf 14832853203)) (lf 3227913))) (node (node (node (lf 9740205152083657170948) (lf 3178833) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15503515811) (lf 139647641436272) (lf 15503515811) (lf 15503515811)) (node (lf 12953526449) (lf 990899678147739716) (lf 12953526449) (lf 12953526449)) (node (lf 1843409) (lf 7674638258362913259556) (lf 1843409) (lf 1843409))) (node (node (lf 114910844690577) (lf 94567664214060) (lf 114910844690577) (lf 114910844690577)) (node (lf 3154436111) (lf 810734802398773278) (lf 3154436111) (lf 3154436111)) (node (lf 1695939) (lf 8117360100739585015816) (lf 1695939) (lf 1695939)) (lf 7583965233)) (node (node (lf 51129237069837) (lf 1144021519011135528) (lf 51129237069837) (lf 51129237069837)) (node (lf 516147) (lf 720650715156185096) (lf 516147) (lf 516147)) (node (lf 1531287651155091524) (lf 8191291194421656813580) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 1711436586065756252)) (node (node (lf 53330676293663) (lf 126456924405862) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570810909) (lf 13154803780) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718556701) (lf 107763951239216) (lf 68725718556701) (lf 68725718556701)) (lf 3391763)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 106113677861009) (lf 85771571560476) (lf 106113677861009) (lf 106113677861009)) (node (lf 139100905971869) (lf 999883787658313754) (lf 139100905971869) (lf 139100905971869)) (node (lf 69825498701855) (lf 6936696432321592819738) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1206988891270258698) (lf 3342687) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11879653541) (lf 1008889887468552216) (lf 11879653541) (lf 11879653541)) (node (lf 8412670172895966150788) (lf 6936606350433440595976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 7674737344151785357360) (lf 15369543845) (lf 15369543845))) (node (node (lf 5838725143) (lf 878307490654584856) (lf 5838725143) (lf 5838725143)) (node (lf 11215908654132681343016) (lf 783720900679024684) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 647239) (lf 90169349013516) (lf 647239) (lf 647239)) (lf 1728691)) (node (node (lf 8117414157133615939724) (lf 900827139937992756) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2023575) (lf 806229005090111500) (lf 2023575) (lf 2023575)) (node (lf 122609976631495) (lf 8191075022739054264334) (lf 122609976631495) (lf 122609976631495)) (lf 8523833439))) (node (node (node (lf 13221568645) (lf 3522871) (lf 13221568645) (lf 13221568645)) (node (lf 55528357404707) (lf 1035922481959714860) (lf 55528357404707) (lf 55528357404707)) (node (lf 12953575583) (lf 792723697793630244) (lf 12953575583) (lf 12953575583)) (node (lf 8265145767599913156766) (lf 8117459189826991996954) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 113810124972175) (lf 3391859) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538393350181) (lf 8264916049926136627228) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120437257) (lf 96766150443016) (lf 44535120437257) (lf 44535120437257)) (node (lf 126459139653800) (lf 8191345269503022563398) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 10268893321) (lf 954870333855924252) (lf 10268893321) (lf 10268893321)) (node (lf 864788446912544936) (lf 864793391090106426) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1513271052884099144) (lf 6051252709085342334988) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16443547829)) (node (node (lf 86441664369572614550798358) (lf 1035935129564659776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953526425) (lf 999876089398845452) (lf 12953526425) (lf 12953526425)) (node (lf 117661972889752) (lf 8191237152325639897102) (lf 117661972889752) (lf 117661972889752)) (lf 3162371))) (node (node (node (lf 10134610055) (lf 3293509) (lf 10134610055) (lf 10134610055)) (node (lf 8412526037914533249156) (lf 1135012668878323776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806208975238511067168) (lf 999895882286219312) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 123710025212065) (lf 8117414157129253093408) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 97317584773263) (lf 3416479) (lf 97317584773263) (lf 97317584773263)) (node (lf 11879686309) (lf 1134992876326813724) (lf 11879686309) (lf 11879686309)) (node (lf 13490495625) (lf 6936696422425988169736) (lf 13490495625) (lf 13490495625)) (lf 7584178223)) (node (node (lf 120409073885339) (lf 1135014319085289502) (lf 120409073885339) (lf 120409073885339)) (node (lf 93091568025198314593337380) (lf 135801497608240) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150867) (lf 8117360102938608271372) (lf 14430150867) (lf 14430150867)) (lf 8523833435)) (node (node (lf 122608365592719) (lf 1135023667417153620) (lf 122608365592719) (lf 122608365592719)) (node (lf 33539064504365) (lf 11006271524) (lf 33539064504365) (lf 33539064504365)) (node (lf 16846151899) (lf 108862389141536) (lf 16846151899) (lf 16846151899)) (lf 3178765))) (node (node (node (lf 92918464454789) (lf 3342673) (lf 92918464454789) (lf 92918464454789)) (node (lf 8486285992611741450374) (lf 6641539518842936737816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 565315) (lf 936857582130823238) (lf 565315) (lf 565315)) (node (lf 6913040483) (lf 7305757420083579682852) (lf 6913040483) (lf 6913040483))) (node (node (lf 7674638256168252850316) (lf 107214867136570) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879702671) (lf 8265042151815214858270) (lf 11879702671) (lf 11879702671)) (node (lf 14027432133) (lf 7305793433487435923464) (lf 14027432133) (lf 14027432133)) (lf 974931)) (node (node (lf 51131384602653) (lf 878307491996762156) (lf 51131384602653) (lf 51131384602653)) (node (lf 516119) (lf 738665113665699848) (lf 516119) (lf 516119)) (node (lf 16443482325) (lf 90169483231246) (lf 16443482325) (lf 16443482325)) (lf 1711436585662906428)) (node (node (lf 10625612834976808796184) (lf 138551552344176) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 95509714816837451367415836) (lf 13959299123) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 12839492372788973043740) (lf 122057602613296) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3522841))))) (node (node (node (node (node (lf 548869) (lf 3359007) (lf 548869) (lf 548869)) (node (lf 106113677910173) (lf 83572548304920) (lf 106113677910173) (lf 106113677910173)) (node (lf 103916399665309) (lf 14764925020) (lf 103916399665309) (lf 103916399665309)) (node (lf 9298167940976811344076) (lf 122058407919676) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 7379382255801213173892) (lf 3408215) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339370061861) (lf 9297870665461944008728) (lf 31339370061861) (lf 31339370061861)) (node (lf 1859779) (lf 990906279244038224) (lf 1859779) (lf 1859779)) (node (lf 64328208785445) (lf 8191237164420267802660) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 10109185075051814371347) (lf 123158389719136) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 855780697969049742) (lf 7084324435803647606824) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1679557) (lf 8191246156226359771144) (lf 1679557) (lf 1679557)) (lf 111830139851395718072385586)) (node (node (lf 121506840682651) (lf 878300895061114926) (lf 121506840682651) (lf 121506840682651)) (node (lf 1515687) (lf 882780301741817864) (lf 1515687) (lf 1515687)) (node (lf 52232641372183) (lf 114358739402766) (lf 52232641372183) (lf 52232641372183)) (lf 16980598973))) (node (node (node (lf 1597603) (lf 3178801) (lf 1597603) (lf 1597603)) (node (lf 8265006124671624741008) (lf 1008893187614048286) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9298023808194401632412) (lf 1112492472791433248) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 105784551419033653416149022) (lf 7674584209669826576410) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 918828891648401540) (lf 3539297) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879653513) (lf 7895918118056491204636) (lf 11879653513) (lf 11879653513)) (node (lf 98531217821735768159698950) (lf 78074452492296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400238163494748198) (lf 8191345257408394657840) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 14429708439) (lf 107212585238552) (lf 14429708439) (lf 14429708439)) (node (lf 97318524526761) (lf 9371909854331165917228) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027448519) (lf 114358605185036) (lf 14027448519) (lf 14027448519)) (lf 8121131093)) (node (node (lf 52229017165851) (lf 107214464286772) (lf 52229017165851) (lf 52229017165851)) (node (lf 8120639541) (lf 1112485874379390988) (lf 8120639541) (lf 8120639541)) (node (lf 14430150809) (lf 8117306060842591354894) (lf 14430150809) (lf 14430150809)) (lf 1148555360443547838))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 837768496401563700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 936847139790258212) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 6493992592248802672672) (lf 1843297) (lf 1843297))) (node (node (lf 927828394321764486) (lf 3375481) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12685025453) (lf 7084360458003596869660) (lf 12685025453) (lf 12685025453)) (node (lf 14027399367) (lf 120955406614536) (lf 14027399367) (lf 14027399367)) (lf 16980418765)) (node (node (lf 828750302635278472) (lf 107212853674012) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466419) (lf 9371954901322555981888) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 8117288045344570212364) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 974951)) (node (node (lf 88521357615247) (lf 963880284506996808) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178124558541550665754) (lf 1112477078420455438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869907) (lf 96767358402586) (lf 6241869907) (lf 6241869907)) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 3260743) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6912548903) (lf 123154966904928) (lf 6912548903) (lf 6912548903)) (node (lf 12953575585) (lf 1112510066856788028) (lf 12953575585) (lf 12953575585)) (node (lf 15101321377) (lf 7674737335355692335136) (lf 15101321377) (lf 15101321377))) (node (node (lf 114908697043081) (lf 3506559) (lf 114908697043081) (lf 114908697043081)) (node (lf 12684992677) (lf 6641602572536254922782) (lf 12684992677) (lf 12684992677)) (node (lf 745551) (lf 6936714436824497684488) (lf 745551) (lf 745551)) (lf 7181492271)) (node (node (lf 981886983818403986) (lf 878307491728326696) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9002857885867424759972) (lf 639585921863368712) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569875) (lf 7305793435686459179020) (lf 14698569875) (lf 14698569875)) (lf 17114816731)) (node (node (lf 8191210140627843072142) (lf 1144031966183538774) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570860061) (lf 12013928496) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810525) (lf 103365099356196) (lf 1810525) (lf 1810525)) (lf 3326221)))) (node (node (node (node (lf 286739) (lf 3178785) (lf 286739) (lf 286739)) (node (lf 106113677910161) (lf 810733704497758236) (lf 106113677910161) (lf 106113677910161)) (node (lf 139100906021021) (lf 738675004706947098) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298154428528259072156) (lf 122058944790596) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 7379454317793767399556) (lf 3195229) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10920724719606218145828) (lf 8264925054926368129048) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 11953940559313576148996) (lf 1112511168515915868) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369789637) (lf 8191291207615796346916) (lf 15369789637) (lf 15369789637))) (node (node (lf 945853788618670227) (lf 13087408248) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35737416622121) (lf 7084360464600666636328) (lf 35737416622121) (lf 35737416622121)) (node (lf 1679501) (lf 5903597691702104670220) (lf 1679501) (lf 1679501)) (lf 2007219)) (node (node (lf 103914654638221) (lf 1035935128356700206) (lf 103914654638221) (lf 103914654638221)) (node (lf 1466535) (lf 936847137911209992) (lf 1466535) (lf 1466535)) (node (lf 12618104422856248573974) (lf 6493947546356924235790) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2072797))) (node (node (node (lf 2483101701) (lf 3391797) (lf 2483101701) (lf 2483101701)) (node (lf 11208532131) (lf 837761899331797032) (lf 11208532131) (lf 11208532131)) (node (lf 8523358271) (lf 1112497970349654048) (lf 8523358271) (lf 8523358271)) (node (lf 123710025162911) (lf 8117360110635189665818) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 25840603750407) (lf 3539301) (lf 25840603750407) (lf 25840603750407)) (node (lf 12550791331) (lf 9297870667660967264284) (lf 12550791331) (lf 12550791331)) (node (lf 8486430125394151096454) (lf 6936615357632695353352) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504023753) (lf 8117459212916736180292) (lf 15504023753) (lf 15504023753))) (node (node (lf 18143619768329) (lf 878294296783290396) (lf 18143619768329) (lf 18143619768329)) (node (lf 97318524493969) (lf 8265006131814288850990) (lf 97318524493969) (lf 97318524493969)) (node (lf 13893165199) (lf 6493947545257412608012) (lf 13893165199) (lf 13893165199)) (lf 8389566517)) (node (node (lf 52229017165839) (lf 900827140340645946) (lf 52229017165839) (lf 52229017165839)) (node (lf 3825541145) (lf 882803942651101196) (lf 3825541145) (lf 3825541145)) (node (lf 15101239497) (lf 7674638246268285353998) (lf 15101239497) (lf 15101239497)) (lf 16980385985))) (node (node (node (lf 2617368583) (lf 3506497) (lf 2617368583) (lf 2617368583)) (node (lf 99517413531813) (lf 864793392700719162) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356162593) (lf 846773490995847216) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332555735073) (lf 8117306070738196004896) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 79724190736521) (lf 3473785) (lf 79724190736521) (lf 79724190736521)) (node (lf 11611185293) (lf 864776897878818844) (lf 11611185293) (lf 11611185293)) (node (lf 13490512009) (lf 6936669400828223897608) (lf 13490512009) (lf 13490512009)) (lf 16913301708)) (node (node (lf 85232590831888008332066826) (lf 878297595452440606) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 417811) (lf 1035945570093285462) (lf 417811) (lf 417811)) (node (lf 1008921229322158224) (lf 7305649320498383061004) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2023639)) (node (node (lf 122606352326799) (lf 109964249989192) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325083) (lf 1112496869630050318) (lf 12819325083) (lf 12819325083)) (node (lf 8255168603) (lf 114359544709146) (lf 8255168603) (lf 8255168603)) (lf 3490055))) (node (node (node (lf 9740205143286557491204) (lf 3195211) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11342766215) (lf 1144039659342381156) (lf 11342766215) (lf 11342766215)) (node (lf 12953559217) (lf 936856486645727300) (lf 12953559217) (lf 12953559217)) (node (lf 15101305041) (lf 8191345248612301635616) (lf 15101305041) (lf 15101305041))) (node (node (lf 97317584773257) (lf 107212853870620) (lf 97317584773257) (lf 97317584773257)) (node (lf 26941189316623) (lf 774706005379743774) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695949) (lf 7231916385199915925512) (lf 1695949) (lf 1695949)) (lf 13503521123394619293742)) (node (node (lf 33537319477275) (lf 107213658914856) (lf 33537319477275) (lf 33537319477275)) (node (lf 466995) (lf 16577003528) (lf 466995) (lf 466995)) (node (lf 64327672045637) (lf 8117459182130410602508) (lf 64327672045637) (lf 64327672045637)) (lf 2072701)) (node (node (lf 53328528793629) (lf 1135030264486920288) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723839311917) (lf 12617932860) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725987057749) (lf 120957285662756) (lf 68725987057749) (lf 68725987057749)) (lf 3260687)))) (node (node (node (node (lf 1204357) (lf 3359011) (lf 1204357) (lf 1204357)) (node (lf 106113677893777) (lf 954848892573876252) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557073053) (lf 936847139119169562) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332690034719) (lf 120960238452816) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 1155085) (lf 3211615) (lf 1155085) (lf 1155085)) (node (lf 11879653543) (lf 8265006119719660945432) (lf 11879653543) (lf 11879653543)) (node (lf 8412670172896167502018) (lf 5903588682303826657288) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876133) (lf 7674728336952530599984) (lf 1876133) (lf 1876133))) (node (node (lf 5838675991) (lf 878288798956634136) (lf 5838675991) (lf 5838675991)) (node (lf 62125695672361) (lf 1008898683561574440) (lf 62125695672361) (lf 62125695672361)) (node (lf 663631) (lf 8190993956846249820172) (lf 663631) (lf 663631)) (lf 2056371)) (node (node (lf 846764701413228684) (lf 1144021519413788718) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 2023615) (lf 806222408020246540) (lf 2023615) (lf 2023615)) (node (lf 14967038151) (lf 7231844330904412749838) (lf 14967038151) (lf 14967038151)) (lf 16980549821))) (node (node (node (lf 4630814725) (lf 3408183) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 864785696119324716) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 990879885126164512) (lf 8523341855) (lf 8523341855)) (node (lf 140202699579599) (lf 8117450182627737239578) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 9961593105864873598986) (lf 3457393) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12483657890) (lf 6862963500321660567580) (lf 12483657890) (lf 12483657890)) (node (lf 44535120453701) (lf 84671522357256) (lf 44535120453701) (lf 44535120453701)) (node (lf 15436906696) (lf 8191345268403510935620) (lf 15436906696) (lf 15436906696))) (node (node (lf 10330428900450345598984) (lf 878304192388087836) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751766673) (lf 900818889037381684) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192777) (lf 7674539165976971395084) (lf 62128917192777) (lf 62128917192777)) (lf 16980549845)) (node (node (lf 52231030431759) (lf 900827140743299136) (lf 52231030431759) (lf 52231030431759)) (node (lf 12416622761) (lf 936847138179645452) (lf 12416622761) (lf 12416622761)) (node (lf 123159665344712) (lf 7305793436785970806798) (lf 123159665344712) (lf 123159665344712)) (lf 139654889996480))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 6641602578041397330052) (lf 102264246042682) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806208975238779568176) (lf 990888681219186736) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321437) (lf 8117360113933724549152) (lf 15101321437) (lf 15101321437))) (node (node (lf 88520417992841) (lf 3219847) (lf 88520417992841) (lf 88520417992841)) (node (lf 1417357) (lf 9371909845535072895004) (lf 1417357) (lf 1417357)) (node (lf 114912455598217) (lf 8191047997842755108872) (lf 114912455598217) (lf 114912455598217)) (lf 138553767592108)) (node (node (lf 102815008792731) (lf 1008913529518686238) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466515) (lf 135800021213210) (lf 1466515) (lf 1466515)) (node (lf 5704933395) (lf 7231916387398939181068) (lf 5704933395) (lf 5704933395)) (lf 2056315)) (node (node (lf 105014032031887) (lf 1035944475614822484) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222026805) (lf 12013797408) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846135515) (lf 96767761055776) (lf 16846135515) (lf 16846135515)) (lf 3260681))) (node (node (node (lf 84122371432583) (lf 3211601) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745419399) (lf 138548129792120) (lf 11745419399) (lf 11745419399)) (node (lf 12953526433) (lf 1112510067393658948) (lf 12953526433) (lf 12953526433)) (node (lf 15101206689) (lf 8117360116132747804708) (lf 15101206689) (lf 15101206689))) (node (node (lf 6493974569610265067656) (lf 107213927612460) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4228243471) (lf 837756400163045406) (lf 4228243471) (lf 4228243471)) (node (lf 1794255) (lf 7231970428395444469768) (lf 1794255) (lf 1794255)) (lf 202317723467824)) (node (node (lf 51131384569883) (lf 878297596391964716) (lf 51131384569883) (lf 51131384569883)) (node (lf 417831) (lf 1112477078017802248) (lf 417831) (lf 417831)) (node (lf 14832804051) (lf 8191345237617185357836) (lf 14832804051) (lf 14832804051)) (lf 1711436586065756220)) (node (node (lf 53328528777241) (lf 1135033563021803622) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570745373) (lf 16577495108) (lf 68723570745373) (lf 68723570745373)) (node (lf 12839492374438441861204) (lf 108863462883376) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3375385)))) (node (node (node (node (lf 1335431) (lf 3375401) (lf 1335431) (lf 1335431)) (node (lf 123708011454617) (lf 85771571626012) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100905906333) (lf 738678303241830432) (lf 139100905906333) (lf 139100905906333)) (node (lf 69825364451415) (lf 7231844337501482516506) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 9887652997285959254020) (lf 3375457) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101716168319113) (lf 83570937692184) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630279) (lf 7231754255613330292744) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 8117459201921619902512) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671562903) (lf 900827138058944536) (lf 10671562903) (lf 10671562903)) (node (lf 11216124826914795126824) (lf 6862999537914772619308) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5302181903) (lf 96766418878476) (lf 5302181903) (lf 5302181903)) (lf 9224480056518695862450)) (node (node (lf 990895282651873420) (lf 954870335466537012) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9076653869361316282518) (lf 806232303625043980) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 118211661586583) (lf 6493992582353198022670) (lf 118211661586583) (lf 118211661586583)) (lf 14093884496544902398014))) (node (node (node (lf 11074117765) (lf 3359035) (lf 11074117765) (lf 11074117765)) (node (lf 29140078370853) (lf 94567664582700) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114341567) (lf 846766893926080548) (lf 17114341567) (lf 17114341567)) (node (lf 9371954918371161194654) (lf 8191246166121964421146) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 113811198713999) (lf 3473779) (lf 113811198713999) (lf 113811198713999)) (node (lf 26941055082509) (lf 8412490002516081475612) (lf 26941055082509) (lf 26941055082509)) (node (lf 1477220814650114056) (lf 103363220307976) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15436677288) (lf 8191345275000580702288) (lf 15436677288) (lf 15436677288))) (node (node (lf 101715631349897) (lf 1008913529384468508) (lf 101715631349897) (lf 101715631349897)) (node (lf 797232803100295312) (lf 954865383637680186) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1513271053890756686) (lf 6493974566855176880140) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16443416757)) (node (node (lf 86441664369572614550798350) (lf 107215269527616) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12416524441) (lf 999876091076919308) (lf 12416524441) (lf 12416524441)) (node (lf 123159665246360) (lf 8117459183229922230286) (lf 123159665246360) (lf 123159665246360)) (lf 3195139))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 109960827371592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208974138999439392) (lf 1112511165563125808) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15101321425) (lf 7305793446681575456800) (lf 15101321425) (lf 15101321425))) (node (node (lf 114909770817679) (lf 3441021) (lf 114909770817679) (lf 114909770817679)) (node (lf 103915728511117) (lf 6346436652957855711262) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712329) (lf 7231844327605877866504) (lf 1712329) (lf 1712329)) (lf 8523751527)) (node (node (lf 120409073901723) (lf 1144021518340046878) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363716799950966136882) (lf 135802302988339) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14698586323) (lf 8191147079233580695564) (lf 14698586323) (lf 14698586323)) (lf 8523833403)) (node (node (lf 7010483411371519295630) (lf 1008923977362178134) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33539064504349) (lf 12013830180) (lf 33539064504349) (lf 33539064504349)) (node (lf 14967070875) (lf 114359947362336) (lf 14967070875) (lf 14967070875)) (lf 3195149))) (node (node (node (lf 110510650499205) (lf 3375445) (lf 110510650499205) (lf 110510650499205)) (node (lf 1384489) (lf 7084261376612771282968) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 1112503470458011718) (lf 581699) (lf 581699)) (node (lf 15504023779) (lf 8117414159328276348964) (lf 15504023779) (lf 15504023779))) (node (node (lf 7674638256168252850312) (lf 107215269789760) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 97318524477583) (lf 954849990474891294) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832771277) (lf 8117450172732132589576) (lf 14832771277) (lf 14832771277)) (lf 1007715)) (node (node (lf 51131384569869) (lf 900827139401121836) (lf 51131384569869) (lf 51131384569869)) (node (lf 974871) (lf 806241099449761800) (lf 974871) (lf 974871)) (node (lf 16443416773) (lf 96766553096206) (lf 16443416773) (lf 16443416773)) (lf 2072827)) (node (node (lf 10625756950164884652056) (lf 139651063988336) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557187765) (lf 13960110160) (lf 106115557187765) (lf 106115557187765)) (node (lf 12839492374438441811996) (lf 107764756545596) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3162395))))) (node (node (node (node (node (lf 155655) (lf 3440927) (lf 155655) (lf 155655)) (node (lf 88521357598865) (lf 711654512695427100) (lf 88521357598865) (lf 88521357598865)) (node (lf 139100906021045) (lf 16577691740) (lf 139100906021045) (lf 139100906021045)) (node (lf 8265136760400524181660) (lf 108864805060676) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 7379454313395251101828) (lf 3490135) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786647049) (lf 8264898033328603856920) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 1112510068198965328) (lf 1613893) (lf 1613893)) (node (lf 1603345245797105700) (lf 8117459195324550135844) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 10403111059) (lf 125357412974692) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 7379472340983537303592) (lf 1450033) (lf 1450033)) (node (lf 13758931085) (lf 8191291192222633558024) (lf 13758931085) (lf 13758931085)) (lf 2023669)) (node (node (lf 103914386186381) (lf 878307492130979886) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515671) (lf 1112496869227397128) (lf 1515671) (lf 1515671)) (node (lf 12618104422856248672326) (lf 120955809267726) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2072821))) (node (node (node (lf 873787397950718084) (lf 3211569) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8265006124671490523280) (lf 86871083253790) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 4362592315) (lf 882793492458659872) (lf 4362592315) (lf 4362592315)) (node (lf 105785658228184424664121374) (lf 8191093043734633545754) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 918828892453732493) (lf 3375461) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416524425) (lf 8264852999531353325596) (lf 12416524425) (lf 12416524425)) (node (lf 127008023060679) (lf 5682236760618164142088) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504007367) (lf 7305793462074738245692) (lf 15504007367) (lf 15504007367))) (node (node (lf 14429642887) (lf 1135014318682636312) (lf 14429642887) (lf 14429642887)) (node (lf 106114751783085) (lf 1008900882584829996) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966989007) (lf 120955675049996) (lf 14966989007) (lf 14966989007)) (lf 8121131061)) (node (node (lf 18144022421519) (lf 1135014320561684532) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362543145) (lf 846775145632071692) (lf 4362543145) (lf 4362543145)) (node (lf 15101255881) (lf 8191093037137563779086) (lf 15101255881) (lf 15101255881)) (lf 17114833121))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 864790094165835828) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 990882084149420068) (lf 17114325167) (lf 17114325167)) (node (lf 53332690051153) (lf 7231862355198526914592) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 927837190414786694) (lf 3408249) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879686285) (lf 810733702350274588) (lf 11879686285) (lf 11879686285)) (node (lf 14027399367) (lf 122054918258696) (lf 14027399367) (lf 14027399367)) (lf 16980418733)) (node (node (lf 1269787) (lf 1135014318951071772) (lf 1269787) (lf 1269787)) (node (lf 434227) (lf 1144019866925072448) (lf 434227) (lf 434227)) (node (lf 8265082710607389065360) (lf 8191075021639542636556) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 974935)) (node (node (lf 122606352326811) (lf 1008916280780783688) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819341499) (lf 806234502782550030) (lf 12819341499) (lf 12819341499)) (node (lf 8255152219) (lf 103364428267546) (lf 8255152219) (lf 8255152219)) (lf 3358983))) (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (node (lf 6912598055) (lf 1135030261064368224) (lf 6912598055) (lf 6912598055)) (node (lf 106115557171377) (lf 999902477677985843) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101305041) (lf 8117459193125526880288) (lf 15101305041) (lf 15101305041))) (node (node (lf 97317584773261) (lf 126456924258315) (lf 97317584773261) (lf 97317584773261)) (node (lf 11611185293) (lf 7084324430306089467934) (lf 11611185293) (lf 11611185293)) (node (lf 876623) (lf 7231862342004387381256) (lf 876623) (lf 876623)) (lf 8523702319)) (node (node (lf 981886983952621714) (lf 900827139132686376) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1098981675520925874) (lf 9127223304) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8043744303020015894674) (lf 8117450174931155845132) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114816699)) (node (node (lf 1318945) (lf 1035951072684589152) (lf 1318945) (lf 1318945)) (node (lf 35738221977645) (lf 11812134960) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332555817045) (lf 107763145932836) (lf 53332555817045) (lf 53332555817045)) (lf 3162383)))) (node (node (node (node (lf 548883) (lf 3211553) (lf 548883) (lf 548883)) (node (lf 123705863954577) (lf 837755302262030364) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115557138605) (lf 792718200235491354) (lf 106115557138605) (lf 106115557138605)) (node (lf 9298167940976408625308) (lf 114362497499206) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 106507) (lf 3277149) (lf 106507) (lf 106507)) (node (lf 10920724719606218145800) (lf 8264952076524132401176) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 97926681115941660810297348) (lf 5239505895649074839560) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789605) (lf 8191345250811324891172) (lf 15369789605) (lf 15369789605))) (node (node (lf 1237015) (lf 138551552508028) (lf 1237015) (lf 1237015)) (node (lf 62125695688745) (lf 7822257249148155150376) (lf 62125695688745) (lf 62125695688745)) (node (lf 1695823) (lf 6493893502061884063756) (lf 1695823) (lf 1695823)) (lf 2056439)) (node (node (lf 121506840682637) (lf 107214061568046) (lf 121506840682637) (lf 121506840682637)) (node (lf 1466519) (lf 1112503466297262088) (lf 1466519) (lf 1466519)) (node (lf 14967038163) (lf 7231817309306648477710) (lf 14967038163) (lf 14967038163)) (lf 2072765))) (node (node (node (lf 4630585349) (lf 3506485) (lf 4630585349) (lf 4630585349)) (node (lf 1351843) (lf 1134999474738790440) (lf 1351843) (lf 1351843)) (node (lf 4228341791) (lf 936836688792412192) (lf 4228341791) (lf 4228341791)) (node (lf 140202833862815) (lf 7231970438291049119770) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 9961448981879698046982) (lf 3359079) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 102266259734690) (lf 9371657643955939688476) (lf 102266259734690) (lf 102266259734690)) (node (lf 8486466154191170060422) (lf 7231763262812585050120) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504023721) (lf 8191246189211708604484) (lf 15504023721) (lf 15504023721))) (node (node (lf 31338296188937) (lf 878296495806578716) (lf 31338296188937) (lf 31338296188937)) (node (lf 106114751783057) (lf 864786794020339758) (lf 106114751783057) (lf 106114751783057)) (node (lf 14966972559) (lf 6936669403027247153164) (lf 14966972559) (lf 14966972559)) (lf 7852564565)) (node (node (lf 52231030448159) (lf 1035935129162006586) (lf 52231030448159) (lf 52231030448159)) (node (lf 8120639529) (lf 882782500765073420) (lf 8120639529) (lf 8120639529)) (node (lf 15101239449) (lf 8117360104038119899150) (lf 15101239449) (lf 15101239449)) (lf 17047716064))) (node (node (node (lf 4764852231) (lf 3522881) (lf 4764852231) (lf 4764852231)) (node (lf 125905692598437) (lf 954865385248292922) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222010417) (lf 1112496871911751728) (lf 35738222010417) (lf 35738222010417)) (node (lf 1585320401457348640) (lf 8191093047033168429088) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 88520417992845) (lf 3506553) (lf 88520417992845) (lf 88520417992845)) (node (lf 1417381) (lf 9298023790048298139676) (lf 1417381) (lf 1417381)) (node (lf 13490512009) (lf 7231817306008113594376) (lf 13490512009) (lf 13490512009)) (lf 16913301676)) (node (node (lf 85232590957989897477251082) (lf 900827138461597726) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1482931) (lf 123153356292192) (lf 1482931) (lf 1482931)) (node (lf 1008921229187940496) (lf 7674584201973245181964) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 206716307161204)) (node (node (lf 122608365609119) (lf 1135017070347386952) (lf 122608365609119) (lf 122608365609119)) (node (lf 16845856923) (lf 891811142040076302) (lf 16845856923) (lf 16845856923)) (node (lf 6376087579) (lf 120956614574106) (lf 6376087579) (lf 6376087579)) (lf 3178761))) (node (node (node (lf 9740205152082650513412) (lf 3244363) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15503532199) (lf 9664659568) (lf 15503532199) (lf 15503532199)) (node (lf 12953559201) (lf 1112503470323793988) (lf 12953559201) (lf 12953559201)) (node (lf 123709890896033) (lf 7231916400593078714404) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 114909770817673) (lf 107212988088350) (lf 114909770817673) (lf 114909770817673)) (node (lf 34637904994319) (lf 9371720695450234617886) (lf 34637904994319) (lf 34637904994319)) (node (lf 1679555) (lf 7305703361494888349704) (lf 1679555) (lf 1679555)) (lf 13503584177088205799470)) (node (node (lf 51129505521691) (lf 107213658980392) (lf 51129505521691) (lf 51129505521691)) (node (lf 516153) (lf 693629112828510216) (lf 516153) (lf 516153)) (node (lf 1531287651155091538) (lf 8191246158425383026700) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 68727731888189)) (node (node (lf 35736342749209) (lf 1144037463741677664) (lf 35736342749209) (lf 35736342749209)) (node (lf 33538661785629) (lf 12617441340) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555767837) (lf 122056797306916) (lf 53332555767837) (lf 53332555767837)) (lf 3293455)))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1335429) (lf 1335429)) (node (lf 123705863938193) (lf 963856091828633628) (lf 123705863938193) (lf 123705863938193)) (node (lf 139101174472861) (lf 1112503467505221658) (lf 139101174472861) (lf 139101174472861)) (node (lf 69825498701911) (lf 122059750096976) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1206980094170578948) (lf 3277151) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11342766217) (lf 864774699392434200) (lf 11342766217) (lf 11342766217)) (node (lf 7822338331541218279556) (lf 6051162634893771505672) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 8117450194722365145136) (lf 16443547845) (lf 16443547845))) (node (node (lf 2080563219) (lf 878296495538143256) (lf 2080563219) (lf 2080563219)) (node (lf 62126769446957) (lf 7084333445201925619756) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465167) (lf 84671790792716) (lf 5436465167) (lf 5436465167)) (lf 1859795)) (node (node (lf 990879889489084556) (lf 878304193998700596) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1368215) (lf 12013633548) (lf 1368215) (lf 1368215)) (node (lf 14967038103) (lf 7305631307199385174030) (lf 14967038103) (lf 14967038103)) (lf 16980353213))) (node (node (node (lf 9463472261) (lf 3424567) (lf 9463472261) (lf 9463472261)) (node (lf 24741763391523) (lf 900814493138354220) (lf 24741763391523) (lf 24741763391523)) (node (lf 12953575611) (lf 1112510064977739808) (lf 12953575611) (lf 12953575611)) (node (lf 140202699579551) (lf 8191237158922709663770) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 96216999387271) (lf 3482023) (lf 96216999387271) (lf 96216999387271)) (node (lf 12483674274) (lf 7379472334386467536924) (lf 12483674274) (lf 12483674274)) (node (lf 40136939708425) (lf 87970057289736) (lf 40136939708425) (lf 40136939708425)) (node (lf 15436906664) (lf 8117504250012521594950) (lf 15436906664) (lf 15436906664))) (node (node (lf 88520954929289) (lf 878307490923020316) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751733905) (lf 1008905280631341108) (lf 106114751733905) (lf 106114751733905)) (node (lf 12396716473473078771784) (lf 8117261023746805940236) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16980549813)) (node (node (lf 86440483642843358226989070) (lf 954870336271843392) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12416622745) (lf 1112503466565697548) (lf 12416622745) (lf 12416622745)) (node (lf 1008923978503880856) (lf 7674728318260832927758) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 17047486656))) (node (node (node (lf 11208302727) (lf 3227973) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113757855906) (lf 1135009370343440442) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806208975238779568160) (lf 990888683031461936) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 123710025212113) (lf 8191147090228696973344) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 97316511015049) (lf 3375485) (lf 97316511015049) (lf 97316511015049)) (node (lf 103915728511141) (lf 1008892085954936860) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646789) (lf 6051252706886319079432) (lf 1646789) (lf 1646789)) (lf 7584178279)) (node (node (lf 120407194837147) (lf 107212987826206) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 135800423866400) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 7305703363693911605260) (lf 6107619411) (lf 6107619411)) (lf 8523849851)) (node (node (lf 122606218076303) (lf 116561319690324) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738222026797) (lf 10738393120) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832853147) (lf 103364830920736) (lf 14832853147) (lf 14832853147)) (lf 3293449))) (node (node (node (lf 110510650499207) (lf 3244369) (lf 110510650499207) (lf 110510650499207)) (node (lf 15503581351) (lf 6198817661073102192664) (lf 15503581351) (lf 15503581351)) (node (lf 12953460897) (lf 1112511166905303108) (lf 12953460897) (lf 12953460897)) (node (lf 1843361) (lf 8191147092427720228900) (lf 1843361) (lf 1843361))) (node (node (lf 7674566190327676371080) (lf 107214061830190) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11879702695) (lf 8265006123018195828766) (lf 11879702695) (lf 11879702695)) (node (lf 1794243) (lf 7305757404690416893960) (lf 1794243) (lf 1794243)) (lf 1007733)) (node (node (lf 33537319477261) (lf 878300894926897196) (lf 33537319477261) (lf 33537319477261)) (node (lf 417815) (lf 738665109102297096) (lf 417815) (lf 417815)) (node (lf 14295916741) (lf 84671925010446) (lf 14295916741) (lf 14295916741)) (lf 14020088513050675216444)) (node (node (lf 53330676293661) (lf 1144040762276560998) (lf 53330676293661) (lf 53330676293661)) (node (lf 95507501207548606221221916) (lf 13288128563) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 12839366271999406669852) (lf 114361021104176) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3408153)))) (node (node (node (node (lf 1597575) (lf 3408169) (lf 1597575) (lf 1597575)) (node (lf 123708011454609) (lf 1134992877669023772) (lf 123708011454609) (lf 123708011454609)) (node (lf 7084401006900703232156) (lf 792721498770374688) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 52232909938719) (lf 8117288053041151606810) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 95118293082253) (lf 3440993) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416524453) (lf 6420178592157042720796) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821735768226848834) (lf 7305541231908302716936) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15369543845) (lf 8191246178216592326704) (lf 15369543845) (lf 15369543845))) (node (node (lf 10268893319) (lf 954870333587488792) (lf 10268893319) (lf 10268893319)) (node (lf 11216124835161333678124) (lf 8265096202707324796972) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 778319) (lf 103363488743436) (lf 778319) (lf 778319)) (lf 2007157)) (node (node (lf 990895282853224588) (lf 1008913530995081268) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1515577) (lf 1112477078286237708) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 6936714440123032567822) (lf 122609976533143) (lf 122609976533143)) (lf 17114816735))) (node (node (node (lf 13221601413) (lf 3522875) (lf 13221601413) (lf 13221601413)) (node (lf 55528357437477) (lf 94567664648236) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325103) (lf 846766897885577252) (lf 12819325103) (lf 12819325103)) (node (lf 9371954918371161129118) (lf 8117504225823265783834) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 113811198697607) (lf 3506547) (lf 113811198697607) (lf 113811198697607)) (node (lf 33538393350157) (lf 774704905331245084) (lf 33538393350157) (lf 33538393350157)) (node (lf 1477224663142137864) (lf 107761266884616) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 15302459560)) (node (node (lf 10805780617) (lf 1026927927893983260) (lf 10805780617) (lf 10805780617)) (node (lf 864788446912544912) (lf 1008908579166224442) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912858284177) (lf 6936696424625011425292) (lf 114912858284177) (lf 114912858284177)) (lf 2023543)) (node (node (lf 86441664369572614550765582) (lf 107215269593152) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 864792845361676440) (lf 9529876494) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123159531028632) (lf 8191345238716696985614) (lf 123159531028632) (lf 123159531028632)) (lf 3227907))) (node (node (node (lf 13355835527) (lf 3162439) (lf 13355835527) (lf 13355835527)) (node (lf 8412526040113757855876) (lf 1008922874427998292) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575613) (lf 882808893070671932) (lf 12953575613) (lf 12953575613)) (node (lf 1843423) (lf 7674728328156437577760) (lf 1843423) (lf 1843423))) (node (node (lf 114910844559503) (lf 3539325) (lf 114910844559503) (lf 114910844559503)) (node (lf 12685025453) (lf 7822176178857304195102) (lf 12685025453) (lf 12685025453)) (node (lf 14027399305) (lf 7305631303900850290696) (lf 14027399305) (lf 14027399305)) (lf 7584145455)) (node (node (lf 837756402579759250) (lf 878296496611885096) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363716797751741530148) (lf 135804450734131) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14295916691) (lf 7231970430594467725324) (lf 14295916691) (lf 14295916691)) (lf 17114833147)) (node (node (lf 8191075032088930599054) (lf 1035945575126450262) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570860085) (lf 11006828580) (lf 68723570860085) (lf 68723570860085)) (node (lf 14698569883) (lf 120957017227296) (lf 14698569883) (lf 14698569883)) (lf 3244301))) (node (node (node (lf 92919001391241) (lf 3391829) (lf 92919001391241) (lf 92919001391241)) (node (lf 26940786663461) (lf 8264852997332330070040) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 1112510067527876678) (lf 1614019) (lf 1614019)) (node (lf 15504007331) (lf 7305793448880598712356) (lf 15504007331) (lf 15504007331))) (node (node (lf 7674638256168252833928) (lf 109964250185800) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015240155279) (lf 963857189192777758) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712333) (lf 8191237149027105013768) (lf 1712333) (lf 1712333)) (lf 1007699)) (node (node (lf 10478164998020239958042) (lf 107213927350316) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 93696104730989123072213014) (lf 1112485874110955528) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1098999269653364932) (lf 103363622961166) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980599005)) (node (node (lf 10625756967207516225564) (lf 138551552344184) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557187757) (lf 13959618640) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103053766813) (lf 108864268189756) (lf 139103053766813) (lf 139103053766813)) (lf 3195163))))))
set_option maxRecDepth 524288 in
private def p31937 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39c2859010a03303b4802c4e32009405e3b182b4a02b1a8435c501381ce142c0c79011858e029a806c08f2019403e070900e9dbf3e3403683ad1dbd403e285818f006e028a804c4b50066402429d500d805640323ecc8450fb140368049006a0170614783500990ea1f7404b5007897214ea802c13f011b0a94045c08b00260232801c4fd0cda152a800c0491f193b861bf87051dc220d212fc29f0739095e12f801704ad3ffe0e8839c9ffb174c38e4fc18a363f027fdc2a7073920ee1bf885110751ffe46a87fe9ff30ee423c488f873a017418080ca8fab1f54447467d8d7e1af433e86aa9fd308543dc4f5d88fe140c26d803b1eb938c623f84fb092d386e2ee81d71fd134be70d8d3f1a5e05bc6b14e1b9c3605ac0bc8e309c37396c0b98e1a9fef1f443eec8d50fb93fd633685449fe7120c27c4ff18cba15127f7c47f00821262766c3511d993fb610687b69fd7223c45888589fd30584721c01b018934e67218d7502ea34e2721c17102fa390a7f3c6791fa93f8e77c831e9c3f0c0c1ce4d3788763f8c0f243d186a211041e84d2b870e07824bac97502ee05b40bd8d3692eb25d40be81751a5525d66a281711c3d257e4af897b061a25d27f2c35107a13f8e1c384789fc3114c18f4fdf845e0ad27eecd2502fa38527edc55b0e3922ee45d87049013228c40447d591621f527ecc88d10e901ce0cc80a280e301cc00080709faf04ac1124fd589ba15327e8c4fb1fa13f4e1c984789fa313442a24fcf9192227a7e6c053019a031a32dc5d10cb53f2e0298037019a021a7e4c6690c15204e42288129f8f114c0ff4fc59f121ee27e1c47f0076136424c4fc18a2a147c75c48b983ae065243fc8b910fd3efe0e38f949f7b13f433785469f7717740b14fb989c215327d0c03d1f413ede27c8fb5890a1c727d9c12b00d53ec61668f089f5f08bc12a4fa983023ea40514fad877611e27d5cf8904493ea627881609f4f00540b24fa58ad217ea7cfc03d045e3e7a420c8b110811f9642287e49f4715e43034fa1859a02a2408c8b11021223646a888c9f3f0b3412a4f9d8196014c07f4f9b80a603340624f9988fe141c01f869b09313e5e02980d501893e562ee81609f2700ac04c4f91905221e2321c74d0e92190a7c7c74d0e9218e27c6c02b00dd200645888008f1708bc15b47818f021e2c38e4f8b845e09627c4c46508ea0e727c3c35506a6009a7c2c28704853e0e13e80889f0304ac0fc808904fa0c8a414c89910513dfe0e6863a9eb300cc7ac4f7d802a3dee28680a89ef3142427c41c98392072c1ce46418a0e02a231ec64109ea18f27bbc34f076e0d9a3f3c7e711a61f3a7bacd3d02e6395232dc65b0c1521c643884ea9ee7215443a4f7180663dbe04c85391edb1f94422887a9ed702643ef806f0fa7230c3e94f3b8ad21812470cf3b11c13da6791835c9ecf05e471643c5869205241e24f6586920f127b1c8e311c13d862e781b102993d7e7ab809890ab235442a4f5d8af2125a7adc7fd0fb53d6604b848b1eaf1f94422885c9eab218c46187ea9ea7224c4698872909f213c42888de907b238c41e4f5182e63722664c17319910d9639983b9069e104c12883649e9f3764690816b1b913d36344871c9e97046c2a9858a83c7078c1ae4f4989ba15127a3c13f01093d162ca863a9e8715d438e435b8e820e941ad48838e821c9476887511e76220a76fc28d06fe3b7c40e483184c63cc23e2c7c510610d761a3835c9e83236c43f4f3f9e6604ca79ec34f08260ecc39b83669e77238c4624f31875e1d047984f3990460a3a425c84b1193232c4644f378e6e3cba79ac1351e671f0c467436b869e0daa798c28f0ea2208e41188b711993cbe1a783b306cd371e0b58dc686b71d441ad81e3905a231a0eec44903b9077e0ef839303c53cb60fe87dd11aa203a795cdc702e6380a794c7c5109d3c9e33386049173236c3fb47c98f9222e43824f25905a1fda791c849105b236c41648338f9220cc1bf482191962082457c8e3115d3c86098837f1dbe1fd245ac8b711693c7e0bc8dc09e3b1c541ce4f1b8ebe1c7278cc73b06d13c5e2718f15827e02225c4c4b517111fe60b9816b1bbd1f0e3e187f89e270d443a487670e393c461a7836486d30d3c1b44f0f8eb20f0e1a483c29e1b138c0434f0b91c6220a784c22f05613c1e2eb816086c70d3c1b14b0d87560e945864f058852116c423c37f1dbe211a781c47308c60e72780c59509553bfe173850d007a029242bc8c310ad16363a3858c9d9700fc76544ad890212b277ec03f0a0e029216cc2d901493bee01882bd01320c7477cc7dd11aa209a77bc7e11deb22c44474ef384661c72778c85b1037226440d4eef85e202ca769c0311da6026604780989ddb00d414384b71dd7012403740b3812202ca774c2c9146d3b9e17d80c69dcb007400b82a5010d3b8e2c48705110a3b8646d88ba90bf234c42f4edf91c620ca76ec04f01653b6e3ed8ed991a61f9a09bc13707391ff646987fc9daf1ffc46a87e89dab14040524ed3848a1f7c40cc8c31031153e29480c68a9b1534276854e9143228c4504ed18aa61622767c74b04de0e72766c4430ece0f42765c50709313b2621581f308b53b1e3a48ec584ee1aaa761c5a1024216fa760c2a3052a0e725a6c7450e8e2d3275fc3a107aa11523a7c7410e9d) (ReplayFast.packedGroup 6 0x44b62bc84c1092d141e01f85070af2135c24b512b8caa1812894c5090da1449e09580889ff70a5c7fd508f828604ec1ce40d781ae423a892c5d10a121954303860b0af615d43c18fb6a11f0bec84751238ba23de2890c51f0fe5447e0aa82b6a15b08bc8564e1f8602387a88ec1d903b60e7209ec6490279446e3e887dd1e91446641f8704a22f069488ac5cf0299444e3348604a223016c02e839c9fff07547ff4837910220da887c5530b1215bc7a08884a21302148848088a21b165429585dd0cbe18ea885c5c9034620040a65109854a03ea883c83b1111441687d81fd220720443f651018d26125287fc039010a022414c80faa1fb018c1ce50fb8a4206b405850f98b1e159a87bc04f0a3a068c0b590f581623b6c04b50f3808e01b2868d0d1012d43c615882b504d643be21f8304a1d7143487550ed8a1a3e82875c2d50151404628680e7202143a635484aea1cf0af404c50e58f06438e38e90e18d4e437e1198680a1bb19ac3c6860aa1b7433c76e408d81da0232041c0390105436617b82b0a1af14840d880b4a1ab1d8c1e84f97839a14bc7cb50d3813243467ab848ca19f1fa43ee8098a19b1cec1b550cb84aa096434e8366a1931e3436950c78eda17d2862c7e510e1430e7fe84f8a1831a0c24650bf88fe141427c50bd8bc20f3c0b250bb8a423b7a85cc2c90da13fbe2828feea16f40d43f3806aa12f148484b50b580420962859c52320a602ca7f7c69f1fdd426e15e828721364002858c69505361afa857d0531db942b61678258a15717542eb8fe4a1530bac853c2c90561427e284869d0d1e427a852c5df0e39428e28486cd1fe71e4c3c18ffd1fe61c72850c5090d221a2484fcffd0c16181c3c18f42a13b0af4776909b9fee3e4a84cc7dd1f25416682c8f92a12f06c40585095859e1b4280fc0410d3e407a849c50d006e0384848c2d50149423e16482a50679415e167822f0542415a846c5810b6d422e28286932059422676d8edca10f0b2482850858fba0272841c7870e394206284907f8f1a1b3283ec6770f7141ee0098498a0f31f6c04e449b80821a7c24d50778cee41d63dc87b720e71d7c3d2507188861d9c3d24f4d8d223d3241ac687112620d2837c4ed0da141b6062805b073941ae3b685faa0d33f943b186d2a0cf08cc15a50358a4640d2832c6830da104060808150a0c714bc31f50618aee15f438e505f8b92054209ec5c30bed04de09e8136a0bb217482dc7e5012d416601984b7200208fc246505780721a5412c50558d2a1b42829c2eb1e113bce21f8fe482b7056c2ef85e11de60ad2828c5050d261b42041c2a10105413e33b85bea09b1da41e8504b899e021a824ced90161200640087ed0161411e335860aa08b1ce42bf50438932125c2bb87390d161c72820c2eb016540fe02c8026a07b1654254503ba052123281cc4b7091540de09f808a814300f416680a0a06b011c77750338f4a1ec2818c6770b7940be09f84e30b7d4036330863aa00f170c4384fd78a5a017c17580ca9ec317240a74f59802e0ac27a5c44b1fae01aa7a4c02b012d3c0602380b09dbf011c0594ed18a5a017c0654ec3827e16f275fc099000202ca70dc2a10111238e1788edc91b706c445488d9800e02c246ac4cb0959234e296805f0189232e02387db1db202ca461c02b1dbd23060478f58917f1d3476148bd8a22403245dc511200d0d6e393835a916f19cc7a448ab8e8e3d2a454c0931ec1228e2958f008d4b1d14352448b88f6122a247c47b091d124623d8490891b11ec24645878e8e161a2c4c7470b1122663a38ed08ea71d043a947518e821d422c5c7470b151e763a1879c894b11f425241538126054a0a5c093029505460498150829f024c0a7449f88fa127a251c47d09450536049814c816b024405a435f868e0d7a057c091015d02c604880b0894311f42504851884e3afa04bc08f012d026e047809a813b023c04e48458a5e386a41fc851107d202e428880a8ff721443fd47cd91961f323e5c8cb0f951f0642287c08fe321143f8481591aa2052008c8d50021205e46a88168f7b228c3de48879146221a440c8a31101200e4518802912722dc4554869916e21a2437c8db1175041646d810490db236c46c486b91b622a2115c8e3045501464718050900b238c40248439132210a3dfc8c30f7d218e46188628fe7234c3f947bb91a61eea41cc8d311251c164608704906f22fc3824835917a1c12275c86f09d5205643684ea8fe721ac275437f90720dfa3e6c83706fd1f1e41a837e8457205411541058fe60412028c7c700a11f2e3e580508f7b1f3402840118f7a00423e0c7c100211efe3df80108f771eec0084edd8a3a024476e502d80761262586c3af161912c624084b08953120425447a58e921e922b3c4830acd125e23f8496821b0d540864367869e0d9a762c74b1d891aae3a586aa895f120425744ab890212aa340c4850d01125623f8494893711fc24d449988fe12622d0c74d0b413c261678f08969b1d045a64ecb88fe3b2a815c5690c0d22c606d805f0a5a3b9a44bc8b1112d40a642a87d0a04f0a6c12c4fa38cd63e8a7fec5d51ff9070e0e1839c9f47140c7d14f458a563d12812c4ed09ea181a459c89911653dfe2978f7ea04704ac2dc50218d161a5c38e501f8a0611fc2bc849aa03b0b0c17d8f08a037)) (q (ReplayFast.packedGroup 6 0x120490052bf8096069c0585191a32201b295ec51b25094aee02c84aca573226c3f880b0a56f072c76052b58a2e011c29d917ba2f601ba959c4b9117645ec8004ed58b92068c0a7414d806e3b52057c1a303fe203c40687ff1db202d405784e5000e0532958c17b1f8d08b6148822d04a94a1e1729286a55f1a74347871ca55b14bc06252ab8a5a21e443988b31072189c31181a10b02032c25882eb0d421bc2954c1cd0b2a032c258863d05d61a843cc86f0a54f191c952c5130a79469e28891a6a54713c4368522d835a48b2950c1ab1e014a7e1e482b2a53b13fc2a4529b859e3f7a94cc5150a75456636188349eb3034417d91591eb202928acc4ed22b14a5e163850d014a4a5600b906985620ad417c9068a527143417480a6a523114c19142d98a0203ac16c528f8b9205bc0a6528d82ee02727e6c02f0976122a7cdcfcd1f3647d2945c033091548d626b857924694a2602391e5047e3e327fac4fd1fe94a1e11783c905694a1602484a2a05705a4815528389fa22da940c0c5044a016c02e8f888cbb19747ea527f8ce61532385c70b0afd49f634a86cea4f719cc2df527982f2416e2fc905b112149de0858566a4eb13fc7f85273819e0734469527189021304451526f9eb6025a233c467067549b63c786ce9def3bdc04d526b8ba245de2849176a4d345047075267874604c2932c11b113115ce2f6872b0ae5498e0159252a1d3018c87450fd80c243f2930c07f077a051292fc8db0fb549760eb8166a0471604811525b8b2a132c2da52598ba214ac31c52578976011c28b87db0fbe3b643e980b3016201bc91581130866098c1d68f20a4ab05c446d5253808e145c8cbd19700d949468c1853ca49f012425b806c8943146c250524d851a492e4118750a493154c2b75247808e145c78087e7245549160b591d0a487017c29684aaa48312ec29c523f8a2a1bcc29d5153884e454a91ec51d23d948ee28b8538a47306c478052378582027291ac503092948ce29480c4a4631c943a8522f8a16064c054522d808e4644037503b805e40ec915c4bb005e01b2914c0330131489e28b80b2a44b21cc29d48db8ffa3b6429088da9e673ccc09a51bd876246f2911c6891ff9421686b88a90fd2000c8425221808e013c64f50d18066434290fc123004d1e267fe87890af6182290ec047015d486e2bd8ffca433145c05a52178a2e14ea89fc727227d485641e88d6a427138c2de521180663d7c245520f8a2214ea906c04f008e33ba905c02d2413011c037520789e202a400b82b4a40b0aa412782b49daf3b6476e48a9a1ae3b5c45444a78b42129c2df5049808e41243ed5203834218ea900c05f114547fe46c814c9def3bdc2fb51fd8b86144c40a51fb8fbe1f7442b8875091614e42b486450c11183e02784a28c131824278860ea3f3140406980a2a3bf1f7476c91df012d47de0199198a3eb0214043826b211d44d601b9134a3e714a42a351f185f647be235833ea3db013c25051eb8bba071c31d51e985aa0ad28f3cf6d0a79479601580471dbe02c47c6806d0866044c18482631185478e25a917ca3c321cc29c51df800202c28eec4f10792476e0b291d980420ad28ebc049094147567b9848aa3a705cc8e8c033012d473e2eb84f8a26b143489a51cd8e461d3a798c0691e61472e08981f1026947263b084f8840f081c05c81e4a38f12d429c51c589fa19bc2a551c3886e3f928e0c05f0a5a031a8dfc72b07520fac1ae51bd8e4a04c4799cf330ea146ee39b87631fca0e0c21f8f091e2146e62158456a36f1c948cf51b582aa0f428d9c6770b7146c628b853b230602ca813c4ff0a891a6e020822f0d36409a8d7d175117545ce0bc917322f946b622487a4a2ef19a48bb51ab808a03128d4c76d0da50b6601e82d8a29301242e19148903f0a3440f8686a34f0124017847b0fa2218443a806d094214e4096864b03ea025c46087df221e215c397848ca34b036c0e68224a34319ac8d051718ba245c28d1c1850bae181a8d0c47710d71e343dc481f90d6207a8cfc751109611528ced19b1eda45f28cdc02b233305e404b5197a2f614e28cac14102720e728c9c5970251464682487cea31f1efc3ef518d8a5e0734062518b838e088a8c4c477044d461e23b8342a30b412443951838fe221ea8c0c7f310e545fe4398ed91e0145f63268538a2f71f6443d517980221f1e08287c6a2ef1e34302517590c621da8b9cf6d012d45c6297863aa2df3db404c516d8b922052831c1cd20c5441e8838588904b3b64412516b8a4206b405a4ef19de21232845c73b211545a6246885b10ba206c3ec8245001201ba8b3c76d0da945963b18fe4a2c71a4c26b8ecaa1231434848515981a245628b0c27d067945661639158a2bf1f64037515d8cbe16e28adc1d90189456617d80c7003a0ac28abc855091945562ed85d92041454e41d88d0a2a3176c27c514f809e1474058514d8b3212aa8a4c5c70b8a00bc25b84a100da04548a4514b907a0f0a8a4c48b091a1284251856d0cf63b8a8a3c4e3011545161cb81e4a117094c78844db89b6422a7cdcf9b088a3f328a1c2f10169450602c8481099a228a777c5231ddd44fe1d28750a27b004c89c513b80be44e624084cb114544de4368774a26b038c899c2e1014944160d68649220944c609e90fb0fe22242897c1a31e01) (ReplayFast.packedGroup 6 0x43e2970c50b25c14bd620892f4a623104c988537f868a30345aa92aea6d700cc9b5537da6da14ea9bdc46b06854de61b38256a6ef148c76f536d9ee612329b0c50921914d2e1528695260b138c35f50e780660b049828098a1671a5461e50af81e64d2a825c5270cc64d2a5fbc52b0902448a14cc5d7030a182a077c0f1253902b60568c0321662d9c8578bf701de0a645fd44c988720c1214cc4c90a4a3fd2077c0ef21662d9c8578bf700b2439c5ed8039012a02ac299904b09660a6498cc2a101f6021a14cc69505321afa825c0ef17a602b460190b316ce42bc5fb904b10ea4cc48a08c08a097142401987dd10aa4744245817702d615a45f58bd11e2b1e5c9b040efa1662d9c8578bf700b2439c5ed803901de2f8c14c80ed209503be8598b6721ce2f6c8578bf700b202b460180ef17f64c6401c8f14a6331424019923f10ea1f7442a8099091a0ae415f868317d61e5c36a40ef81de4db2857c03308f602441a6834b009e1efc3f590e7215e2f6a873c0ad18061424019937717d60b048738be305924c64160803306960d1c8328248a1cf4ddc5f582c1015a300c284803306960d1c87387e31036092483fc68320fd4dde0568c0326e314243cb936f85a61b4a9b5d0e7057a4c163f1881b26d542ce0568c03006611ec048834d0696011c3dd87db1f260ae48598bdb05822fac977c50925dd42ce23d803301220d341a580470f7e1fac02390b28c4b170c312505f8902149427f84f8815b02b482f8523006611ec048834d06964c14604914117ee013c3df918f0fd605a40be81791dde4dc2982c0ad20be148c23d80910b8613ac5e991f70c9206b43ed8ed910721fcc05a88718dce189a275c4df01de4caa056d05f26de45045fd8523006611ec7ad8c0917a2191c2e184eb015a21c4953887510e61f7476c809923a202d415c816902fa06845f591d9879247640af48718122148c43885c30c8e1bcc36c8be320322f4c8fb81ad0fb620e431348718b86191c23d91fd10e221d43f2853d23ee1bcc5e9901917c502b62e186470a4602440568f5323fa4c1444a93758dc2189a7a9c5c30c8e1b6c37392a71ea6189a275c52301220d341a587bb0f7e21cc3f584eb0a7a4dce36d80b2a6df2fec9b78bf6a0bf417c291803308f602441a6834b16ce011c3df918f0fd605a40be8179206a4dc605881a117a62f8c5f5867501e611ac1115365857e4d92451c48111454dbe28b803308f602441a6834b009e12d43dd918f10a621cc24585ef0a71417e5fd8b670a2e00cc23d8091069a0d2c02387bb231e214c4398fcd0bde49027adc17323a63d6c1a6834920bd463e1a6834b0066463c8e8530d80724c329b6c52509923ef29b5c34b068e00c4124502ba51640ac8e8536988f623029b3c64d0bed190601f86409f0b0d2c1a38f8484870d2c1a3803104853c562598f14a6cb0d241a3817726c940862ea9020a6cb114c1fb522b809248aa9b1c51109724a12895c5d122554d862eb818b0c194d7e1e382b2a6bb0ba4052535b85e23bea9acd08f01114d5e9688f6d25c93d1e02980d51e8d4d5601282b0a6a70b540a653518a5613e29a7c16109ea03129a6c2eb1dbd4d2e27f854aa693142430353478a26191c29c53318a264cc29a2c04721f54d0e2e185f8a68313fc82ac2db20a93ed62418fb4a3f306242eb85010a5247e400c84f8a2cf459c2fc4f9989ae3e6299fc02d267b0a1c8bd40098012091299dc05f24e1458617591608a3311f42e185190fe53e8e2eb81851f454ce63499234a66f141426993358d261262999c56922ff141426091008937141424d512d8a0644b2826c51722fe45f20aec15d20994cc63258538a3db12dc8f652b9835a148432485c325714cbe28b917ca65b1484058515fa2be2172995c6750a9944862e19120a6530af404e531f8eb21dda394c7290eb21dd2697c729263d25d64ba8d2ea64f186493253258e7a3dda991c72326430ebc3a8531f8eb20f8c3ba531d876248c298dc3af0ea54c6640d87e301314c5e41e8f0ea33f1c9c8cf428f80d20a3a98ac7210ea14c4e396835ca6230ecc987c7371e214c3614c8258a6171d5c3ce53098a2e41268248f48a60f21b446353058a2e14f443a8873102a3b6400580b0a607460c86b53018c1a1a0c2b48490a5ff1d743ce511b8056011c88d806ea5fb0ed439d825106d14bee34190d0a5f302741fd92f790821f8297ac73d1e5d4bce3c786d2a5e33c0c3d852ef8f2e1b4a976c905004d3ea60e281811f52028c00d84ed018947d622291f4829b03940a652eb86463be404d52e984ee0c12973c7a3039e18fa95cd2b90c49226e3f8889a9f233e4418f52e582f2026a971c1a302d602d43f487dd0ffe025c001814a86c300e41b0829d04a93c561508f149fc30aec7f052e183264b3a96fc18901514b7601890e6a5b705ac04b52d9850e0af419152d780be009a8f9c0dd23e54a4615d9290a5ab40d41788824a473148491c4825904a0c72967c03d259d4b4e16880a8a5a3193429e410187820402967c2e301514b361de82a8a5971dfc38e517b809212e48bd52c98a5a017c46984ab0342160431252c78cea151a962c397055145ee8bd88baa5870edc1b152ab80be21e495588b309d21baa81ec52b20794b0602c8086a3030f341574fd99fb217e229bd1810a6d3d661638f58a403))) (q (q (ReplayFast.packedGroup 6 0x14409a80dd09fe14a4561834d06920d2c019847b011e1a74337879703223ef4304860b096615a42ae85c10bae175424592110daa214c3fe87bb008a03140d08153181e0af49bf4ab3a1a212cc3dec67523e51a7634e87bc94f3311c7ad8c0c8d3b4e8409ac05109fe0d141a48347006604d453c8ab5158e1a0c9b58ae5012e1f8c3ef884310ae195c248869d0d1e15a458e82bf26ca0fec5ab876d15652c76341936b21652b965e9817717d52b1e8948a78956b04d40288ac3152606da53cc13500a213fc2948ac3186a0fd40db868321a212cc381c6730a89195e61e936518390fd60be8c0b184506de27f86d0826b014427f8529158600cc09a8683036e1e5c5f1936b07ea195c34e868f0e06025c3ed87df0ffa215c248856914f21e5c27f834516aa2ace7fe8f2694f315a41a6834902a21704793470389fe1a0c3cb936b07ea195c347869d068a1c0c0b58b571ffa4a6c7bc83cb10fb120c95747038d1e1a741a28b551ffa4a6c7bc83cb09064dfa32bc033183a30340b5906d012e06943ef8c4b10ae195c2e88f3b09210fd6341936b0e0506de09a868315862f8c9b583f515862f8c94381350d064dac5ed413580a204d43cb81b6826b04d43ded3a3180504d609a8703a50e2f6a09ac13500a20d241a382bd25ba1f8c40d8f85036e07041b681790e06103420d8b1c8e070d241a38ab3080e2ad21b6c0d916e107065c880d981b24e3a0dbc4ff0da904d65618be280a32b0c97c86830f7a2b1c0e081e725f21a0c56180ad0e060ddc1b6834d06ea0dcc37c834b068e00cc23d808f15264dac5ac84bb096a42cc15f80990fb61f7c3dd88570f96014424888070fea21f409a81b707ea17942b741b783ce051c0e281b715ca29e45bbc73b1eed2d6e2f090a4958f2b1c97c868326d61a545ed43f587ea3d6c9c44ac783824be4561834516b62b1c0c8866b21412b1e56181c127424e7a0e0d2f903821a0c561803315264dac85982bf01321f8c4218ac696b300cc246885710ee48fa0e0d2ef03811ef6629936b0d2a310a1fac6951819070697c8ac30f7a30d497b8c350d0602b4019939907ea1f8c3ef884310ae12442f98a9326d60704563d3650d2a30720e0c1c118452a4e3418c4d21ce1a5461d47bda5f20f4c3de8ac7272a07046418f5b182507063418033012e1f7c42b849121a2023c23d918f015a0ddc1ba84bb096a1f2c02888dd10fa1c0c38086f90ade1dd40e047bda5f21a0c56187bd18a64dac9438c428f7b1a0c56180ad06ee0db41a683750df20d2c019847b011e2f8c9b593a70fb61f7c3dd8857091a12ec25a87bd00a2233c3fa875106ee0db41a28349250e0f2494f8b5916ee0c04181908f02662a4a9d3d287188e47dc60e4ef3856a3bcc15851bb84ba46ec36a52a58c964a9297bcc531c0230bc8fb92f726c94e9628a853c87eb00cc04c809723ee0fd461153a39eb62f429d0c183038a47629cfcc0f1eb631529cec4f10da94e6e278878f0da94be656186cf0eda49b48948c0317c62fac1a4834700664be29ccc349068e00cc61a81c1183e308c97cc2bf02fa4be261ac03318c6315461a9397857e4d9497b8098838347dc0bc864d03821f8425d919d1dea13942fc41c19eb60ddc1b6837506e611ec04791f702f219343f087dd231e204477a88750bf2478c2e187cb00a2201c3fa81c1026607f29c6c5090f2e1832561cac3270b02b45df5383a3ce025a988c52f039a032296dc019004a0952836c34d069200cc0b5926f02953bc629780ca96bf1cec7884b53839241b2564c74b0d6d2b0e17d82b1003a0acc80e8345068e2b2406180c7067a0cfc21d84ed0a5e4e1436990710ec64c448e191b5038a07445618ec10f1a302c5ab4ac9a03a0bec9c680df01b62b245a98b771886307461e84bb0a2a05dc8ce90d1188e1a0c8944b5385f60ac400e901d01be036c56482b316be2d4c19d8ef10d06439c5f54ef1868e1b4436784ed0a121d8c98880cb238646d40eb90711586302c611817d1869302e0bb817918c52d7e61793831c012d4e13e82fb203a037c06d8ac9271a00cc5a9868321ce3bc425d8b8096a7145417d901d01be036c56482b1003a0acc9c683450da21b3c27685090ec6032c22083d103a23b045a98b5716be12ec8ce4ac9a71a4a7c936868308da0cec13e8ac91816310a564c34b068e00cc5648247185e304c40d816b0fc6025a605cb77183a303425d816b21a12b261a583470066091c778881b09761f8c5b892db16dd2b1e6058f5b18692b0e5648ac70dc22b0a9cac17902d63062778c34b068e3bc29c1c17727054e4e7608f0306754e4628487970322196a778cef1048d4e3e29484e125394e3605680d7177d4e2e01984b526da483a9c4c695188d4e1e28c88729ee712347b99346a70b0bec36982b308060cfa9c1c033012e1f8c4218349068e0b0487383fb0d061db43675381a3ee3db49684f5389ce3d4a8dbc3ab236d410e26b9042a21705bc8854ebf8a2e3afa916c5212459473e28591cea3c714448f1503b897640ea7c2c02d1f0947b628e91ec9dab05bc76a52e78cca4b9a391c7230ea14a36015928c840f1114103422b869608aa082c34d02090d6e1a3835aa6bf0b4c9af535d8a1a4d72116c03904593ea60678fa88c1f147430752ff88624bfa93ac52724e91a6e161869aa377101c8dd50f98bb2) (ReplayFast.packedGroup 6 0x4eb60e38f44a75714843f953a98fca3e4a9d3c01d002e02129d2c059095d101e20382b4a747230c04b5191808e46429d0d1950b794a2642a887310ee123476c87d3251147963e887e923c9456e335915aa73f05f46c353999f263fdc87950d38d06434a9cbc7490f6d4e5628b869ca71f071c0c183c91f75230e29180470fb61f7c76c87d3016202cc461806ca71343f4451538581e64caa9bfcb5b02cd47568ea853aa583133c960536d8ab615fa9b5c1a10441230e089843305e6230a9b2c2eb05860cea9acc7dd10aa40aa33cc67901e63f529a7c4f309de152a7a1c57b1e851f2e01986050c1615a40b487caa687175c0c5860aa5f31e8c3db4c7f956a31fa97bc5150d394b7e3249342a5970bac77d52b782fa3802937c6770f6d492625b90009fff3ffc76851f382d649bc8f9521b8b4216ea361c65f0b2e484a2e6c6c30b9a1fca903c5d702cd47ce0b59116a38b45046fd51ab8db2188a038c5bf00e21afa8b7d16f241d386e019809924221f6c3ef85691c35456e0c88608a2b30ecc1ce512781321f7443a923ea1cf15fc2dd50c3830a0882857d2cb0afd3ea68578fa8a16b14bc0e680ca9f5705047d550b38b02068431250af8026005406781c503024d3a852c6830d6d3eae33b8faaa0db1d343a4863ca06f138c7a350239ff604dc0454fd791121fee3fd81309c371f4c42f8e1a91ab14b446a4f3b8b023cea7dec5690b0246ca7d3c6c122b13e6e99283670e6e1822041c0d500a604fc0414f8b88f6217c8a487f29dc715b42b58ee29f0b221c2c44f5b89964b227abc1a50b9e189a79dc6690b713c9e1cb81449e3f0a1c1ad4e43899612aa70dd1d7204648aa6e3cc232561320e3238ce298cf06840a748378aa620dc9244c638b2a12c2629c03d059a3e2a626c09306d9312e01c84e31c35311e21d841508f1041e083802698871934752429d80064a3a148c29d05220e7261ec301060630d261dc11d073930d62719358971f06945c74c2f84fa449a3d9c6370f65308e18f81a11fad2e3e0b68fc697172e2c5c784b718f92e2e25d84b517152ad62968ab4983b14bc0eb8e4302cd304e2e48c129833097c5ac4c1382de17da608c50b25bd302e1178c0a84bf0a4c12f4c0f820e059a606c569025616ea605c3c905960aba168c2d10792061c8ee92071f4e02a25edc66917b5302622081e09807014c06680371f352f6e305921b0c112e460bb81fe970305dc6ee4b6f80a600e47c347f98ff23c7c6e74b5d84ae3cf41a14b59802a42d25abc1771b8d2d5602d915a963b05dc53c4ae589e21b4a55ac74b0e9a017c2584ab3838a058a17ec2db0d2a0a6c5648257069e0bf2549c1771c0529e66ef817d1bad1f2e04e8f5709151efe06d82ff0396030a17ec0db20de1efc17e82ff16a611c415183428f7f036c06380c9067a016c95b470185be1be63cb86ce8d3b45bc29d465b8e9612c232bc2df25dd157628490c287ef05e409e43f58a121b321bbc4ed0da50dd628d91d686e74db4998436d8a26173c3f94071825609f403843478b92170c72043458b9e06940a7424385f60aca0e0c5f90bfa1394244853882a70bec94f40ad86aa0d440b24051815a01445df414b896a14ea028c14b0a52070402880dd23890146028814b057200cc04c87e304860b4c421815284870d1c028834504850d1e0e0814b0a522f8c33790ae868b01440a582d306da05dc54942438592307a0a5c69d156a2fec0e0878d00a20ae401980990fba21d423d808f06960d343ed87bb0ffa1f8c421881b038214242f280ad06ee1c041ba83730df20d241a383f503ce15745f583fb07ee1dcc46e88d7100a0d140a582cf181a3e1412187cb0632054625a920e829705440a585cf037d0d160c283448abb0fd40e0850902d215740b8834517a115761fa81c10a12196c02882b9006602643f1881b18ce0b3c2898c3d23f63e1412184b3170209f406a903687eb014415c803301321f8c42181c10a120b3c32b936b0d061b321b6c2c918990706572852900a20ae41a6834b006611ec04780990fc61f6c40d87bb008a0fd41b680dd018a071416781c114f23d6c7c2938f16dd0db61fa803300a20ae404c87e310862b9434e815382a60b3c32b415380a20ae401980990fc6206c7c2836d02a603645c041c187ea014415c803301321f8c40d8ae5188e3e140e043f595ca14a41fa869d01ba2acc2ae43f580a22b9434e87bf07ea2a4e02882b9006602643f1884309fe0d241a382c9189a0fec3b68a930d992b9655a8ae517f601441678c03057200cc04c87dd10ea1f8c40d8b1d16ce3e145ed4b1d9f2e302437992a695cb2ad434e8ae5185e054c7004ae5860e30d41fa80ad27321db402882b9006602643ee887515ca014415c803301321f8c40d8843059e195c12187dd10ea0d241a383f708960c649d286450f712b966118ac78c9a2b0e37993a4956b2f8c559c2c900a11efe1648c548d3b0b4c02843458bae411a0a9c033272d01460289384826b08bc779405180a204d406e8529238a054c028813501ba13fc2948ac30aba1a74341834515661efc7ad817d18211efe631817118310d16341936b069a0d141a5803308f6023c0e280c5003601143df918f0fbe05a404c816102be0afc2ef876916ba4abc61e469d836e01422aec47b011e313462a939f02fa07148d5918e82a7)) (q (ReplayFast.packedGroup 6 0x8dc03884ff0572179ca058cc528421a0c868816927aa05cc65b837d1969179e15c82370bce01c401994210d061234868885310ba3b643ec920904fa1f0433c8a79163a28de0bc8e028f834dec3fc929f05d64dda11bc07109fe00cca04807109fe08dc32b940a846f00cc03884ff21721a0c246885d0fb2215434a85e700a248248798657046e0b045ef852323c908de15c84ff21721a543698783075a011c0198683091a214c76c885d0d221a24028847b011e2fc45f78bed1bca19e438e8ffd1f6a08dc1408dd70aa23de43e0812d0a1e504a2f3c07109fe00cca04936b28421a0c868939f02d20ae46c38d7f02f205cc6bc8d7706fb4dec23583c925fa107a038c07119860df403880330bce02643ef8857091a1a0c3e987db1db2014404a939924122ffc85c85090a463c840f380f7146d0df66c280718bce014403893f706fa00cc04c87dd10ea48ec322941b242215a46608cc5268e496c66340718bce00cc04c87df10ae123434187dd10ea1f4c9088569194a4fdc6c393471b12197c70d80710996360a460c29b0d2a2d7493e473f85724d822f3d41500a200cc04a83070bce03dc39f8cc317fe23047008b8105824e8a460c6571c2a148c460473f80a2301486090170a2e1cfc9f08bd714f22d62860c517057200cc284940d2815301632b8c05202f32dc9f08cc4980b0ae428b803327f250a239fc517180a377c8c88b588bcf014439f85e719862ffc70a852316b24adc460c04717fe0ae402888c116b300cca0048c1806605a40b98dcd23b247740d090b9218202c22f3c051006611ec0478517202e2d645b58cbd198a0b040be88c1012e43442b5856d0fb61f7443a8fa70bce48ea5acc517057201448e9923b16b211dc9a64b598c8a0ae4019816925120b040be81711bda373c14d8695253649f4784825716b24a8c21f8f3d02c2071c83a528982d2380c2f784772859474e019887525121f745f78c0502fa025a80bc46b202e33148e9887527de48ea8e9c2b900661f7442a809723a612340b48cb50d0647743685017806611ac15c934d02d2405ca14c6fb09194d3628b911b1e9209f43ed833b1db24d3239fc5090cae50a4284873f281732f4160905519711cfe15c80470a2e19ac28481e700a200cca0590b902d21a0c246903b10a6217480b93f91db21f641979209249a3c8439f90a0a85b405c245528980664a2443a54299c020b0482a8deaa5f714243678ae525f6182aa0ac051194a36149b58d87285235fca0a8d79285714548ce5429978211ec04782c102fa3d2446090d10fb61f742b5856d0a2a21d47d385390bcf179c3f95415a6d6361c15c803308d64fbc28a924110ea1f7442a809723a612340b48d770d06477485c54038a22500c92053ef8c8a4fbaa01c5110066023c43a887310ee1f7442a87d320b212342458f8b27ff1cbc2b58fa6a6d7142432b8d7f058241546bd521da806123280bc04710a6217442b8ed90fb221dc9b54ee9a02e3bca732cec50d6d28de77482c900663e4c3ef8857091a1a0c3e9920904fa1f8477a87db1db24e648b086cf146e0cf4272851d0eda132c1758e651d6e48740bc93fe9dd30144a0d837d1dd2337c9f08d0286fb00cc9e2837c9e430eb40238edf0162098c79046fb8d0650721bed211006602643ef8857091a1cbc3e987db1db2145c7b8939508f6023c9cc9209282a3b7c1d6837d0df604c43fb8f410ade179c36d87f2a84f0b24369542581321f7c42b848d0d060a94982542389ba49d2774c4cb1dd1386e2888e1aa41f483c28893630dae3e2aa10c4ff2171502604c87df10ae5022a0fc6a10d79507616f926ca7ef00cc04c87df10ae4fdc24650158d064052a0dc033283302643ed885f1db24f649ca54179db2217c9ec54159f2600cc9e29256a82744bc95087c69e43044c2198f20a82308c415b487f8ade21fc098540f899601c2a06d3f92811502ea0390d0a5f705a497d504b81e6412aa04c48d280f1a0c85c537b81e64deaa02c4cf09554d7e17c935ea8071a0c9825401a1a2025c88d87dd047e47928c8c51700664ee492081ed83da07d48c853ff83e217e20e0c6830fc21f743678ef510ea1db40e053fda546177c7a6446188c20d0a9fdc77d0e394fe6429885d1db21f648b051b38b2a46ca9fbc68327eb142485c536ba1e6145c91d80b1025619149b553f3a47619149f8c46d27df1e3c3dc5161a412458476f53ed808e482428b916101654fae3b684249993332467053e99db23b7a5c0cb811c0111c6239833a85af0b5c23853e788da0d0a9f2c52f03ae0312238c46d08e14f8e3a586bca7c34cbc9efcf6d23ed4f7617593baa7b705dc65e53d99dba1b7c30753c78a4a4f1a9ebc17702f233e29eac17919894f4e76086bea7a3137493f53cf898e14942a453cd82f237b28acc34f22b1430686087e8a79713742a453c989ba1afa9e3c4c71fe94f1604c87dd10ea1f6c76c851727323c040f8923aa7870bec9dd53c190be1f6a9dfc2fb1da14ef678187b6a77711b419d50c190aa43029dcc51710ea21cc43b87dd1db21f4c7a48f0103d243ca9dbc46d067d4ed608e8144a7671efc00e82b6a49b0d441a982b6a34b05f40b88e3e88e30a6c1a142ff81b64c4417f8661039a41b48c6805d0a5e11c25a9c3af249911c68ca8b5308e246929d8c0db05f64c429d7c3910d55) (q (ReplayFast.packedGroup 6 0x1a4c366407797da2f548f4807702ee2e5a03bc07d0a2250bc5ea845306a60d4415b82eb060e0e2c1c08479287a47a42998077286e03fc07d80b72512055c5d686f31f22052a0abd43d02ae50ba03bc07d285e2f54229835306a20adc1759439060e0e2c1c08479287a1b1c365815723d250bc18385330de629644de80ff00ee40b45a084b5175901f603e942f17aa114c1a98351056e0baca1e91e9176605dc0abc09b0fc620a4379831e80fb50bc5ea845328720d4c1a882b7060e0e2c1c0847923d251040ab80b907ba17fc03e81952866067a03ec351069e01f456245ff86a20d540b4817702da057c5cd43dda3d250bc183838b070211e4a1c8bd508a651040ab835306a20adc05c84810a5a0d5436584f9287e057c1ee817702da345a1eec6f31599055e296848106a20d3ca1b8a47149a234c36583dd09f250a42ff8157033551061a98351056e0e2c1c68304a87f17fc0cf543d857250e2a1dc2d328730d4c1a882b4a3630bc48d8543786a20d3c52dca47149a0f7c52d51e986a60d448f454359db647428efc87523be21ca634c0950a2e14cc033802b097203dc9dc8c690a7207b47a4543386a20d549035431806e3e1aa17cbe522c30d4c1a882c9056931a601585170fb61f7c76c87d322c12e0e5c48b83097231a25c4c4bb171140fe1a991909f0f0d4c1aa8481207d30762ee8c1c959f014c9444acb87420f547b4885080fb2b3c1ef8aca80ef01dc03e8f86a85b1cb498f542986a20d3c5078a0d07aa2842a12c2e91ef5506e2eb80aca82b027c0cf54138d22157271dc16b1c75503640681fca8171cec38e540988923b429f0c4cb0d7d23662c888d89ed73c0c83a46138056023c25c80490a3611f47b580990d3a1f6c3ef87dd10be1f4c43a936306ea01b429c86d7022a0eb430987f2a4471a4491151a789ea1832895c4b919b9443e3a2928482333d6408c48d9821623627cdc3b71f3541660eb80caa06740cc3ef4fd78d2a1afa70dc58f0afd2ac63c6927c91831e5c0e048b9821643e2380c8771175046680e811882a71db42fe4119917204646f58d1b01ae374c65c90d3006612d48d38ded0fba21547a4848d11821a0c38041199172121c5588153023222e406b8c91006a146c5cb8b99096a2afc8be93310a72349c69486450a121e34840912b0f5e1a44344857527c12afe02484b510ea21cc43b885510be1f4c246936300de1a1634186598d4208ee13e86b682a7346408cc8b902a6046406b823b0582434c6628657197908ee08c90d3096a146c7b8864b01ae331432c8cc68233434c04784b5006a11f402491a70fba215404c90591f9a12343e787d30d0a08ec42f88770f760dd49988119221d054e45c8153157d2d762848f1c957f035c65b4153806a386c15c84b516ba0bec121919102a60f0400e86571b821fe46ef8abf1e91386e25a851b1ee2191470d46138aae184c7eb8588a80300b4a0043f58af21e348bb83f52043174c81054018972012426b93f700de09f49fcc6930d7d4fde26b87cf10be4d8c35086930d694fd626b86930d714fce349941ca7df032c19680c4a7cf110c76053e18f3e1c7245cd08711714f7e1e08242a7b714bc89153d58c96003a9e7c65f0f71440628284d7220122e66f393cf1562348445c8dd8a24b195c72c48b98972146c8ce8e0b0cae12e428d8bf3233a382c5fa8dfd05824a343ed87dd10be21d41ba93310cd2160470691710a5e22e489253cf81ae32fa9dbc78f08da1ec4899c7b90cbe41c41214ab19eb22ac27c5c50d22652afe3ed87df0ffa215c7b0848d03421a0c83780ca956338249d193b71bba2ac469284b7180a1bec8684ab1833e349470080350a36023c5c08051058202643ed87df17fe385417d82c90fa6215c5588abf0db63e2a9dbc0d719854e8e284939f859243229ccc2df02a54dde2eb9176a6d71a8413e86bca69b0b1494f52b78792067a947c3af05193d1e01d84d91e8d4a2623f803b1f0d47ce27a816684870b24121436d82e249a2007c5cf034a05ac047851f23e6025c00787db0fba20e41b688750c4e1b649525269806248da92dc2c90679479627690c8a3bb34848e9c0311bcd2d562978b54a3230bec85344e989d2189a819c8570921351e32686471a8d3cae1df836b0e121cdc8194cc99e5605c40be8dce838300cc42a81c08cb3174428486591991108678c8420a3030b7c9f350d3a7be478a549c179152543060bc8e18a02f0b7c9db4f1d8f2e4d0a664c78d0f9530160bc8e1497e31c3c78e4befa3ce02625efc16703392d669ed8cb6963b33240bc816b19a523662ba85668c1f0be48c044e18346236494741c1891a03be34186ce80e300cc03882a5038213fc07884e1279e03bc30782b921a61afa307c33d20de1a242f3cec50d79070603881c10bce2c74019942505720a945ac8e151bba05e48fb90d10fb61f84341885f1dea1b3c271876d0d724b7c3508e170c1e49a25acd05716b22d749f08ded0582380a5aecdd30582375a5acc033283a1a0c246885710ee4fca58ec50900661cfca0448c19bca05dc6e9423785b623020e0c071046e40646c28d791b0e070432682b90a2a3dc23e0c511238d07066c28d791b0e19340bc91f70382434211bc03327ea1a0c246885d0fca08da2f3d01900e10df60858164846f00cc9b5809880e301c427f80332812) (ReplayFast.packedGroup 6 0x274e2f985f113a50b0e947872110461d3a136c3b7086e2b0423c822f058609b2553caa7173e2ee40bd8ba8954f2a9c6328177186d2a9e0bc817d18492a965528aa715a6188456c4aa78c36186456a4aa5954e2a9430b8aaea46701749194c198ec6470a560c2cf086e0edc1b387070e760d3c60c820904260edc1b3873b0e12470c79e939d02c12aee55d8ac10bda2ae2136c3b706ce051439d930c84d309b41345493877a498403f92c4a92304fc8a3540d8346236ca0653b980564ee2965d2cb11214dd60d685c30a2e19343f48875112a02d49ba92d0a91f011c95c520381223b643f980b10b82480a867c033219e43eaa46c6d72509522e2eb9474a91300dc06680a4a90f06b48a1523d8a2e214c42b8ed910be21dc8a7923d0c3214e2a42ced90fa63c847c64779849a1de2134c269004d520e27f86d2a90309ac182547f8e7a097292cc78d0c11077632a85d10b2a228c7a2925900c20772a3ec7a3088a18faa3dc727227e44de89b88c6a7f71b4436986910d124feaa3cc7691de551de08e862f03c151d6240852509f151ce1c883830551455623f915509f151c628b907f265d5196a329008a8df453c8c187c0a8db05aca36400f8c9600cc007546d91b61f6c9224f2d834a05ac7969244a8d7438483054698bba3d129d6c6610bba4eb28cbc049232d519e2938544a33f0fac8cf5465a82e1f6a2e5c83b0fe618a444485cb0b15518e2789042a8c300840b3525f80ae423a821c47f22a2410a427cc6902e6497a394c3d908aa213c3945215a42a3d92839c7110e2616841cb86aa8ef30ed498746f78ef21bdc3bd445d888e41ca22cc45d06de1162595c21f08f12c96294854496470f3c15b4aef8e4e078e0f1913e95d32ba45918aeb0c422caa574cb2515d2185c5774b258c32186c592545fa662460c87d54338a1a50caa2ec6f322f5470602f91c1216a03fa775c02d050e3baa86ec50921b950b61ef942c9f230ea47c8545b83ce046293dc4dd24f5311e1028c46a3b30b4c8ec51cf803e473a1afc73106bd23662ef88d8a3a700cc8e948d580be2352a2cc2db24f94c561d79314840f04741034c3180ee30c2954c52b25514aae28f92aaa8af1fa43ee92dca5e31e643b692f0a8ab004c93851c78a22471c47151858a2e011c8c29240a8a703ac9e854518a42024476c87f3001643eaa27c033096a45baa26c4d91fdd41fe43a907f10e5512e27186bca89300b4143806ea8271a24a09544785aa1b527f5c48d1fd617e2a22c03f1681510e34a86b6a88313047f741bb900e06ea905c287241550fe3b6943788ee41f29e2c02b278950ce16a80a509f2005c0ae82b4a8533ba436a51978a2212e48cb541b85ce1b4299bc03f266d4fe63399026a7cb149445b52c789f64b1a9a8c3c125354cf61178ee8a287148c8a1454f81be153a7efc2cb1fbd4cb60be9268a5ef38a474c81b11b511c6676282770e320e728dbc42d236d40ce019903301394176019905d0921209641280b2a58f134496350f380de3c8487952d787ee05e4898889100024b2e3f291989f931e347e450c78ad2431a7ddc19f1f754a262ee848126a147ee174922ea38f1bcc76c91af90e64b4283fc7ff1db2138281fc05327c9402e3f4886110ea402a461c7db1db240d4461500ba7b2485a0e3c1c7201540de05280171de540be0b98f48a05b00ac04e4ef180a63bc2401c0d700e105fe1ae817f100620ba7c8c1ef23710d7e1d1835e9d233a4415f82bd1cf13a4674882c11cdd047e08e811f01893e1e063844501891d763ae83c298d305cc04b4bf982e20afc04e4bd5805612e463482b927892f3e25c85112339048e2b1812302192eb6023932c974301dc6364b89a35e4d8a5b0c4d70b7d296602f852d09590d4e1a98a5917e52b3628b8ede86a745841a9438f8bba0d441aa8acc86a70d441c7835325362da41c0838d05522e2437984cb005e12ec5b086be97132da401784bb07020e3415487190d561bcc35b8b618d06123442e87e5175a50f404c4353871e2e8452c835106a62e2494d91e928722d8415c92f6976706349494353a3d20d4ca204ba3897648fc8c1903486a70d441a9929b00852e860178b6896c32d845d18bb3267a2e825cac2871df50d4e1a9835509024b5a1c7cb9500520e3a5e4c50920fd0e3e1c79440972f04fc827471b830a506a1c7d1e917ca2e5ca1e80990fc620a403b80d51f2e04fc271808b04fa0e3c5e491c0871f01dc38d838f178d2f2617586f306392f1e2d09030972b47a403b8bd5173640dc5e48077178e2e54a1e92dd0fba21d47c38bcf0a2212d48e392110c8a15a48174bd586a24a6c8f49439249a3e1c15c82eb17aa12d45fc4bd597ba01dc5ea8bb324223afe2b48bed827e138c8274bd5806a145c03b8edd0fd21fac76c885510c621cc245923d238e15a42c08645027e138c2db4bada3d22e8a5a0c5051681296652c8b7897370d4494d4b7d89ae3fba5bcc5050d26135c24c4b418d26130c24c4acd838e059a562c2eb2499296652c8abf871a0e2c8b0830524992966020803b007e0e341c08a5916c22de481f82a916fa4b743ee8875247e12cc9fc4a59808200fc5cb8bdd06a646445f2924d0de60a1c9654a4d90ea21cc3ee8ed91d7d01dea1d8076948f1e943d745ff9d8e1af21eec03321a202640b491fa82af00bc55f407d8a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x4c7e1698f79256a1be2263c525098e409a3dec4ff09ba1ef2985c46f0f1e41f2983c875057207020bfc5ef02fd4bfe36284f8a56b13d4a09528f886e10e415b478589de0ba43c286d2a4cf15fc34c947ea4bb13bc27988b6a43f1df43c38fb4a42b1a5436647858f0a1e547da5169805e45a2907c23106020ac27fcd4731ff13ce616a850d0daa00f4876929b045e314c2068f38a3eb0a1c0168c24a3cb033c5d951cf8a2212e48be4feb8da61b443b686831fd546ee131830f251d459621d81e4a13713ec24a505b88121b52058c5170162460c997485d83ba44e429591ce8fb321743ec88531db24fb2811c88d235217e2801c2e11ef53fde16491e51ef13fc625c909a9f9f12ec42f920e9f4b3ba43694f9b8a1a13e20afc75902bd3e1e1dc826b05513d7e15e8f5f0d2a374a616cbc5156a30b2602c4ff0d2230143694f6589a23fba7afc2b90d9e0afc3c78dd69e7309741da8f258e6e0d9a34fd29b1e1214348768695087e1cac36a427184e20c12020c505253608bc34f804123753c667c381e0980714bc6014ecf85aa0ac271dc2cd2911345e27f93e4991313fc45b4c3b8a1a0b54a444a2f8de628ba612c04724121f9c777454fa3220bec00e854e982b47d40624c058f0a1c7259ec09127552ca61f9856e80eb01d407f4b218e4a154c4374b1f888a30ea472c5530ae10d7e1af8f2524cd237e10b94149103188421a8c252616221c472482f881e4b0a3e2c1550172077a093c127243d1dde08981f124cd1cae2069164821b157c0ac810c8adf1cac1ae882f0f8a220446f856f0dfe1dda587d1e52005064e0c9929296172c2c02b805520452c2e0428087052e04da57ec76d20b528563418a1495bf12dc0384adb896e4a12262c4c509592b6619a87b895770f1450d4a7589a613ec2938ff094d70d441aa85dd24b9299e2e1864720b5298676d8bac94bf1db47d24a5581e6295252bc5ad0f71289e51385c31911295633a84d10a99232e4658f9294a300ac5288098904b0bc4291882494a33fdc9244a4f89764ad2525c35317f928be027851d05e22092516c3a515dd28a61a8834f07b20fac5854a2786a20d542e085c924ba3052511c02b0d39287e52583d514ad285e023903a8497086c0a241639cae394c72a40a182c60edc78c824b014128560198f5f0921283e241847f09de182c2bf48d78ed63ed241fc4ef0da51fe69838a128e0f4c541d78f388c9f1c943a746099cce38ec6b64413855e34821e2c7f9078a349a1fecdd902de37221e2cd1902de345a157ce0b02f23762136c0670289098655d826d04c22ca2136c5f30be22c7a130c5ef1641093635f8ecf0d69092e1fe8fde843b00dc7bd407581f601d40654123824604342af85b4841330146ee41638142104c20786ce814309b438380a104d6092c96140a19e7a02820a4c90b11ee0c3c47840a1876e2b64383839108f2084c10e93250c12086c136883f0142295c1db8ad90e0e0e4423c821b04da295415783b715b21c1c1c88479043609b451683b715b21c1c1c88479043608741368a5115b20edc383839108f2079c2f9824d119e22843298df9076e2b64383839108f2086c13686f314a5028641f83b715b21c1c1c88479055e082410d80a10be61cac1f287591426237446b88c9107a057c0a48ad9076e1c1c1c884790412086c513415f885e0f120a4c24d24620dbc7b28149144502861db8ad90e0e0e4423c821b043a299c1db8ad90e0e0e4423c8209043628a4157883f06920edc56c8707072211e410d842f145e09b456c83b70e0e0e4423c821b0412084c10e93250c12079c13092c306ce1c7c39d815f01423e6a0afc5ef02be058c00d84f5018a29ac53a93230e82193c1d788c5106606cc6c3483f876e2b64383839108f2086c9928a61076e2b64383839108f20874992821b14be0abc1db8ad90e0e0e4423c820904da4c942f88a0f15fa2cf4217814907ca1d647b2883f11be0d9c38f8a12941f0abc2f883b715b21c1c1c88479041209b49928721141e086c2f887212642231c4368a4f14270f9498f4a0f95be2c3c217814907ca1d6490a931e855f0edc56c8707072211e4109821b264a28541db8ad90e0e0e4423c8213043a283c3b682090436079c1578a19143e28742f6874f119e22843298a1b140e14d430c8a130b56285a50fc76d055e079c2f68a1d0c9f1d3c7e7864e941f2b64383826d076e0e4423c821b0412084c10e9325143e1ea456d8a0e927324e40134adb942a1c9450e4a2180a6030a507ca0f25fe28743c58a20855f1c943958ada849b0ebc918424b849609341574e538c92191c72952ff9432281c30d8a2091c339843258eb08f171d3c47092fe8e0f1c1c136878b2585469e27691a69c3b527c70e8e6102da38d2a4fcea91c5e05bc72c4e1d82f605d470e549d82be008415b549b9c0205d46e6549999a632840b88cf8a92f37c40be81751a59456627684f10c7d34e669c8e048e0f0edc21c91590e0e0d9a33fc67f09961aaaa4ac209261b10ec0f0524b9262098c4964ad995b20edc23b924a9f3705a47cd8ac0999305dc0b88e1c958333245608d1ea497138c0a2520784c62d4a7bbc263251e0ebc392924a98cb046466f4c258c42499256ccf770e761c1c1a786bf08c63b0256ac7490f5d2b4e0cf920703292b066648d1702ea349a136c26d2585) (ReplayFast.packedGroup 6 0x23e41f988eca6df541c4b8519f905e5312697c61b11dd0d6e478890b063223f2042c4ef0d9a1b4c6978085076a422a042d3b509de1b4c155890f299e02141ad4d2f89de4dba4d5c48509060d3ca05482faa1626aa1adcd2f11f902169da832506b60ee47c3890f09de006400f86cd0da61acc4868085105e23e48cf83d307fe5456a3d875911f5467e21c8019003e02148cf84f7004611e410982ab02ca4374a7c435b921e08d4a88824f04a2243447a88f907e20d6aa89c7490f61544627786ccaa1f535c48553b591ee242c9da94d9890a1204a6c41258906120409285a0840b13dc0118167040a0592a80c3b10ea1533e39687211349305660a80c6a62f10fc94d519f89de006405194cf04253c3613584c89b5b009400c801f004623f497681f911d10f0e3ac842707b20f0a697c90d11f60eac3a8842707b24c5a5a9c26b28e60c123d9cda9096a36b23b9c483090204942d0865f0f650c9e21483ab233d0c9619382950ee62d4c357890912161b7c47b8325107d2d4e24284810d561ad23b9c327121e2434390874f118e21b448586b30d62241c48486df11ee535c192832b11ea1ee4697865f0e7b41c447d4729890a1204131826511ee3b144844341884e1ca2193c90f090a120448583270682244437088f70b633b14a6b434191e2242c486931511a23ca4463882d090a120c24087ab11fa0d04a168ec711f61af435b8f130b6616b439d88e9120246fc47c4327921e23c448693150e420c1c0128019003e008c97687b90f5e11b423985b111d23c3447f932716a608d419386ad120e090447c8f110e7a24042f68772864f1ee419388f712164ed636f8908864f13bc19386d2a64f1214240826304ca23dc76389089e1b2434478830709663cc4a80826311ed16c648787b908ee11cc01280230032007c97688f11216243498a88c51e163c342d888ff0a6a4c5446688b5060e1bd22d8c5b10b5624044819327276a23ba786c019003e3c328b2c11d22c9279630c89e4aa1b1b7c4fb498d8dba2632500c6e11401542e1f583d9132d2b2e4d88acb134950b61d3842707b250b2a84c42707b21152a83c96107d625925eac1e717a94026047900891af10f446b524f805e493aa58c17929611f16398835c8407080c3e2469f859a1a7a718c2df25e51316019848c87cb1494262415f87ca057a020c2cf008119fe139867e89ab13547185149802e4242272c4e522913cae1c18f2aa80712d4a0148c38056230a92bc02f24ad4aa602f92a897ab02ac5ea518f88f6463a33ed3e30cf9402628890088e331d2c38c45cd8a3e1732a82c0252a070cd41585501890a12042ff54ff8362370210cd4ff0432087c47654ff804a006400f8023127a085497654778bca15fa46bc4f7072a10dc46b420b8892082ca3b54fd8e7a15faa69c41d004a534aa7dc4ef0032028c19a80a8a9f32b0447654f7946e3482a7ac02505a60ad2a79c7350afd101e20c84069e2f006400f8f1684b7009400c869504b553c63638691090a009424194ef9e260ad2a76c35318d953ae3a4875f1f6953a62f6893ca9cf3a446af8d550576352a854d0a91db9539623f8cfd29c711fc2408eb109723ab2a70c5111edd537e0b98e2ea9bb06b487a51098032007c88454bd89ee52f2a6dc6f30d39433e02790cea9b309bc35554d792121b7448854d589c603faa69c40d0569534639e836a935726641ef89aa92f725ec1eb83d9130525ee4bd83e3138125e6a68897907e226caa68c3db07be260aa67c4ef0032029420a80a2a99b006487554a98c9a52a2969c4ef00324b4aa65d07f25a1506e27786952835532647e890f07d623e20a5c6f30295519625a851d011e51948e854c7a32a0efaa62c9c1134e0f544d951558a0a4552a61c11507623cfc3a8540580b25012a60c3c905a6518415a51db8306476aa5fc8770f8152f601181610812059a8edc1c523b1440e1e482d323b53d468818fc69a7f238c8c1923e963f408c43a435586aa042c957422d870a0d9c1164a379ea2382a083ca37020e05dc0bd8d269127004c00a85910ace13d4255477b877a2c7a3b9c8c710da233444987b90ef61dcc1d983d30dfa1a1c11a8362840b10ec10284789097212ca5b4aef88720cbc1b04a7987622bba1b0c21b1f590b2e11782cb06c128de53c8d18820f041c51b94b11ac5041e53c8d3e80ab0154083523187623cfc91854bb887610e406454b99ed21162797c4111e5d3e1e1958f86a85b0c6422a5317a62e231246ec8dd28592ca62f98b288e570554220872a8ef310643bc4f3587623cd2109c2131f590cc61dc833108f152de2148454a96b0ecc2078478a9673eb41e9835a8e470eac22d884b0e4520ae41583a2a223444406543a387464c4a49fc92d1266090449f48dd91ba232489f482ba62e20aaa58c17b1a3d52be01882c101313ede8a88fb6892f141424b54ad8b86145c048864d26ea47f436d86d9016a52ae44d8626a953145c83f853ca92b0474a4a54a78fce4822a52c77d0d994bae229817725d538c601d8e30a9471d342de454789ea13c42a35303a6064a9a0eed20103b9528603884b327092c7e1358b1ea93f0b9437c547f839a08829f6c46f20f92fbe28b8beea2b715e48ad53aba75643729f2d1e725b94eae9119080942b15a450a53238e9a16d2254c74d0e9612a2810d0212739)) (q (ReplayFast.packedGroup 6 0x9463a489a713561d9c12894f507c220fc84583b50d790f863a489ab13821d9c4d989fb090a120476386ab29b2264c1c2831121160cec4bd8df084a31d244d5876713661cec4fd89ff090a12041d983ed07a63c44845823504a2260c4b886bd07c20c54763894713264bd47bb89da87db27ec08e84ef09e61eac4f685450a6a0b0c70043a38e72283a1adc1f32371090639994ea82ff02e4158411d823a028c3db817f023a028c3dc417f82fe04740519397243d05fe08e89b513961214240942f06220c5c4c4897d1d8e1b1c35a411d823a1ea44e889cb02fe121424086dd1d8a27220bfc9d113961b844c4415f82be021208ec085023a057e197835a823b04740bf89890482057a126c26b0d79090627794f505561b4a0afc9cf139a12042428ec70e4210f40428361123a5404462883d02be11e41dc86bc82ff273c08e89cd0e4210f4042817f06c22474a8088c5107a057c23c83b903ef07dc35e415f810a13dc0128019003e008c1068215129e24e40b0815f1d9a26b20fbc48509020e14355417f823a2734277843d08de05fc48e81f70da505fe12689cf023a27344e584f3014613bc2a2843d138e13dc240812b0b4a04840bf89c30c0a02844b385ed13360c3c1318e9d1d4252cc1208707009240ea126c9cf023a27344e584f3014613bc2a2843d0e9202142428481049a272476389890b7a086c0bf8967061e098ca17870700ce0d6c07f87851f590d6ea828084849b047405184f309de151421e941f02fe16f20fbc3d3296a29e44cd417f810a0cdc277807f04363eb407f82e90da504763d780a3814627340bf89d103ee0eac1d883a5136a24744cd87ad0b5e02844e789c3024204744e28881129d07de4e689cb13a202140fb89b5066e087c3d683b9139e1c843ab8751118e21b43708989087211e41e9877483ef27344e589d108961ec43a988c511a220f479481f707a60d6c4d683510ec60e8c126899a87470d6c4d689d107ce25f4155898929b21ba44e4424d890a120c39b83b5261e1c74128839b072a09321adc3d507ae266c3bc897c83ef10b422a8311062e26244be82ab0eba26b20bfc0a3139a1e9c3d589cf136a1c841d58751118e23444168f2903ee05fc1da83bd133624741f583a283ef02141838333065a25f44c483ed296d05fe051808502fe01fc4e689cb0f5626d41d587a7139e1c8424284830ea2234479480a50d2a1a441548f1304d626b44c483112a1105fe05187ab0f4e05fc4e180a5139a1e9c4e787210f5626d41d58751118e21b424284830e723c4c4d6875907b21dd20bfc91d136a273c4e6931d118e20b48df899b25fa0296a6c86b48147273435f89cb12ce028c4da87ad0f56273c4e88721262a1d5c463886d0dc226243398439010a0cbc4e78775139e021410f84ef004a006400f802307a60d845958089076603fc4cd83f30da6027c49c40a392ce272c18c942f0146273c9f1921e8147112c1d789cb090a120c3b693152a261ec446388d1105a3ca4a1689ad0ece3c4c4d587391336270c1f587c4810b029435080a3010a1e9ca874149869e1cdc38e40a59216242405180850f4e121424089110dc23b1447b40a381461e3404240a3829200940118019003e4bb41ad8085269e4e5c0fb835b11fa05fc042801909de0294051841d11ea0f5439141f791f20d3c39b94eb0f6d05fe1ad88fd121a0eac042913f11a23ca4764885111de23ec39588ed03ee0fa422c414986b623f41ad9397269e05240428729083a05fc391ce0106a6487a0bfc1490e5205fc0f388f111ea021447d872b0d8e23bc483842b0e46243247ac8fb12160aac18888f691e30d6c9cb808507aa487c1a788f88e530d6c9cb80850e5250bc90f472991ea0c5c485417f82920214a69819e829302143c3835b02fe36b411388f1010a13dc27994eb120a23b4488872902923e3c61c4729890a120c3c087290e3923c69a78c3082ff05fc3c7808482ff0d6c04284f7004a006400f802329f2051c05690bd11fa23b497681f711e223e41d083e911fe1c7c39a817f120123fe01280230032007c976808509ee121424184f329d61c744888f8f02923812478c0250046006400f92ed010a13dc242848309e64c9439b890129d61c742f789111f1e052464648e9958224ea44cc47f090615fa39ec389072a11e2394c4f700461d8c3bf816512e916c625b8d06881f268c11e897e86c73c2c44c435b810a1ea448589110dc223dc4858485090216c20a4c1491a5d0c96192950d13f90c9637086e913e1084e25b8cf08293184430b812512050216042814911e2243c48588fd074e1ec43dc890d0cbe1d4c4688f29285a1cf20a4c4ef0292084c161c40f0da5084e0a482c30766084c1b1836706b608d438f88f7240e2432161c14907660c9421c8479042605240428485090223c448786770f5e24349938ec705861adc11a8b5e86b702144784213810a23c40a4808506b60ecc277890b062a23d4207908b0d99052604288f1121a084c48788f90e52242c18a88f502920aaca8a472984260214478890b062a23d40a488f9121e0f7c15588fa84270c94a88890f1216243447c94cf0e5223a447f83d3276a53241ef8213086e23ea47fc90d145a23e2394c08511e21ca447c8f3111fe1ab451688f9121e121424183df11f61a4478994d699e312d467853b5921e) (ReplayFast.packedGroup 6 0x59405682ab08160b2416a811d010a03fc04086c702fe1e34083417f9266250c4a2892d127e24c489f8823237502b627b80ad004605943b1808502c2083c2428025090210e40bf8fb50e660ac41968e6482ff021427b802302c2083c21c84ef003202a408e84b302fe01c45cc417f810a13dc0118161004a05fa21cc4ef003202a427b802302c20214012842d82fe03ea214c99912c20c344c2440989de1024183942f048242e2204c749023a0214277840901021acc368921f057209f42408381071a0d4c63c8b8d05520b9c5288bb4881312043a4848529e21adc763924d243d0ffe1a98c4487e713dc279879f0c710fc61f884b5097634121f8c5b11d710fbe01294ee863327ec4e0831912e10f0e34a94a48747061ca12420587fe08120fbc96f12e225844b4892d161a2ca208ec4ef0746047436941e3925a24dc18c8942823b04749f183a307dd05561ca838b243d047608e82a7010a01fc0fb81e3014a0554241848107861ebc1f884090cbe1ce41c9921a8787029423f87330f1a0474042807f0746120ca1c921f0e9a439a08ec3f3014a07dc0f18155023a0214240947308121ccc3c683c30f6e19cc5c5921f07020e3415443c3a8e602147fc8361078510263d887af07722caa1f9c69501490fc604287b10f5e2cac1c588d687df50e490f41f7860e50bc27783a30da6487c012808503ee4f8a1d1c0a50d8e0e8a1f4c30f0632261a1e2c969136e0c344c543c39132413a1d1c1e302aa021401287b10f5e087c1d1928f06610e8e04281e302aa1ec43d783350746120433e43b392a224ac2f9895a87470e141c88b2a86f3121424093af1f59078e05281550f1e1ec43d7883f082a021410f846d08be52d41ff802309ee059434881e307460de4390872513b50e8e27b84ef0c1a251496983c486f30ffc20a8379133a269c4cb89330c9e17cc3fc43a185e200cc86d435d8e6a121423f8483215d094610c89ef13ca257210cc21912aa185c4a942198c3618844ee4205880202a2101c08507760d8421b88d7040a15ec0cc40a5814a1afa0aac155014a055435f41f59ff61afa0f1c47f0906081a0a4c485090605220aac155048213bc27987a70a8a292a0aac48508fe120c0fa835702aa1eac10c81e30406276439c8f13084618042bf42078cd215fa101c1f506f208620f1c21907a607d40aa87ab03c628b44df41e383ea086439883d30742080c0f189f8840707d40aa821906ba0f4c1d18a2d07421cc41e98203124a3da4042825108aa264421589590c5e081a101c3a10e620d5c04291bf105a15bca5c8acb109217cc0f78251128a25644c8862f04050e8e0fa81550f5608641ae8085060e0c4418c831706f226044c8896f04d6093c1d2892507463c8c8df43a580fe4b321d1c56907a624947c889590ee616ea1bcc3d314590d761e98a2d13fd094618894b6843304740fa81550f561214241883f043227ec4ff89c1074a28b489f83d507d2231446889b3128e3c2c79487671e260aac8da87391326256c4ed83110852116c0f7892704a249942d489e284a3184483842198f5608644df83eb0ce6380425a84811bfd08663968357010a007c2798a2d07d60fcc41789370ece0aac8da8217013e032c4c3867301f603dc183833300ce20c49b741f7865a0ac20aac1f5023a13bc27985450f7207dc4fd89ff13da14d439383a5227e231c467882d0f860d744f6843d010a00947008219130625e41f787672386251c0aa82b112b62bbc3bb89268433021419a836104320b0c2df4219810a0cd41b08019003e10220fbc7b9087a13cc277854503ea021400c801f03ee27ac1d2913f118e20b4128883f066a0d8498983f3127a08641e14251a27e231c41683a50e5a0d720fbc1f50e5a0de44fc83a50ea6231c416835d06f227e40fa83a50ea6233c3e187b909de0944369811d097610f4042833506c2248c8e58957041a11e419881f686f31ee421e84f309de15140fa811d010a006400f853506f20e8c70083f307be0fc44a289b11302085404f876705560cd419880ff236a01d404443a38a6a1ee427b84ef107e105430589450be238521bcc1f50e5a047489f88c7105a0e9429a88cf0f8609441aec3d306b90b0e27b83a284a31ee421e84f309de15140fa80850032007c70083f307be0fc4128833506c20b0c2048934858712142418f130e7216fa128c085004a25e44978767236a0ac44a58aef0eee245a0fac11d09de13cc1288379087a1eac2a282c31346533c4cf89a50a6a1d3c46388cf10da22841d986d3010a006400f833506c224640fa8933081308541e1c09f0662022407f41f58be207d432943b3907e10541ff8933132e17c450942c389de0de416183b3211620fa1bcc379078610244cc43c386f210244d2837907861026240883f21160f861c283b50cf90f0e12883790e92120c41f83c3105e0d443b38f4c8787268c1d587210ea2231441e808507c20ccc6f88311130a0aac1e1437984a210b44cc89a3023a2694a6783ab0ea2234479488c710da233445a88c5115e0f4c242848307c21abc4d084390dfa1d644cb8f130e72267437b85f3126610244bb831708aa1bd41bc84b50d4910e61e983ec87870f0c4cb43e1934a268c242848112c21af418c8ec707c22612216c74913561d9ca7a43ed8e420eac89b875087c31c841d5884b0ea1))) (q (q (ReplayFast.packedGroup 6 0x27e44d189fd13f61d5ca3d421b810211fc6f9417f82f25372090c0a509de4c8c279854504b6487c04285b50b7e1ee409083bb043605fc0a2424d890a1204763824c82ff029427784f30a8a4c8c12d921f0f5e120c24085b5117e1e8c2df87b90c6e0214242807f0bfe13cc042821b07760094161846d00ea05fc15b42c3810a0094a81847884b7028c052808108fe11645cb8ba084070c944c78325131a2652051c0a509de120c279848113860d2416189cd0e4a028c2a2825b1f6a16d410188bf29d61d8c30889d10f1626b2101c9c71396081c05289c3010213dc277847f139e444c2f682031d610b0e4e6871f0e9e1c341a4921f040e231c7a089cd0e3e02944e1808108fe120c24089cf1c0e38242b885730a22154c4e38539138a197c43985a90b42217c48e810f23ae48c2052c4ef0846081c12d83a708fe120c7da94770149092e1d88752840f13bc2798702814b11fc24182070e2a02944e583a7010213bc23f84f30a8a092c758921f0407020423f86f304063a5a125c77f014a273c27b8a0f090a120c4e687b90f5e3cbc789899b11ba26b2101c4090f710296052848108fe020470340a589de13cc05285af0a8a020423f82c304062e8478b845884071afc39c85af090216941d384f7090a11fc2418fb507e619f41cb8385072241d4125835d0afe283c3d78f1307de080c20a883e8407021410d80230406038c56943ef810a086c277949522ca4d0c06b82028497092c04242c3814a021403f808108fe106c27784f3014a16bc2a283ee814b0b0c39c80a4858713bc279842d0a8a0b0c22c85bd074e0d741d384ef09e6151422c8fb50902121424187b90f5e3c4c3cf80a520e610e435e4459810211fc2408b8318d910e604283370772009424184810b420e5c90242c389de13cc2168545074e020404284f708fe0064241801f0046022415382a508720294a768fb5243e4fec50782c30f721ebc623809f082a1d9c569443989de108a161c0851fd20b0a216c66909de11fc241857f08471cd439c86cc883712e465f43ef810211fc70443ed835a52b21d3c47f01022fd21a4c9cb0e961d244e486dd13a1096e040847f29d9083e323946e8103020410742178a221f048ba84a282ab14440ab8538823b0c344c74081842e02040aa8a570239085e27784f3116e02040aa9513090a120c08e86b30d5a1ee43d885b30b4e2d3410b873b13563c4c3aa825b07de0fb44df896f13f224944f089b113e60e9c08a8349285a109c132884687db04743598155083625944b183d907d9106e39082530e764c84463886d0eea0f4c1b543ef969a02040aa89c113b6249c4b889ff13c627d44d983ab0e4a540408a82650692454a12dc485010205543d88483042e1cec1f74217810205543d8821720e202040aa93ce842f106c040811d02aa1ee432287b10d6612cca8986830906120412d82171c020d4c7a6879f1f8214e443a8855091a00d46f2441b82aa02048cf4217810213bc369811d02aa1ee404282e91c62108c10b815e866b013c95c4155823a02140aa8215010220fc19a809f02bf021427784f3116e53520aac15502be0204161820f810254420afc1550b5a04720aac1550f56057c04084f709de181420d8417023a12cc27784f3090238446fc88b709c638541078cc4883f1e7c7a6441b8102021410a84ef09ee181420cc6d3082a505220bc41713b6251c2f789ec882f274ca74893a8813021427783350da5055608e84e302aa0214040811d0a8613bc3698335043e0b5407f4205870e3f4a0bfc4ef003208120aac7af0103020426e811c8293257c0bf896d062e2592040c08108121edc0a48417010a085420c83070e7a0554128921e8833052420b8085042a50bc0af873d243d102e4a1892d061e24c20a4c1490102102404287b70f1a1e3c0aa8251243e1cf4a7d832f154e0c4e49889490dc2250a128c381285e0c1c23c420f82ae48fa0a4d4cd0f1a0204204808509ee13cc0a4878f0f6e083431f8a4b243e1d343a582511a7225244a186dd1281052604284f700463fb40b0408181020d3c0a48389243d0526040814908321de41a7908b1592487a0a4c11d081202041078313004600642d68f3d09de02a439b84f70f1e0d9c1c483b502921d8c3bf816511d22b044a4892f03c6251449a83d7236d0c4e040820f023a006427780a90b6616b479e89bf0626169c4dc43139236045404289b70e4a4c742a991bd298623140f380671e1603fc07b81190b15083e040841b069e13bc90f86d107121a545af417f86260c244c34081810a02040bf8603083a237a0bfc11d0cbe02043018085042e1914277817f0d661b420bfc11d02d212cc96d80ad0d061ccc3be94391f6a2f8401a817f186e321c1b98c8c82ff13bc2408feb091a170c42b8c81297e322a056c4ef0da102063be8a4b01020e6490f40818cee121424086ab02fe02b43d68081081610b420f820e885b021419980ff243e0b9c1c482a888171adc3c7840a8103121424086ab023a021404086b70f1e02b4205c6c7041f0094779417f815a04740428025003e13cc1a8820f02fe10b415880cb08163f941ca8fb50e6619dc07e8081260910b621f878f1fc9083e056808509de009410783291c623bca107c025214d05fe04284ef004a00641e8820f081602a421640ad8046021427b8161041e) (ReplayFast.packedGroup 6 0x3e3c4fb89df0c2e31da012c023011227cc05089bb0756239c040878d003212cc042847f090219142d985430b5a1e9c4f8892129da27544fb921f0e9a31ac0128c7513be146c36c8115110614648f040a18142028c044c74b0111028e05087a9010a028c1978202814702843d4802313ee1e3c3d680a30113022490f40a38102021427b847f09e61d347c7873d18ee083410c40a189de1b3423f8409010237cc00c84e300460064040847f197e1a5435986ad1bce0a1c4b54089810213bc23f84f3116e53b2011c089004600642598081010a13bc23f848309022fcc5fa8e07243e4fec366809f0d2a34848ee80a10c8a150ca708e088143021404f80190f72102410a815e8113008c04084ef08fe120c5f98bf5243e1b3492e86911c120284044857e81431204040847f1c0e14442778bf317ea487c366869509064fec00c84b309ee183470584170c8a0b548ee8f6f1a4102261ae84ef090a2f6a012c0190102021423f8c6f0a864e5a011c023057202b2011c023004a1a54040878f0efa0ae423f8483287a3d34120838918824c3c11e840f0dba26a2012c2b9107d008e00c86b309de0ae4369943d12da090436e8972803f02043c7847f18be318490f40198102021423f8483003e13cc24080a501460484103865f0cee19a401285810b521684092810f0032047446688690112032c05081450292337488480e30045052605182070102048432f86770cd200942c080a50b52006408e88cd10d213cc092801f0112032c0508145097a021423f81491d6a36ec67f910901c6471c74c41498146081c04081210cbe19dc33480250b0213cc092801f0112032c05285a9003204744668869014205144628741090612042d0810f010a11fc0a48c7119fa36e488481ad01c624544a68e9707620bb417788328293028c10380810242197c33b8669004a160405285a900320474466886909e6049400f8089019602840a284bd0e9a096c277847f09060cd4657910905aa4fea0a2c08108fe1204a7184b91d5e3974a478db48143020423f8eb11cbe3acc25f948f1b6d022609080250906120432f85a1072e0e1c1038677010a022419680a100ce03fca0d82a8814302940518121004a16a400c811d119a21a404080a10979047632787530762247a050c0a50146081c0908677004a16a424184810cbe16840878019011202141968023024a19a40508923123e1c9432788c711a221b4794814512360eac48a81eb1226021408e8317122e027ca0a94bd032d04762158081010a11fc08e8e9908aa06b41e987b3019a067a0a2c7ad0f560814493892907a61d5c3ba40a18242009424184810cbe1684087801907623cfc3a94023810211fc2408e5d1cbe008c25c89d712463cd498e408989061204090865f004a168403ac3970cf9006624184810242197c01285a1072e04942d482070cd219dc4ac80190cfa24944fc808509de0cb401181e903de25144df87ad0831008e040847f1cbe1bcc7284019824200942d489250cbe04944ac89f9132200640f789bf0f56280200cc0a3040e020409086770cbe009409289590b522494279801f0196006403a899113f219a404284f708fe008c7318d9522120a940d88e511b820c2c0b08187282a260203ac081010a11fc24080fd066e26fc0f78e5d2256397a00cc121014600942d489250102197c09289590cee11fc00c801f011225bc0348cdd19fe06b465740258242020405087ab0f4e02942dd82070cd219dc32f80a3010a009400f84f300ea53940a2814903ca1afc0f18165013e03dc065911f0415059618380810f561e9c3348677010a13dc242847f0906007c2798023058e03dc065820b02ca3c4c39d84131266251c49b8945064e24c20f1c08501fe047404f8319078a17cc0f141e5810a13dc00f84f300460ccc07f80fd013e032c105907102c905260a280a1014a16ec042848509023b1c12683290d7a1ad412783a4828b048405087a7107d0476040847f090233b474a84b91d2501d609080a10f5602942dd8085090a120403f86bd1d8e097403a93bb0292086a03ac085014a16ec03f9305028601d439d825306d101d612e8481090a028404280a50b7601fc35e8ec700ce048404087ab0f4e19a433b865f040e11fc0f294bd023a01d40718413032e0514496407589e6007c0658081010a11fc03a8e9725ee027c1d9411d810a13cc183811d00ea027c0fb41e584ba0f4c24084850142021405285bb00fe1af4763813b02421eac3d386770cbe11240f280d70f4a1d5410d831908520474a3d896e823b0fa408e89bc84bb120424280a1010a02942dd807f0d7a3b1c04093050276019c09087ab0f4e19a433b865f09ee11fc0118b7726aa237c0fb8145082638747e5816502c2110c0f241458816251c4a2924b0e0d028605285bb010a051403f93e30142081c12d921e828b081c050825b028a0e6c90f41458902048433b80a50b7602140a29261070a19f2050c0a50b76081c12d81210cee021427b84ef004a00643d880a105860cdc07f926129260e6c10282e3259e1004208876b10fa0972161c481014202942dd87b10776048433b8f270cf9028605285bb010a01fc35e81210cd219dc24284811d8a028404087b1010a11fc071846d033e104c18940a181021ec409d80a1024219dc103847f06f20f4c10d8e090de6)) (q (ReplayFast.packedGroup 6 0x35c6ca82df054a0d443f493dd1db90d461a8934b1c8d0d463ee8031012e195c157433584320cd412dc21906a2096a172c2e50d2a49b20afc51102be070443a87c10c8a4bea12dc25b1bb103be07790d084b70b0c019825b1ba9086610c8d1887371a0c10dc2d324d9081e08d82070436415c66e421b840e046c1cd821b066b12d419a421ba0ae00cc25a8511043633621cdc2070236086482b8c94840f081c6ec42dba14e08c433e42078736086408d8d19040e374c25a880305b50e9615291468737376410c8d191ba6474c25a82c322de096c1608df086ff09f498242db99b60b0425a82da840f081c25a8802840f046c2998cdb19c205f4a32820719510b6e28882db1ee1021e152808686f31bcc8d840879dca021c045860f24bd08661bc8037212208640718379823632da1b4cbdb0f121dfc7a1860686930dac961857b0b7d0bbe37982ee843308646ea42ef85de054210cc2190a6603f426d83491bb634fc1a8c4b51bb10bbe1778872869308646bc43438bb23d32193d0230fd1083e0d8820e862751e415a42d790023d82138c2b5088a09c210ccf590431099e2e186470bf108661338219007e424210ccc3b04ce145408d8cdf19ba3bfc10c42678236033428a8cdf04ce08648b18cdc84330b5466b850d19b21bcc01a84b50431099e0668b7500ee093e00c803d1e124a6c1178f39017a02dc7cd80270ed21594957420da3ae135c2bc908c82370c4c08d82d7005a093c6ed85110972083419383431f261a743ed94172672099a1a1c4b9064e01c4299806701ee0ae41608343047e1a4c8924343a10e099a193c53300ce03dc68682c9005a12e43ec823f0d061a4c2468d4086270c4c193433d9a8e3512193c11b05ae093c6ed84b900ce14cc10680f704ce0b2401684b90fb208fc341848d1a82402c3ee82af1e9108fe016804909721b3c19394170f9e01bc13e833d06860bac3d492270fd6218c9b186dd148208fc5364327805a45ec51e823f14d1099e68680711b290836106824e8237046c283835082370d4400c824f05c2142c16b802d1bb6144425c807706920da408d853b0a721914a0b885321721a0c2468c2b064d046e048802d0092144425c847d10e621dc76c885f03ca1f4c76e914f26c6475c03782670866046c3a2828906fe221c37287f30aae187c2c443698032144425c80771b2a2f140ab85390c8a44a4193c78d064e4fea1b1c61923ad06ee048802d0a2212e423e887510e63b6442f94171dba453c9b191d722f60bcc37282f502360a2440a912103750d76048851108fa21d4439887710aa3b6442f87d31dba4d8c27286e50fe50d461898ddb049e0b5c1a882d7005a093c6ed84b90a1a3d6485c86831af2505c429848d1bb10d46016917b05020a24843835083771f342e481ba86a312e428888bb10e6217c8eb804910ee1f4c03681151db221d45c4874508fa3d641a8850d21721a0c9be8c271b2a024476e86e505ea20548fe837f0b8a3e121a8ce6126fa0d3e286940686933d6412742d785ae093c34d8dd28627421c12742db8c8a059216bc3130692391c1278ddb05b635047238c27185212e403385331cc2046407b8d9511860b5c7a4817d1cb10d2e88e911086930d24189824f0696376a16dc0190d2a093c16d92a320de3de21a5c0670a66046411bc0f7046d0d26189824f1bb612e469d8335841a01c2126d0b105361a541268258864f4ad42ba860486270c4c286824f1bb60c641934329a68e191c58f43279c8e00bc25c853321721a0c24688531db2217c08c93d91b210c9628884b926fa47540a88b8922f619ec397887704ca1f4c40f83ad249d0c4e1278ddb06260c6628690548627094c72342ef9db2238a176c5cd106d0b8e01e82e718221a7a12ec02d04b9093e6ed824f05c637549fb808085c7093c26b8fef1ba5096e7af916e849f093c1718ddb04b609746ea425b85c6096c6ea42e3805600bc6a0425b8a2212e417186f304b50b8e10d8d40849f458c1274279891a505c429424f9bb6093c13c82c38de6375213cc02d22f60a1c6ea425d850e5172129c02f04b5093e127802f04b9093e6ed825305ce391c127825a84a709746ed850d0a2212e412986d084bb084c723425b8a2212e40a8917b26fa47545c4887310ee1cbc33d885f0fa61a1c8eb924f115a04541d687fa84a71a0c34a937d049f1bcc722424d8cfe1ada120c511097205449be91d5171221cc43b872f0cf6217c3e9868706ea493c453811506c508f69d4889084373d7ca6d4219a0ca4df2092c5bf024a16f2109c6951e710836299820b8232376a103c0d718c9080e07b8a0a83ef060c1e48ab283df0e4c2d041eb81aa28820f2c34b069a1eea0f1c0191fed05963c692fb02bf0ae45e483dc829306c4290817321e905167af9228824b1ce47ed4121805e124208ec2131d3612ec67740ad809e1474885800321ed02968c194868147175c9a440a19f3a03ea044c01904e609e40134085866e3fe2040c4b91dd50096012816b1ecd00967ba8dc080470f240c1949c803f03749634019803213bc00f80230d5a1b32011c01f01421ee401189f3014226ec1d58081003e27d439080190b4e277c3a888c71e8223942d689d4803f0284011801f011226ec012834f06a226841ea89ae804b008c044802513ce02043c384f708fe13cc90f94eb0e9a) (q (ReplayFast.packedGroup 6 0x404400a816909ee3d642e4802f00922f0c1948d8927f6461ca1b90f904fa1db42b4806f0faa17ea194c5c9065113de01787d909ed1a963f4886110ea4f640a8463f841e019c243861a841f18fc107869ba26a3312107c63f041e44d465a420f86a6083c17f9019197232942868687a80e09e2107d13501ce331c7c5820f002e4644652463f8c7e424c65d463f8d0e30ec31f468785de424c65246538f1a2b549d5461b812a1274240861b019e3ea48f286870d3601241a9850d0d4a313c32946a5a47e21dc3e994491bcd1a6e8f280cf19da339c67a82bb0de60b5451e4687812a127424091e51f52033c0f3863f0c560d4c2868be90ca70b5481b871327f5055e0ab93468c7f47947d480cf0a1a144465c803519761bcc9be86830c730b548a494288c5f0b548a48fa48c37186c3178d808c6706047df462f83ce32946be862b805e1bcc8bd828704a5186e30d8cbf0c5634fc737462ba3ea37ca30dc2d50a1a0bbc6f1906504f1185e25a84b919f9183e9c393468c0709f451745ff8a5e41622ddc4b5097232ba18cc31901f90b2e01c822f0596302c00c8e1e890317fc04082130b7602041098d210902180a303c02f06e5180e04082131a4d18062ee90be8bff2df404045bba0ae32422b8c6f31d2d020604085bb0ae117ce05585b28bdb175c2ff45718ae202042f693391a4115c618e80810bda17cc68d84b5006a15c43008d148b53175c1a84571863a02042f68d1b006a12d42f985a90ae2035c6ae860197920dca2b8c0350bda020418e85330232357464c864b0ae116a604085ed1a361bcc5e485a88bff062c88145f380ee15ba2f8d081244645da13fc27f050a3b82120c02f048117b62b980808b7702ac03b85b38a6616c63c686690ade2b5429885ad87d2420213cc035096a09e42d4c511096a00d49be45a78de60a1c948457385aa142c8644571896a14443e0919710ea21cc095885510be3f348eb85691e7515be32a878d24d62b543d78575083e42022b2c0d71a39155e02980d70aad15760918e1f004e3bc4118911c8aaf01dc05081d7187a3bc22a9c3c9253e0ad405c94608a87368406b8e6e89f3014c60a44a385a23812211c46325f10c96196867c82ab1d143a3849e81633d646c3408181020c94058831d02aa136c89a8d2083d30a94271944b0cfa09cc13b90a682ab478c25a8511054a035c89a84e302aa00d4251804f1a15055689a8d1a8163020419280b1063a05546488533097201248e7887310ee3b6442f87d326c6346c350802d00de09f49fa811901ee344476e82eb24b5055618e8325010202c43268c91096a0552058c2e1063a458c7ac8423197e1434326851108fa12e402491cf10ea21cc43b8ed910be1f4c9b191d70e8a379c016919700de04bc09682811b020244058945f254207940f4883b204622242e285888847143425a91e310ea21542118cb9006a13de832848c864b020419291351aa2136c6b38035096a035c689804f054a144429984e30946054427b88532439128e43a887310aa217c2469015094513de08c94171a250c960408d27064a458c70543259eb212d41838d87064a05446f68035282e214c22c4325896a21d4439885509ee12d46749417005e0c9227bc03508b113ce32f8a18890b1604606439b8ad244c2040c39b0102136c69084db063a12142778ac71be513be26d8e0a890b00dc26d851100ee21d443987ff1db212142778c4f187636a402784e121f63b748a78e291d320bac0d082d51d9e0acc010801d04620f3461a8ffb211e464a277c64d111a00dc28684e309b601dc61d91c7179a0b54875816927f61b4c3b692df0bfa36ec2b4865f0b1e16d2272d1191e1d12164398ed91d2e238c61d8db881030e6c288831d0a66121407f84e501024b448e786f31931020629980ff1a3a020425c8c90810321dc3e98d1b0102327426b86f314b913966b38ca10852135c25c8a5c890b0c748b184850c9a13948e78ac319d913968b18df31bce21dc3e984bf810232fa242c50d1d2e3a0c67e86f301020a1c3eb882905aa4a449798ea889071a0c936441782f605bc666439b882e0e6c01a8d1b09c612d46f182ef0de612146bd439b882e12d418e848323c621d442a848d097e347437984e3073652c40cf8ad0897f12d48f1847f88fe21d225ec76d25bd120e20b8d27096a144418e80770906316427184390d064df4246837310a63a94a0b8c031b5d12160668a5c890712d428886f308aa4df220bc417005e00d465c4417863a105c25a91e310ea21542468683090210e46484481863a108e0ab91e28833024c8b644178832108c214842d096a105c3e8847f90aa116624684558d0610e616a92a320de1002216c6f319e510a63798d5a88471bcc73a441982a221dc3e98ded198a105e7768df8882b1b2c103431d8236376a050c52f00a601dc299827d054e0a5c18e911d05d6028406243cb87960ad2208c3b30bc5015631586330f6d006600c8054881f006498f440b80324bfa204c0191f6d049e00c8126880300647cd4269803209a21f9c01928650fbe00c93da87d30064a0943dd80322dba1e2c0190ab90eee00c9122876700648e443a7803245421a8c0191ef1081e00c84f8804f0064013411b840e046c26d8cb6866b09f461a425b833e286a10cc3c706060aca103c11b066a337412d82070432) (ReplayFast.packedGroup 6 0x3b7417582da8507421c03c425d8a5e0a54151834a82bf01e4843815e839311dc83b415f80ee01e4299815f03ce07245e781191b7107260f38533093a04640f48cae82bf01dc03c849d063a057c16082b90392031e06d824323220bec00e833f018e030c2358377038a43520e4d30b1b65057e23e849d063a184c80c8307285e00c467e8caf01b60bfc67f815f05720b048f88cf482bf023c04c87db0fba448443a92a705920bec36d8a3080ef054c03c815f058201dc0e480ab0a6612742d841eb87d244a20e4c5332672046432b8db282bf054c03b849d0be64ce401880990fba21d40a98077093a0c7403c853302be072499893390ade04646dd41c98a6604642dd415f81ae16ca0a9d1a100f1052e018941881430c1ca1782ff0cd611dc9379075088e110c9d94079814201e415040d588fa035203cc0a11bc6052c050815300f1052e03c80a10296057c160930b1be1057e25a8511197648a43ef8857098a1a0c3ed885f14a21964942414b814201e40a58153893a0c7486981051bf1052e0508079096a4c2c5f68df10ad20b049084131a4da37c2082c4b50209028609880a1061d04c602080a10de64cfc64880790142127404086f3006a144425a8ebf23a9043e91487dd10ea12d491f41058f1a057a050c51100f212d4019808f0de6052ca6d90092716475443a82b9057a0afc3ee80a100a204c408791f70e5e12d4288847d04a615ac2f785eb16f60412087c87310be144425a803323aa4e2c397808f08fa33a4624810e82630144439885f0a2212d401991d527161cbc341808f08fa179437c8ce5187e043e5c4837504821a8c17640a18a2201e425a803329b60af437991d5201212740508ebf279a0c72082cfa70a6d028628884b50066536c379938b0d060ae48944079808201e405081051a92136ca008c98820b01e46f18079020a043c0508031093a054c18e850522021a4c6fc856902f219348cc87e11dea04c20a9c4d700622f94288849d0a0a440434985770836054c35f86b504de1a843a5919527f640c415c858101324f0424f410f89b60282082d339014103563f9885f291902866f98079897e097408292dd0fba21d456182bd0a2200c4a6d84b30de60a0c24e807906a602842b78e0c81430d4c32292dd0fba21d429992a5063a04fca5185b101aa524413e82a7052e3bec0e481ea80f34b743ee88751586191415e85110062536c25987db1db2238c3f186f310523fc4020849d06a6155c087831d26ae31d46dc8eb501421afc03c86912426386c2df410f8aae0d4c322813f021e413c90986c30ab615fc09f94a30f0e1a4483e87af087a07d2087c13f03ce19140878dba8aaf19142998611254a191c4708db9027e043e06a904f242629bc502855b0b420ec42bf810f0e3e3cca0f5c2eb03d512fe12e810525ba0a0c3ef87d3097d13de0a08139111d054e1c894730cf901e609d81430a5e014c2718e1f02a601e4063428b8efa1ec2141c25d020a4ce426d82bd0a2200c4a6d84b30de63fc424e8283063a4d5c34986bf00fa09f43c792eb19f10a0e15e803129b612cc96e87dd10ea2b0c37983530c8a4b743f18829057a1a4c35f86b504fa51cc3a5826f06464654225903120ea49bc31a8631217d054e02980770aae1572098c1530d9904166f3825d26721bcc288849d020a0c7409884db09ee33a4115c64d02f24e0a098c6f3279a22f2082c7031e8e13dc65c81e70de6144423e84b9009214ec45e92b3171221d4439887705060a2c351885f0fa612840368115011e04c43fa87f7045600442ac810502e637b2381c6f30e06136c65c4703842635ea2e9c5d30c09097612e86038082348212ec25d061e127430180808d335294830460380821bcc99f8f471921097618784db0082180c12e8c8e8c07135c1a98041009e0de425c8b6322021414349857727f60ae430186be8a173db49a344f7805632e220dc4b919750d9e3c893ec861f010468d42a18082347212cc5050d2601f48638494845b0c3c8444213805612e428892b311761a7443983091dad071e64880418426025424e80410836025424e818f0101010604080412036106a020c41b093a0254020900f01024b842858e3b045e0b3401b82a104b23e7c34c8367045a0e0c18282b0808313dc20d80410312142c7d08041012a1274040841b0a6612747d481890bae0b542008f7d038e14c202bc22f1e124a6c0ac83cd004e015c182441b812a1274240841b21da1bde0c0869e8c37042c0b3441b8dee025424e861b0902424c25a841a8dfb170c3238fd9254d1bde30d84b30d263b2a27bc4b5097213da30dc095093a120402081812022186a020c04103ce127404a869f0101010624e831d0082063c020850b05aa43ac00b86e9a5de3e9235ecf8b002e0b84834404180820b842868095093a12040738f8b17664a52356d195250118fe326831c81630634a1240418c7e02c40208f991be501060588d3f012a12742408eff019e01046c0463f812a127430d8480897f12fc6f3461ba126458c30d44f7a2c632fa058c095093a02c42404329881a416a039c037019a14349ae8072816302c4876818d047f1434173820f845e3e92058c63f0652083c07382e11bda08fc0584329841e18fc07383291b860b8411f8f591aed08fe01787d9091a1a0c11f432981ce0d4c2868f8b05c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41617e81050107043c04181c7021e020c08a815500823a5c2b8821282ab12e4055804100e20bbc6fc411583ca01040878083022a055410641e5821e020c08a815505d9045625c80411e9222f408a822d22350556020802b009e023c23e9465048207940aa821681070b6c0878083197e0104a3282411db23b741758f090021090625a804110a621cc94585ef0f81043e1298d810482043a08ac0410056012425c808f002208d42888f49117a1f6c3ef87dd10be1f4c43a91d7250a3e34036934704ca0eb408a828d103a3c2c2c485c501a9094e08784b5008201c4120d01d00210556020851102aa004411a90d304a612d404785e90bde4a2c06a8852821f020c02085110506043c1208e971d5233f430b82bf0056536a120c10f00820a0c1068241008222f408785710082090425c85111e921f7443a85390c8a1f6c45e810f011e12748ce9347063a12e4288885f23ae160437980d51b523a642e08f7e84f3510c008424185fa043e13c810f0506010402882a104821bcc6fc42a1896a010400882350a22434c0be82a104a6085c6f883150bde4924814928a84f3043c1418041010609e46798cf9057e10b4a27427982fa32f2087c04123a2004411a82ff04f2043a17fc2db0082402404181550de632ea17ec083197d0bb60208a37250e0042120c049008200cc25a808f002208d4288847d0a7647549c58b8910e61cbc3a2867b10be090417684a085b7020c66242178092010425a82170e8a500a150d2110bde3dc2141c2e50021043e08782a084f301048e887df0fa6402425a8011046a01247c683150541055628884b5008247443ed885f02aa1f7443a87df10ae1f4c0478049231e3f3a082c105008108360be8dfc83771dfc8894041837601020abc5091e29010602081e7093a1202041d057002101060ab80410106071e008829b09721a542888f0905d63b7435b87eb0d42218c942408381060d62020c08302ae012425c80410476071c1bc8d1c838f0104688862b1a1d055e0089057038d020e0dd849d063a020c0ab820c84772df4008420d80220bf411a8041041a09043798d1c841b00445be82fd09720d4c02085111ad22ec46aa852f039a198491f887310be475c2c0863b09e2176416793fa82af004424e831d05fa020c10684b9008208ec0ab84288477004411a8252841b00445be8611097201046b38d550de62e2494d90710c8e19dc4f48b510dc6183a041c49d01060c720ddc01102a31a5484040838022020c0e3411185a64a7a050c5051f85020633b918880f319a492c40778bda38a2037d1db1c410046020801100ee346a008c2db093a01dc0408079002205440508279005a1a0c25c8049022201bc13e85110d7e1adc350867f250a219c3f890a882a301e403b90870c05044625c87cf0fa6505c38040a180820c1ca1782ff1a15004616d849d00ee02040f38079014206ec0088041177a2eec016804909720d2c6ba835d02a2505c23b81c9286e49bc3e7844700de1a1c13e86cb0675004604884b90a2211f40088ed910be08ec76e914f250a475c3e0861f10ea1b9440a4011897200b491e848d1f9a1cbc048804908fa1f3c439922b00de4d1c14482390d4a0044088855510fd06ee05080770082083469482db00f2127403b808103ce421c25c8041175e2eac6b381bb268d0836106804100ee34a2106c0a1093a01dc04082db005a01e423b83630cd6012425c80410a22494c29c812b10e63b6442f820d05050d8e24e8077010219ac16d802d009212e4288823b0f9e01b409583630af22d821b1c0770c050a0e8a790970342430c698423b9db2217c1b1914e82a7175410340a185b6127403b808100f2054c05080c7005a012425c80411a2a344c9a3864710ea21dc10b88550fa61a84246806f0d0608ea0a9c49d00ee020403c815307f2010406d84770cee0a0a1fcc041210e34420a9c49d00ee054c04040a187f201e424e8077014202021fcc07706b3010468540c78592031a1a5c5090d0d0b6e03c849d00ee0204020901919210a8625a85110fb61f7c42f87d310ae4a14924922b2516131413283ad0cf61cbc40f407780f201dc25a80710a66516c24e831d00f201dc25a807102a60a8491482b9018d0a86183942f00821f7443a87c10c8a036c17f8477050750dc3db875f0f4a111c22191ad0f7e032419f8223003613d420e8bde80ef0a0c03b8de682bf0b7c8f7414b833e286203bc28300ed045e32385c304b101de0af8077006201e4288811709722f540a582a105b614ec29c84b9011e144423e900b0fba025c2f488150db61b5c76e8f5525090b6e25c804f0062023c288847d10e6217c0f2910f03750a86160849d17aa0c749858ea8822f01e40af807700620a8408b82b9060e50bc16d8cbe861f197c9f842db893a0a9480c84e327c60c748cc87db1db23b7417590a705660cec00e801704620b6a08bc03101321f6c76c914f1dba1f7443a804f01560104288853308fa127408b831d26ae45f425982eb060e50bc16490a70566007400b823104661aac18780f70dbe28ea187c2a527c60cec16dc4371869045e17580310132023c3ed81e50fc6210c18381e720322e1417982c9214e4c2ca1b82b3045233d43b683c10f7605f41fc83fb022e0d6478242a18062010467e90190542104c04b42a1893a138c15287db1db2) (ReplayFast.packedGroup 6 0x1f5676d91428ecb0afc893468d8d06417224bc2d321e104fe0088d4c822b3e0c769408b811604541a9876509b2141401d84990d1a125c332813f294641843cf877d0f5d1f3698b92e88f1301147774765822a0d4c045856f0ec91ade28b90f48d0f0bac90c4115a1260452227c03728623fec96041159bee022c08a844f176a15ba227c08b022a136c09f8665176e2ed42718635089e1ada08ac08b0d0e05a408a85d121b90456343808b0ae24e3c08a8e148d0f022c3c48f5d1f2e4e445fb8e01057e1a1a3c4d30b011638047cb91410eca513414682bf013a1f6c76c8e0f11c636123b2c13f0cca138c31a94a30d6e1c34227c7870d221e22142c44f050a0c6a343ce0f1b0a0e84704408ba126022a1b4c0312651022e26d8369099a04e43e6813f0cee528c284878d20fa1ebc21e87a50e2a1d947fd821f0115194e1068e0a872f0e5c75481711c690e5e0be94de87271a1c856436986d20d4c09f867709c640c482794a30ab616842b48393072e41d433e844b04fa1f34284878d2102194c9fd87af0d0605a410a82b920e24e9c58582b700520bac3ea8df31a42027477c831a8fab40cc248885b10520c6c68e4369827e19dc3e685090f1a2b542719031209e10f43d786cd0ab615a43d286830d121c541b493fb02d20ae469290331c111f3633b813f09c6413c35b87090e6a1f1e21e8a4683df41d42ad81ee8f8b00446ab47c3802237d23e0c74b095d06eea1781ba86d319a41b447bf863a05dc75347b3956a31aa04dc09b0f6605ac6648e2e8f6735046648e588f5b00bc52747ab8c9602923d4cca9034a329a1b0c39529460d849cb47a7802233023c5d03523062b0a052c0a515851e2621e81f48f0b19dca07443d8f7210f43d7477f802235923bcc0111c0d1dde290848e8377130c0dd448f8056123a3bac19715751dce1c283048ed3004469141bb8a0606ea19ec64b0679155e32385568ecf490c8598ed08ebf03e452e475d8f7211743db47598b8605e43248ef68b6316c40cf426984d20aa23abc38702822f1a3aac89b0c491d4601081268e9309f430147038abe499a34bd0f11f3d04e626581390b3240c2345cf8920fa49bc83a845d2811128e2518e368abb1c0c75a445f899612a4a0292bb0b221aa435387810f72117c234855c837719a491a8579225a1a2c34b81bb2646224c38e47419fc2381239dc523225d1cde01784bb26f91cc616a872d8312175c284821d014e3df407e8f0701761002395c5810d4212ba394c03324f1093601e824c8e4f1424019922923a20ae40b486cf15ca4c02392d1e702891c8e9bf802116451c7e07d8a648e0f12ec7b84701857e1c02381c4bb1a1115569289034869b15541a647019fc648a2216c03108591b0e16986c28dd329847c941eb859207aa371c5231db24dcc59e46c383060bfe17f91028d7b023c76c87f30db63b7a310cb51160218845a546b78b7e4db4761437d83060df2352c27d0a6d0f7e5298a7107be2922343cf090cb74c5ca40459389da1b32094c58f0b2504260849195025116ee2dd8e108cb32ad47ff43cb86ba0f2a303c4bb0c0d083e167820e8c8314243744025812a0092127d1e9049d17ce26585f28b2714bc2c94127802a049a2c4c0610b1115663a4855885fb2ecc17e41bb8baa06ea31ac13b0d8518be2848fc88237127408d432b86563c32201c403183118ae3448c048c3f2b547e246178a123fca1a6c34d0f8d184e3a38ee28c1f19849544603857e4baa194c3291fc917ce900885c8bd70f7c415440fa876103a2e2c74116410a3e1d6828e8b77348c0b98dca8b27073480641298b2604a22b1cd6502fa3ab2093c563024e168210fc215043e182a2d9c5b31b76398c0d18e368b6709e46ca81a51b1d157602c855d099a16720b1c1630c96310a2d8d287032d167687e914d073916262ce81288ae33f74700455d8e9a196a1f5c28b21061ec21ecca5b143e0f641f58a4485070a0c70045598e6a3c6a141d1a5050635c22abc64b19c114de023852124121f9c05941b3847206ca288c17b196d0efe77e8641030203f21b5c36b077d142e3268c82892b14143668a5f092912fe22593ea897305d446d44b5896641ec85a446785be119a24fc27d00d5123e023817e847306c43239184836712ec23d802d008e02443239347230a21d443b81b3036a21543e98fcd091a48242b58289050208e48bc40c59e320312240c4b3268d11c626d8e928887203c40687ff1db247fa216c2bd17dd10a628591d0883b0eb4099441b857635821fcc5171d3a532c71543cb9bc60afc6f2438b86ba367c15f8d9c86c70d7473882bf1cf50d7616082bd1be10d663cb915a86970b4c1e542ff8bc24ff217ec50d05aa0bbc0c080a685df143431742ed8ad20b6e341848e85430f3c7a641e3854611c209bc5d703c5023609b808c851b00c46f5428382ea34d2128c38b04a109e60d694fe84cb05c46e642538a121b3450a8604848330045fe871c84773fec61a422d802e43aa10bc1832205084e63491991b8107960d882d6838f143480880e703021af20aac18d202102c605880fd26b904560b98dcc821f223496f4105805e457c24640838a1a5222008c23b0021010665e817d198900460088105097214443ed885f00824a1402487df0fa63e3413e86a104f1004608280411f260ae40418ab10021)) (q (ReplayFast.packedGroup 6 0x4260848cbb0212045c3e1434189ae1a4c24a40b1a27a02c208bc117021237ca08bc341022d1096261924314b21a9c2968ab5288a45fc07f857d217e2d6c0624341898629643538ab5285e14148bf86930d3109662378781084905260bd81751b81045e0849445022e05245a094550a2105560d086b6822f096428a81550a0a0d046c9919d233612cc3f08ef52512045c6d8434184b2123c1a085118a0a1a4c8bf942f18ba15f42bb94a521c5123e28a8155091e375212cc1551a7a09641a08d5c84b3193468780470b864dd4a2f888d096609620aac51102921a4c8bf942f21c205543498505285e317434c41499a3a170c32381491b1a40bc0b987e11dea4ccc2fb41498056011c0a48dc48a2314149448dfb0c8e170c5be917f0d260d842b490e11be214440be83cb1ded14463498505285e2e9434c44818b8650fc2fc43279db20c9a14ec7dd0ffe0a748cc44438a2232f2193c1ad064e052a1fec2790f510f663238cc6873741c41ec43418a561802193cf5324310426843810882bb4fcc9df852d0486057485f42d78f0e1b3a12dc10704b50556261852b24e2165433084a900c605540e793a0848f15a42fe401b8186032400d91f2847f191c28987db0fba20e443a84810ecd08de28986470c490556295866124e23d140099462821f165432f85b4821332fc084810f027305540e3410f82123d6408740c58a5a017c2cc85950189043e6ec942f021204e428a85e50c9a08dc70e823f005a3604023810f0e7617240d1947122161fa422182d7001a223440b81ff03fa17e4213812f00d217ac1a08246821f004471982e10a1a3e94369801d0eda44e471b810f26e908fe11f85e503320c9ca3884b32162379a193d0ed1c4108fe11f8da0846f04e416e864d07fa36046e4850d0e76172419341399eb237646c0804705a20044170850d046e05a47038bf527f604e408585df0b2238341cd8566846f1434170804700223dec0098e0717ea37f4265817b22724fec706839b1125080e2ee840083a7145496892a7063a44ec731414b8b86514209cc50d2511042669082370bca14cca1781d3021233d4673817d058204e4164814b033e080a0a5c01119f62e1c0a58cff0843132c89c85950ff5052e67a803102fa50fc5334139806205f493487db10720bec28a8b87002233ec4588cdd0c9a45cc2598a5924861aa43b38ed119fe076431b862d277904260e982370a6650bc210810901ee04e42af85c5058205f428a802b0bca197c0a5804721ea0684327863f059228e2327c65f20da108c26585951e8a4e242da85d908e653cc3dc414b8bca3654326814a8b8b52bc3ed8ed90582171456682eb05920acc51e90710dc229022e2c515295e1f8477a87db10720b040be802b011e2f2c6ca8dbb0c9a4d5c2e18a6707ee1dbc16488f3147e1fcc32786c10db2231c2e286228abf14540088ea71cb236cc0bc848f261238140d081a30cbe51a471741398a2a004473f8da11cf2391c0be848f26123a140d081a30cbe51a471041098a2a0044015855f027205f4a5787db1db2200c6358db5008e2b3487a8477286e19dc93787bf05d606843c384230592429c159833b003a08c41198f1302123b02401c7bf0a56132c400d1390b2a12a43fdc0630cc240c421191948f7f11dca1b926f08ba41c42c7c2c9056504e616485e50272194c7a4413988ee36cc0088ea718c21f6c76c8acd05d604e493782b327ce0cea2afc0111cfe368473c817d1e921f6c76c8acd05d60b24853847705660074937913920e1108628a801103a608dca1787b30abe031c210831d233a12cc2c7865f0846464417d823104ba19f22c7c515063a4674008802b0f7e12cc7578a670eda464412182c9003a08c483883771dce19f404287b088431454015942f0b1e05f4a5787db107210848ce84b32486296435386a900221ecc89d87958b2216641218f030d8f41c41f5442180221ecc46a913b09961aa42108e628b1f145472c864d233646743ed84b31072490c2ca82fb0ece38122afc0110f6614540158e7f1cf205f47a487db1072235489d84cb0d523a14210d2430c8e170c53385810b324bc431141d3846e14cca178421170e339c018855f195e145c9858cdd01ee46643ed87dd1db21ff49ba84e119fe405c8c08ccf0bba0be476081d32981157e018801119f6145416f88b119ba45cc259941d14b21abc9e14421802214cca1793b70a2a157c0f3919b233a03dc3ed84b31db2108456682eb202d108616f8bcd1b6a11b43c7901723020a561bb87b1088e0a54210455f8a664c2c07b935f18560c7416f878f202e4604265837705ee1086151859c8537068488642379a42108480e85330536079c11b429b997e08340088f490fb63b642af831d1b6a2b3423b829b26c9157e26590b088431e3ca2c439585a64bca1c1d03f0bba154a1b0d43b05a604441e482b5004208c4119830509920e541c1844529824dfc278879508421b521aac4e3260a19f43638385072211e43dc40898cbe138c8a0850d006e47a484882d508720d849fd86890e26163c09285b500fe157ca2580890cf90a460bd86490ff50066117929b00720f3c00c8355052242b202bd0ed0072015c0cc47fb835a3d44a4347f980223a723fbc0111ad90a66284866b030a028c46c8299214215ec87247e7a28235a23ecc0111b05) (ReplayFast.packedGroup 6 0x94a098ccbb00c301842b9824d00c2042428a81651a390186084824d026201840dd853302c612ec017851508fe49020ddc131049a1f0c295820302620184299824d037603f428687c30a560e9c2ca81ed8a1a0b548489149056240dc15a8013078e4ba425841bba2761f0a030c24d00c237e20d9c0cf23ca06ea030c0610262093408481ed1afa08e46e2818121da37ec5f38be30366378a11cc2391bf507b600880cf23ca37d40ddc52d02ab0fcc4694061849a00446fa85950a5650bc89c84cb00c6018425490311f1246543d1926e8263093408484bb0a660d3c07f801102aa058c0988d5b1aba34f46ab85130b864cc44398839064e3d6c6874131849a0d3c299815502c6042425d81bb1caa3a94289860726621c1c341887505721f748e88177026106ee25d8515233a37520aac24d069e04240aa8d5b1a7a093408484bb0022355c2ce8d0f28e2413414d8d2c82ab0d0c0088e9d1caa00bc25d85150afa36bc02393b9037648ec88681ed02a915f600885ac868712ec28a8343233a307a1a1c4bb0afa0d0c28a919d248230846c9887310ee011ca429262868712eca1583428afb12ec017847b0c9a18fc61085152276364c92b91d10bd217bc7e691d50d7a214a1a7d30b049a34741268df102120d3c6fc8011097605f48e8936921a21f7c3ee85690d061f4c43a93470f0a3a7a1a7d30b069e0044126859d0afa16b689d8e9c8b3b004489d8d568afb04241268df102fa12ec9b48569069e0044299942f1bea19940e6906d0a5e017c2ca91c10c7a12c43d18277085346542dc434f849a0424985834f097637c42be8daf1a1e36c40be84288afb37c40f384bb1a3a01446fc817d23a21f7492b8875268e316a233c7d30ad21a0c3c2434f802237d4332930b1afa4eb42ca8df10a56145425d847b008e119ca4b834f1a39119e23d8d5b1c5a05c41a7d1d10fb61f7476c920310ea489c36d921682cb1e3425d81650c8a4904983870686870c7402f842284bb2214455424da74609747ac834f04ba0424a17824d0686145401784bb08ce0b84286802f097640440b481811b12191c7b98683084235da233c47f268e45f46cd4421a482108443a44498302462a1a1c1390685108644685c922cd0d0e0178515002212ec1a1847f22f90d0e6168343063909361a7825d02721084084802f0976093423f932e849b0b841268de117ae2f4c0d98dd2868714ac1a14423a2720c72210c10904ba0d3c09c80470a2e12ec23d842110a6215c76c8877244e4cbc94c9241063a1b6c322852b0b2a480a210c02f097611621a7c42104ba04242118dbf027236641a7860688470424210825d0272145425d80470a1a0244017847b21720a84341848d142e214c42b8ed910ee3c0491392410db607c43f986151cd91086084825d285e0044243842100aa36f21a1c50d074e10e41a184008843145400882a11c22011c048802f097611ec29584390d0612344298ed9244e1b6c3f985c108010a8622a873684bb1084084942f0846097425d8515233a031c18e82a103c70bec164920f03c61962150c4bb0a2a467418e8dc102e6434434193bf04860b24a0e85ac84bb031c150801104ba4074743425d863a1454008802f0976097475d83730c961a0c7b8941d05823aaa12ec52f002231fc25d82fb23220b24907801d0466032c35581d703b6182412e90a521a10a8e08393828543031c224852d002231fc9df82430592483c22084cb0b3a490c1c382a30d7e164415081e08893004463f84bb05f64efc12182c9241e075c0ed911d04ba119c4ba90d501dd108e2108109285e108c2be80111a46145401784bb156a017c29688d5099644ec35486a72486351c2cc8591248221d442a848d0d061afc78193d327de11241f545ada1aa1b3a2bec0c70841159e1c283870cee3daa211c4231a8a00446b6852d00be2ee401784bb11aa44e426586a90d4e35d492183730b32164434186bf1e060fac9e993ef0f4246b2211c011116235b2210c1090976108403887688843042425d80711a160424a1784210ace145401784bb0846351c920887510ee21543e9848d24121a0c13e93e088470424a17840b890e015689c80610b2a132c874852b0952197c3278f030f72108c9e980550815159ea1788028a2315a409591b2884312ec2438d13008e10846a2945f1aea132c2ca865f0c9e16f40d0812b248d10863df8bb90841141e1278efe892b14b42d6418997ee3a62084c1891be64ce40c481091bf106ee71680251caa068c98441898376062465f41bb83121e9c0c48109037633120c4c5111eb2144408481890ef2141c24a41898a220424a2285670afa06242eb862e8afb404c2f985b31b02145478087ed112e376428a8e0d1b92192c7ab87990f1a19a43d74567a88a382a2aec02d1bcd1446084942f210e14440088e070aba00443d9852d03d515760088ead0f6615742afc8d509961aa4353879524851576008913b1d5914468438109285e14442ae93711c1515762ae93a31b711576690855d27463aa22aec55f274600447308ead02ee4c240d081ad0ab9157e023855f1d5239642b7945f1c09157e9d18e6118e631c40bb93c51e920b04461455d8c9e1572288c109210e4684705449580223842247c74d0f8111be349917f09821414a5286b50e961a9c830433d84f22eb208bc33d1ae9))) (q (q (ReplayFast.packedGroup 6 0x318a087c0f70de614541838533008203fc030835300660f1c25983d90c8a155c1e8903d0d4e165424e8a6f14c6043c2de9325149244fc4628f631e16161c2c685510dfe0dec3ce8a730ab21e8c7d687b887b300cc37985150e4a4f5c9c143d19a1208ac67143c780661bcc28a912703823d7c1158cf8861f132c187924286e714b4207404180c23244020866b069f0d4c129c78d21024d84348868905722b547fe825286874a1c1b0430b85a6228c031c01d00c60ad487782b080834c2c02041d1a50e074465a404180c201046484239a75a2b0419f4041806603dc379851500c208e402087db27063b64185834319f232b43238eef03b238121a1c53301ee0c1c18580f90de61454019806100824e0c3228343069e32c417887011486112c3ae434f8de6145401983d927050d0e29980f7060e0c2c07c806100821bcc9d6833f833a286a185c06104721f8c45980f70de61454019804127060c2c30784b314b2490c3228353061f166455a86a90d150c2e03080f7247e21d43ee8c91047301048e841c180661d92030c1c100c208e428a86f30e6e1a0c284878d288d08e611c806103820c2c18785150de61cdc34182e90a1a004470882d1063a004431f8dcb02de1082187c5150de61cdc3418f39097648fc43c8829063a00446ff85a71bd10c2e030823903820c2c0088ba31b050c2e8f28fa9019e145437987370d06143431c41c1847207043b442a186a60fa41504309a5363c241a8843f215507ee61181fa854314b455a850905aa1b548708616853714341ca42959dfe43b437b80fc8473018411c85150de60a8211cc53300c20c1c11c80ff09761bcc2658a5c85171b94190423f88a6371a0aac52d019e05520e0c061047e0704008829b0516360a0e0c061052a0c2415c84bb247e070443a430980c20a6e01784bb224d0a5611f8061012a004401784bb247e449c43a82bf057a1f747a481691bfe16ec8ec9287038a4f34724423f847e018401784bb247e449c43a82b903831e340e0428b805e12ec28b825d242e1eb4439830927d109761858315294e3b7a11fc23f00c200bc25d85150de6449c39b82b90905090e1218fa7102a1bbc376875b0cf620d2121c7430e8a1bc211fc061047200bc25d8515224e0afc7af919d1c0508e6030802f09761454379923f0e6e4754233887681ef015409881e301ee1e442368669087a41d207bc1e3039201540988061021250bc6488533047212cc11f80f705be11b43c79181202e544c14a423f847212cc921859114b22ad4353823e83c320e40f0423f88da1e3c89983ea847301c40198243047e47dc7b682388487338411c88750fba4e64109423f9a121bec1b941e380aa0c3c09841d5a50e33a20e8cc69198907269858054838f15d40dd40ef8a124a2202ac1c700a902066548dc111b6338a02ac061198a04240308131010203bc02a8cb71eb2143400881c9251233020e4c51508f6331c12e8ca480ab03bc040813100c20424a1781c9194233849eb91d10fc220443ed8ed9090e14cc28a81d101ee32c40088d0319c20b2402a8d090aae06b412141d18022340c5c993bf05f60b240ea81d1241e4e4a0f0c5c3235644820e4c0ef010204c40308109090e11eca1780110392078466d8c9b195a33dc019851704560fb402a8e0483c307240f1851503c211ec11f8ca3191e09761f6824d864e46ba11fc51508f600cc028822b047e0fb46634243816a07fc175844b067d08fe8fb87e11dea1f6c41c8033045605ec047864d002211ec6598b650b86299c09e91210b9a1dc42b586c10db221bc313825d0c45078e008840b19810786008848708f632546548b7316e20c74047803302fa474428b87db0fc220e477a80550a16338c9c185c3167a299c2e686e30bee1b0436c8771009615ac4378623110a162a0e4c01103c633020b6c3ed295105262599201193d03be03080810262042407781c9029214cc0cd816d01ee077c50383fd19c633540d18cb282db052412183c1002209340b68ce103c2334a0b6c3c102da225400882fb047e142c25982fb0a2a078466a876719a10786259853303c20fc40078c9e83c34efc92184410b32078211fcc95063a338c11f91d0849b05b443a823919c24cc468442398a16145429c416d8fba1ffc8e88c9319460d1464a4149829233e4670816d19a505260a4841719b50766022913881df04c40778081039314341638fa5002e066480140ef810204c403081090a6603bc4ba819b039203dc50d853509e50726164852f05f6090c8c8920f1d9a007406581db03b20f445f88473051503be4ba80ef053601c46508c8f28e23252077c2c90a5e0bec1219191003a032c86a801101de44e464f40818102071e9d18130838705d465a40818262071c09881c9285e020411c82c908ee19dc9cb833f05ee0be48ca85670386089211cc08100c20932040d42f026207241648677033a11dc8c38081272e0cfc3bd822283930d0c098823908ee50dc0e4926f08ba0f342c7434380c208e4126c011275a330211cc061196a018409880db049a08e41a18ca1191e328c32388db111612021a1c0610472042409880db049a47443ed8ca511b6331a126c06100223304a17810900c204c412684b30a56200214dc0711925093606d8071192108e6a4c817302ea326a0ddc5090f1a4fec33481658572) (ReplayFast.packedGroup 6 0x15849fd406fa47e449c43a82bf0fba025c037938f146d01be1068ea88053010408483070a6600a405580f906a611bc03740b185764b52037c04700de0b4c05880c51ad21bcc7778ed910e64a9c9b08d66818b0b4c9b0830701560d0c01580471dde1fa43ee8a37012d02c618380ab01dd01be023851700de02c46b486f31dde0bc476c8873254e359c06284b30aaa357c32293610f1a290c16782ab06920f7a062c6f3008e3bbc76c8873254e359c3f587d3241605446a540b18162011c77787e90fba1cfc7c940b18056011c77787e90fba0342037cbf700de359c379878b0c9a08e46a0406f8a56145c05583070de601bc167929b1e12018c21f82eb25d23b7c2568ed909664892037c30729ce3e4c3ed8ed9206900a6014835300de130c5a0869322fe004c00b90e1091e0d2c830406f8082360402080f70a2a0b4c08483070a662ad4296840f00de359c6b485c30c8e2b0c439883924da1a546a580b109664b2498580fe81630a1c37988d509961abc589406f956a14b420780f7008204240158149016221d43ee8097018a00ac0378f92829300ac28a86f3224e14ec43a87dd012e0314037c2bd1d064664634806f1ebd03de0208109060e44ec077c3d92271031694394f6805300a4040804126723602040c353156a1252014c08106a611bc01484b30082042418385330a2a03145d88d111ace35a437980b114b2490c32385c30b32164443986a10d4e4aac41c87990ece4b241f58e1f08ea03fa062c029008200ac06280d18ca6025a062c7dd10ea02c60208109158602c46dc86471b7502c60208645096614cc52c80b11d6a0c3c47040b189662964322804102121bcc18781d2805302c45be869321c2010408480291a16130c5a08013091e03448bf4029968200a4062912681a301f439a85050a5a490c85f83b30ab62d6c2f140c5860e0f2a058c041021234840159127057e37f2040c3530a2a14ac04084b3095202c485f869322fe176ca3540b18082042437980c5005644ec6dc80b104563652058c041018a4eb405840c5a2763442058c04102121bcc2998307072e44ec07c833e8103010408483070a661bcc89d84cb0ebd0186229870080ab49140d187d480830044020806119810106040937101020104058853300aa0c1c06280fd05aa45243968640818b14b455a808105420102058c0b1008202040c78055060e14341a982d521d6005c15a8ecf087e0c14855839905323ba482340b182aa0102040c061198a010407780b1018a0c1c030847b0a6603dc985850b01fa2b0c949887302d2061c068808081ef0314058806101de01048f2850b158621cc41c88750ffe22341e986f30a2a11ec1688cb716ce331c5b58cb51826024c0b78c4d068a3d5c2b6856b0b9a1bf4360843109c903be05880c50de6010403080ef01ee142c0e08ac310f221ec41488130a660c1c07e8eff00c2142c8a48ecf05d632dc7f092b119d606b465540f78082031405880ef01ee12cc183806105aa043c0d9818121d63df400b82b51d9e0f3497484ad095e13d42c08161034205244398ed91072450c11b8cb283670b542868061029221d44468cc7197a01840e191a904cd05263798061254e331a07bc6f30a2a018423d853b10f221cc4148ed9197a2d9c6638ca516d612e42e1809105e20de459e9143196a1734000804d00961b040da818123aa43b42b6856b19721c1415d8285107503be03080c50de602c407b84430a162b0c43d881310f220a455a804101de32f47e3823f03420aec469824f197103de0d980408163031418380410a6603dc89d80b081ef031407b913b029105b6087913882931654020852b04060104299830701fa143429583a703d903de0628307008249cc07b81318966228c087c2d500c503de9d6804124e603142ca80410a1a14ac1d38061194a0de402288a309620b5433f8ef2818b0104030813100aa07240f180c50d3603bc168806108f603466638ca502da32d2062c52d00be03449498187018a390a077c061196d02961a9856e808303dc0208061021e05245b18c9501de075464d81d11946192c0528373191d03be03080410292325408780f70de648fc95284b301de328a0eac0f710f6204c5fb8ca30c9602945c78c8f192614b42d44149821e4dc40a440ef81de07720a4c10f01ee010403081d10292070415f92290fba21d45618645069d070666d8e050f5632b20a4c10f01ee0c1c299804101fe14b40a484b324860d442eb80c4829300cc379851500c2070434e8309029107465fb810e82930af4672410f81ee1bcc28a804100c207446508c9525a221cc76c8149021e0004777913b191d0526030804103a2325407b83070a661bcc28a8ca125a221cc41c864d01fe328c2e180a51eb6323a087c0610082074464a80f70de6145465092d110e63b6424e810f096605244518789191d043e07b86f30a2a4df4341821b021d074608780f70de614540208061006607441e885570e4a4e0c9f2822b03aa2c720e8c0f700820c1c08781d10966480418543d985a6018a0e8c0330de61454030923f224e21d415e8f5f0fba08ac0e88ce8821f03dc3798515060e14cc02080ff00c2043c6508c9519364b440bd864d10f221cc43d88291db2204c7e381a111a6323c14882f120fe3bbc6518fe1192601142958c971f763c241e683c7a5d2)) (q (ReplayFast.packedGroup 6 0x79c05580290a661f148a08d5d0c9619a438f42858052063c8a0828485871eac74242a385e2145c084853d0f5621e475a882929523f84251424d8a2e042474b824d1d310a8600881091d2e355474994a90a1a4a24714429f829201c400881091a9639fc7418e6f0a1a52a43d58e2125123a120f1c42d25ba0af43f187db10523b640f1429980e235243d58d52852b00c40a480710a2e04249f28bef27063a440b58076850b04246aa87ab1ad105260a4807103ce4e8c142827b03d1096e01482a500b2074412d428580e205241428035274600a489a81e70a2e07a48a081170a7a21d442a816d80520a9402c81d105921334247914106a6512c982824f0d4e1a0c8478c3509220e9400b8569214e0ad4449832f0d8d045e0b6811683d307a40144285a746052403880110a2e00a4142803304563a1c8a08e8f0c964f349c14285a74600a489a80710a2e354409f92d110e60c9c8a08d52841b39ec2f68e2283a70d4c2b78d6e829300a489a80710022079c28b81090292074c018822b27463ab48a08eb50c96104c9c141d3829201c40088517021200a473f91411d0a06b495291df02f205dc74186571cf105260a48070830f13a40e94149821200a489a818f0a2e4e8c6b392d110e60c9c3f34071830e01c41618149030e06d418e820d04f700a4152944b0d52133c35f86890d06450402c848f012a0d4c164824f186a423c00b83a5214e0ad4197907107d61ec4449878f0ad2041c82e425b80520a94267805906a614aca0284ad0b3e166c3538f030d7e107c1f54071830e05240da8071012a09ec055853301f61dd41a1825a84f70c74014826780b2133c12bc48f038f0d4c84085f12446071a11cc033242e4e5443a82b911820d72038c149036a061c28b8071047200a418e80590966123c01482a5063a4504019805928961aa401482a5012a0d4c164824f211e30d41d28017214e0ad419790710eba1ec4322878f0545074611881d0849f118c17c833a847305240da820d86a607563348252836b061c0ea4071815601c20a4c2370292061c3798029226a375204fc029226a143401b8059099e123c1a991fb0f1a42042f886690aea1ee4850843d27f6081404f844e829306d40c3820d046e093c2b98dd30a1a02ac6ea82f1072a00a401b8dd521d605a416a850d04720aec0a48e5a847308e418e424f8ae6393c72b82f1015614341ca8e57063a08fe70282bb047300a401b90eb05aa143402c84cd091e0d4c9fd8b1b0b2250149d284f525d210fc222861b033108de0c38d18841b061c01491351a31080e28690eb251206620f9c187063907b60848d8083c70bc48a181f3063d07760848df283b3022c6ea41d5821237620e9c6eb0e5618a20e8c6a905ee09ea0e4c1090ef1070e0088de883830424a5480111c6506d60c3802922820c720d9c10900223a9a0c7c1090efd061e0148533011603b40148533200a022a0b6c0292282351a0aad4a9002234ca0a8c52f09f1042626d802881f3355c6b082f11fc101be01486f308e1010676c921905d643ac16a82b302d20f3c46d8e2c80530044020802919810106020857300dd010603793390082042403780110052359407c81511cfd03e63798011050e4b749ad87e30fba36d4414887507de4b64757844b254a0c7407bc78d20f901be020806f0052458c3bc40c5819e4632037c06f16fa00a4062806f008204240088d23002237a401586930de614cc7e08505050e4b7415e8b9527ca1f8c89382eb0c8a20a425983230932112c00b82b720e21eda062c06f0a0a01040848029018a03dc81a8ed910e61bcc28a80111ada35349688287063a4b54985841a81ef40d43f487dd00220c1c7c9839506c5031600880291b0601bc02081090de60c1c299852f217e177406280ff0ee903160378041021200a429790bf0bba00442dd85c11a461a4c28280111e9203143f08e871dea0d02062c6f30a2a2e5415e82eb096a288a037c041021200440148d651d5a1454379802b018a39fc07b806f1d5e191c9c1856302e63a9c9438e3281ef00440628e7f0a2a1bcc015822b063a0c1c6da8047059e08bc1bc90f109661a5412b930b24fa0f84792406f8052010408483530022359475680c51cfe004428a8ead0de600ac115831d18d60b3c94d8f09241e10fc03784b3232a1a5481886b50d7e165c14f871880df00ac03740c580221454379802b04560c741438b9525ba4f949ad82eb0fc619143238db510523abc85a92d9261614bc00e844b0f720adc158926f0d963b34031c5dd040d00a60148063267203da031c063288a00a407b4063818a00a407c8063288201040848caf193a33f467f82f10de64a9c9818a4d199e0afc9438cf480c714ac0208109060e0b3c94d8f0900c610fc1e340f986a600a4062846f008204246578c9d19fa339c37982f125ba10b43ed86471db233fc0ec9226818b0d4c01480f70982296499d85330082042418380c5084903de0208cbe818b19dc18740b1a73a1812014c029018a02c2077c773219502c60208109060e14cc14a857300820424a22850d01de0e5407b82870de603e46dc80b11d5103e607c8d80829346a437e40f9850e1e2c96a86470576381207bcda11d063a14323878a81df0104084830702d90316014835301890346323864d1cc503162968401156a143416a84cb2486) (q (ReplayFast.packedGroup 6 0x45046d8410181f6027c07680a500ed03ee04f80ed0022029401490570a2a00140848bcd1b7236ec6d08db502f2193401893830de6096c6d440ed800a00a429981f300b203ec04580ec81f700a40f98059000a0a9416481d1011a03b62118d9a811b00a415284cf00b2123c1a980ed08c20232052c02920ae027c28a800501f60404325810b0066003c05286f327ca4e0c6c581770bda367a052c09f021600a413380a4821703ec080864b013e142401490570a2a00140848da100624f546c785ed1b6605dc9c186f3273e36a2080c02920ae027c28a800506a614cc08093a30116026c6c886f3021504062848005021200a42998d95273e022a07dc02920ae027c28a800506a6004407d86f30202045c5fb810b1b4d045e04f86f30022145400283531b46042e9f2864504a5040600281091b762fdc6da40fb800a02945fb93a31b6102960088509000a4e7c6d5409f814a040404f802909c601642478533226a022c07d409f805204040528533226a022c04f41018052029461d80050fb1029601490570ed21454080810b060e1bcc02c9141014a14cc045811709c62964350848f2486166429e813f25561e64439883910f220a411b85910d4e0d4c1f58d1b1a4e1d9c1758e1f1fc211a468f413f80521da48a08d28821700a42b280a4820300a427183530ed201642478495014b0014685409b800a00a4299808b1b2501c608480110f6614cc01480d70116025474292a506a2103c43a85d71d221f7404d405787de3aba026c2b50202009a002c02920ae0012025c72f0485010694d8f0900ae08bc005c4050cb60952002c04100e21bcc002800b0096029423d83ed1bf5012e055800500e2079c299810b009a0104379800b02c6004428b81091d2e315c62a8e751d4a11ec019946d009638b41b08df08217002c02086f3000a0134038801103ce029423d810b07da3a7c6ae8c5d01f5042e02086f3000a013403881e70ff231646ad80fb8a1a00a401b84cd00b20d4c16a90eb08720e549fd86910d12164487484af0d5e30d40cc83cd02160acc222937e814b0104379800503b9002e02086f3000a0134038801103ce145c05585330052002c04a80fb2282197c74e806f0c9a05e48fb8a190fb63b643fe84e11c560d0c0cf400b80821bcc0028011005245046ab850d00520e54044400580e20014026800b00ef07a40f3827a800b01dc005810900e2001401880a523321f6c1938e0c814b002c002803100e204240268029054a138c9f180770022079c1a98eb51d5a06b402c82c903a2093c1578c35012e005c3ed90a71db21a1a002c07700160134020807102123a0c74283ed064e00143ed9198801700a489a800b08f601dc052803500520a9498286892896138c9f1851706a60b2412781e900b21aa40b68c35211e214c00a8017074a3b6485382b505d60cbc83880b507d61ec40d085890f1e3cac1ce4077805245040f4400b821201340149135008201c40f38d67031e193403b84e31ad206b41f683270b86104c005880d11164d9c0fe848525710296026804100e235441f68d5280ef00a408491351762096a026c13f0f1a19a456a81c700821bcc9d186690f1a02ac09f809500e2079c29980fb014a04247378e990062192c0d693d5144a01dc69b87b8809706b40488177295e43d43ed87e10096013476c8839102202d45c882f50db61b8422885ca827f15cc02086f327461e343348ad506a64204052807103ce02ac2998d5d01f6192c0d68a252142077c3dc818b1a6d03e616a90c880c331440e34041829201c428b81090052018402080f92282474c115813f03c61eac747413f845637e207cc04100c2052403880110a2e042407c81e31cfe4e0474340f98022145c0848e9327021fe2020c061029201c409f804105e21eac07c8155030e14341ca87ab05e2079c055823e830f01c402087ab01f234a20aac0110a2e00a475d8d6f29524b4401b8e3d10f20e8c414874081f300a48a080f9053600a48a080f90292022207cc13f00c2052403880110a2e02ac3fb92d102aa21e41a1882901f10106038818908f601840a481e70a2e02441a980290a6606cc0b1853d10ea21e443988b31db220e40e08059099a123c0e180370a1a074c0d68327030e02d402082eb0dce0b5487582b3102a0e549fd91b50c3a164457f41d380e2052403081b31bf5070e6ad83271ab9070600887f9064e3a7a0d9c011005245046ab83f9006e0e8c044413f80c205240388517005204fc01b81b305e21eac0e1805922821334747864d29524b44713887910f60e8c41488131c0a114c0bd8321185e08020d9c061029201c40088517005239d473892d1228221cc1938e76831301840a48071021200a414f828503120bc40d991410f563ad432682a2836700a401b80110a2e042475692d1038221e41d188291fc206ca0c4c2a1049901860a480710052074c0c4803300c208e40f184b3014a0a5402c8256852b004405585331d3e14c4628864b081e0d745f7406183a606240a48071002200a46f182f100aa1eac030820d2282389c2f68e048313074c0a480710022042414c81e3052a3a4c3258188853301c40088109005239fc73791410585074e038801103ce0c2c3d581d3014a027c70941d380e20c2c3d58d29002200a48a081d2827f00a409f914105310c2e0a480710ae6) (ReplayFast.packedGroup 6 0x521c73a43fd868637c21fcc4ff06150fce7af83a0829720e476c852302950fc62ba88b881e303c426f927e87db199c2688f5d01ea153217ccb5d0b5e055a052d1d10fb63b64820934c808b04ac09240199e124a6c11782eb05f20f040598edd25c60114052807f01f600e400c802683eb1d143a384a503e9052e32485c3035a052c438916a82c3058455243eba8c20ada1e7c7090e220f3c39142118b86148c76c8edf10be4124023809108fa146435e86e5094a160430c85f715ae15a410885b687d341c4937415f81e6057a1efd01907390f76a1a88e287b3071ca2d80ec87a305cc08b4313857e4a32041c2e9010508b616a8199045a0c4a016c02d050e41941224009850e00b43e98819001251221e3c45314590136169804c87670c6c36d832286f30a1c15e92d90db60c6a0f2c521035a0de49a241758a4205d40f243a58256127a0b7c16f022d0e8e3cb8726828b47dc0a2439d89d6022a1ccce87096e33a21cbc5a10eae4b121bec47b200d0d8e33384fd06c603d42a543798c9252aa1b9ce191bbe51b46e7436389be3fd2141cd17198105863a8816084cb099414143618cc6519a1a9d25520f10d3e20882068693034487b811680174a6c784822f001603ba1a3d48711c6384a1a0d487031509c616983c9022209c48ec433f8a4606b43aa948683d305bc0bc81e884cb068c132433b8a4e018a197cb5b28e90c9e164906f03d50c860fe8237246d0c7e04a80ab0ca60d0ca7b431d81d20bf2077c2cf25363c2411790f1087e03ba187c2d522923bca185c69521290bfe16982fe853f0e2414f42f585923e9216bd43b0d8507ae8b081ea85970f741654135859e04d2161c23121b10abe34882d6854b00bc2ae42a38bbe0df2094c5d902510a862ef9276853f0e04a634125a946049214cc62b036d0a567c98cb8851b515c81a4285a8ae238a141c279038d09ee22982bb0635099e0168047050e42da132c1ad0211096e26d84d301ea4a7212bc4d30d26426a12ac3512446428a002c0050505094e0028570849f0014132424d800a0a32121c005068d0906002824084130014104423f800a289a11cc005293508de0028b80845700145c6420d800a305a0fec0051c0107ee0028bb483eb001463d41f3800a31e20f6c0051a8507a60028d3483c7001461941e1800a1bd20eec0050ca107660028d7083a7001464241d1800a3af20e4c0051ae5071e0028e6a8387001475941c1800a397a0dac0051c1106ce0028c6e831f00145ff418b800a385a0c4c0051c29061e0028cc282db00146924163800a30020aac0051bb905260028bfa827f00146fb411b800a3a8a08bc0051b99042e0028e24821300147204101800a38fa07dc0051c7103b60028eb881a3001470740a5800a340204fc0051ad5026e0028eb6811b001474d407f800a31f203dc0051d0101de0028e8c80e30014739406f800a392a030c0051d15015e0028dea805300146a74025800a3562008c005176d003e6c28005813e003c00280570de6004495288750fba00948fb85150c964f9401490571bd9009604f8057001e1bcc00885150c96009202bc011013e003c3798029000a14cc03b80d7011614540da87250c8e377a008c09f001e1bcc01484e3000a01dc28a83530212015c0198061045600442968a59248645042c8859920ae3a3c15e92dd27ca1f8c3f086451052204422f8a931c0a114c30181fb04fa04ac9829045094d004604f80570066003c28a86f300c208ac008802909c6001403b805320ae3a1c15e92dd27ca1f8c414806f147a483c33e807b00fe3e04545406f813e015c019800f0a2a1bcc030822b000a004401490571d0e4f94322853300ee035c04582d306aa1d247554061805214cc03b80d701160c748a08de080af027c00786f3000a14cc014807701ae022c28a81090392450475a80d1004b4f9402b400f814a01dc01484e3011a490c2c08071013e01bc04d800f0c9600cc002853301ae022c28a80251c5a01849c140a5805201dc04684e32486166452c86a900a6123c1a980a5260a07d415383030cb102960148077011a138c92185990b22296435486a70a5a014c24783530d223d345ad877d079e081c3b586c90f420ad400b823a813700a403b80d7238a0236014807701ae1f0a040d11d1c3e3bc2038c0290a6601dc06b81d880df00a403b80d703b9018623d808f23ee07843ed40578052042482b8de6800b00a403b8053013e00142718257013e0234002803300ae4f5432580110a2a00a403086f327064f940bb90570419018604f8005002200a403b80d700c1015e03b808106a615bc04f8011000a32040e34005811a015c325810900ee00443d983530052415c0028495005201dc06b809f0a2a0424749806f27c9001602b8611013e02340088077000a042401485431cfe1bcc296807080af042403b80110f660d4c24a810900ad0236299802900ee035c045800506a6046c18e8c2d092901de04f8515000a00a482b80a501da03ec019808d0c9601dc379822b27ca369203bc09f011a029407d8077000a35f2046c0fb01da029404f8515000a00a4299808d0116026c6cc86f30c8e1c92046c02903e6016400282a5059207440468d7881f700140f640ed814a00a404f8515000a03b400880fb00660404379822b1b7e45046de41018022001401481011b56))))) (q (q (q (ReplayFast.packedGroup 6 0x26426a856925ae51346f64099835a382c6f38dfd290e4a1c3f4829d1b91013e011804f09de052c972404f812a3d74178804f030a37247a79084809f3d74a4387ef10520bc427e86671bfa114c18d827d1a2e1e341aa86d2809737546f984d51eba15a496b8df88047012c0518023009e0254055809909a23d940528dc51bf6378c0b88df90eee0d0c6ea8df10cea05f499687db0fc23bd468b932b042237d2052d08701330264052815f0096008c02785231bf6060c6ea8777268a06b46fc87e92092199c5ae87dd10aa069a0c1c4ff0cea060c25b84c71be9060e0f38be700a200ac29180ab020e1f7442a8097251615a48d18df902fa0ff2083c02b008e1f443f490f2814b026401180ab2942008c04c815f009e148c0c18107268a06b43f490490fba215405281a782ee13fc54986670bae4f1c81584b71bfd02960c1804f020e1ddc04c815f009650bc01180470a46061460380a4830b13fc3338f1c820f02640af804b285e013c08380470a462f64052c0a502d20bfa083c0230132057c27f804f0156041ca458adf1bb5041e04c815f0046013c2918095020e06120c1cde10132057c0c1804f008e148c2f690c1014906168e887db1db23b7c17580f28307013c29180991c0a05dc8e887db1db23b7c175802301e6057e23d802309fe028c027802b008e148c048815f030606c46e081851c0a306c0bb91d120925084164820f1f4a1f6c0d581a70d06389c114905d05823b4c3dd828105120d320d8c0ab294106166e0827916ae41220c1c04b014637120afc04b014637140518dd105be008c027802b03064e140af937b09660bac35241838146013c6e0833d0eee1fa43ee88550746060a04cc0a31b92012c011804f0a46026446582eb1be603ce16480f28133013c01585230132025c3ed8ed91dbe0bac088818520a63a420c2c023057203ce15982c3079a13749e886731a2e41d419b867c8133026404a8bf50bda0b5c2094099813237f41608de68133012ca178169004613fc6f98bf50ca642e4333909e8097013c01180a3009603cc81a87e90fba0c1c01581850362199c5ae8dfd057e02620d8c31f012d06160278023206a1fa43ee828d1eca0a5434982b9036d05c67d183ec81e737247b2828d1b85012e079804f0146012c011414f804e09d4182404ba06a1fa43ee92dd1f2611ec3f588630fde22cc42a802b05e20c1c2918091015605c40a78dc317a23c243e69317060a09d41f2804b1b9505c681a87e90fba3e4c15f92dd08f61fac43187ef1166215401582f1060e148c04880ab07962fac78480ef0f9a004c1f28dff009712dc8f68583098a4a2c12e804a829f40d43f487dd23a205a4055830704e103ce02780a3206a1fa43ee80f31c0a0c1c05583431ba103ce15f8313205a48a40be8dd11c3237847d18e0c8147013c01580a3029e381407990351db62fe2079c14f01e637ea0a7c04f24721fa43ee802b0046028c07981b10b9e1ffc0f1884f044a053c5fc93391bf9053e6f88171030a053c1e0929b1bc508960158e0302e22fe40c2814f26a239d20f1d2390fd21f7442a802b109e051c9228f9323a20d740b481711be23d7c27f81e3041e39f20f1c675057213fc3688683092213142b484b3204a1512079c0a3028e008c0278523015603cc0ef81e31c0a37840b881a32091078e0a38095032a00ac91c884f0fd21f740f18dd71c0649143338dfd09a215e48128ff483c748e43f487ff0b9e06c4015817106a6053c1f183db07ae2ab45508f37154503ce33c80228147008c027802b008e148c05187db0fbe3b643e98edf24723c0439d82eb0342078c6f082c50cea03cc2358339074a08920f1c04f01461f6c76c9239206a37ea051c1e30cae028a0f1c0a3009e00ac634814703064fcc7054183804619e41b940a3809e00ac6348023014637e427f92dd061637b20bfc4ff0729028e1b380ab012a03d49e88023809e062c01192390fd21f740bf80a325ba04fa051c0a300ad05fe05180570316013c01192390fd221543ee81b1030605fa0c2c2c102e240b20c1c307285e148c824836d1f2605a40b581fd0572060c2bc85030f2e0d6430681e32041060e1d181b48047008c08b417f8316008c0bf804e8147062c011804f014605fe0158117109e0622051d01f0316008c0278523022e058c52581b5036251b4374904902aa0ae40b4824f0cd607f484f86f88047062c01180a3009e00ac0aa93450fd21f740bf81b50af2126c0ab832100ad05fe8e885ed046d028e2eb871b030a19ac28480a30c1615ec2ba87830482058c05583512142438429840238312013c3bb802303fa0554027817d0056025c3ed8ed9206a04fc85d82eb08ee0fa42c74023804602ac1a14023809e1ddc12c81a1060e50bc0aa804f0a4605fc46582eb004505fe0b18183057205fa12cc04f04b2148c104904884b3013c2918bad0fd21f747c982b9209205a4183942f02c605fe1e482a320ce0962027c18705060a140278cc7197e105c65d817f21f6106e33c8cb682ff105c65d8033009e148c3f487dd0cf232dc0bf91d1198a195c5ac441789fe0e8415e830b19710a1602785231eca331c65c8417050a32ea20bcf65197200c45b68b6909a24e1465b817f07ea3312056c02b18d21f7c3e987db1db2147492780ad1e424922208d1990297052c3ed440b9d1e) (ReplayFast.packedGroup 6 0xe7468b922108f6148c0488eef0fd2205403a8c9081470e74818927b0b02156c2528397283d01d6000839d1a2e488477787eb10c61f4c3f4885503ce184429184ff005e01d46a680a315b647b425b924f0dae1614245835f166901d61ce8267025640c493d855b0b420e5c03a40b3810e00b4308800709fe345c059830b00020e7464e903509ba1fbc414867505e2539c6a5828704ce0c6c095844b206207bc93d40b3805a001c057cf6509a2345c1ce86932792095c056c6b50aee09bc3ab82a8810f00b40008d1d0112021c00082911a3d02260bf8006810f000468c406d8f721f1c69b83ce80ab0f34156814e80971a0c082402d800e13fc2f282c9284e0b0c016878f00963e940cd89750466345c35580552846000469440558156184413c81df15562aa436f86dd153e1174557404b800e345c27f833b05920b0c07984dd064a4f4201bd423000d00b633c8006804719dc23b875c800f001c02c401988ee49ba003c0070272015400c8007048605540c5811702de192401181870e761fa428682e12045008e89a80068033001c00c8307285e058c01b401985a207f40aa8007058e008c0bd85c30c924d143f4850d2045001e09f8019000e07f40aa8291004701540c540198116006402381868033001c05580230032015a011c13f000e07f416a802304721434045804b022e0aec77787e9102e0bc44548187001a00b2025c04b0315008e0c090ed027e022c00381fd01560b5487583bf0046005c15a90f120e2062c77787f10a46024402b81b505760df40368287030d01b641286d91611001e003930b02a9001e168805503ce04fc17883d30a4602ac0b7824304ca450c3f487ed0ffe225c08b818b11523b543248007020650340578627075211343cd914b0fea04cc03380fd020d01962028696806f061c2718037058e038c043405580b20154286806505aa022405685dd25121004059806d0d1241ba059c04700ce0b5429180ab01fa0efc8a48ecf05d602cc3f587d3036a034402b8eed027d01b602a815500b214340569289284e10e4399868301a21df402c9163054a18440a4818f048206d42a8806c825f12dc24640ad80aa016409785e50156066416a850d1ef6087405380170159022602c812f0112061a097c29b00b1041e16882d522923b3c15a82eb078202cc3f487ff1daa045a032c05901560194005c2e71dfe43b401e8fb12536002c202832d1f3d02b617a80fc80cb016402a85e5015643b40cc82e71dfe00f47d8929b045e0104005820305ee0cb40ac90cb004e0e1c032404185aa087401b91350081022689a8088814b13243dc406d896e455c25b802f008e148c3e887e910c201b495f8edd254247b409782f3220d0156a1180590097012ca11813f01ce012ca1794230cc201540fe818d08d60b74111822702c6073c161919480ab198402a80e707a64a5a025c0a5060e02ac09880ad206a1fac3e987e910aa012c0178047014a122c288806c815b508c183839d030d0296183839d2846012c0c380a5096e0342052d0350fd2215401791f5184a123413e868318a6015a04cc0011a39012e0258a750096458c02cc00102d9015607384770891012ea1181b4804706047be8632803300f407740018002008ca118019000202ac0c48187009601540688adf267206d202ac001003206245fb8022809700040c380230032062432a85d1027e40d43f4804b17ee0342025c509267206d425b93588033148c00080ab030e012c08b8019027e0bc446582bf068607f200cc0010046012c08b85dd030e00ac2f2809500321fa43ee919b012e055410b8252803300040c38523004602ac76f82eb0592429c00e913901a22b7c00c404b8002061c0158149031e148c011817318d241243ed87dd03463b6408390351dbe12cc09f82eb0592429c00e88a301a202b400cd05103690006000809900aa012c04a8189049a006410481550822025c0c587db22823b640688349229e3b740d082eb269a067c7ca8021214d006680c804a8003012c80c809900aa062402a815502f2012c000852300aa0c1ca17806700b21fa400c40598fba4744a2681b48003026402a809501560164266914121fe062c10481550256104400091048133015404c914103163d740da804b060e50bc80c815528da045c2eb88d902c606ec0da409980aa012c0b1832700aa02ac0258f5d036a00cc80c81550692058c183942f0a1207aca1385310f060fc47a6405581e2012e025839d013202940a5815f01560fcc1d08055057a0f2c1a18dc282bf00cc0558dd521ee37141a194230796433c6fd414b814a052c68b8df48297029404c814b1a2e37a20a5c0a5073a4b743ed8ed90296376ca1183468297345c052c099073a012c0aa813f00ae0af496e83a10fb6034476c91410681028e1f0930f16be1b3204cc099099a01641ce80ab009e00e404a80ab263102661ce804b006602ac04c8155027e03441ee834902d209c411b40998156013e27f8039045e0b3c07784971f5e101c90a404b89b6013c02594231c19013e0da804b03163d74045914102aa04fc06888e30fd21f740c49199289a0932025c04b0116055402581b51eba062496b84110ad2126c126404b89d6012c275804f09b63762027c61109d602ac02782b9057a0afc04c8f5d0cce2fcc5fa8de70072002c84f83928133)) (q (ReplayFast.packedGroup 6 0x19436f832280b301540c38059213a034202fd20f14560aa41da83b9146628d41e38a3e80b3061c8cd87df0fa6011c0bc885f00aa047404690d120021a1495e4055808e015404a80ff030e05548cd87db107244ec0c585c30c92147c7ad4055956a05b4296840105360b542868a4b045a177c9fd40479eb205b417d8187008e017c0aa919b0fb620e489c818b0996192428f8766808f046406840458ad615b43e4400f8002003a020c16f031100f63c684f502ca0dda016c0011af90046003818901b23312005c2a7052e18d404040079b0e000600380110002140407c4007800200449a9800b005a00040088007063a3382005c1e7005a0004008800b000e02ac022804719e60bc40208d09035a521c3f788291a2e0b540bf843919f20aec229827b007a09f469b84dd0d12179c57140478022514c000404580024d4c008402d802213740038011000200b40238df8805b00b402293450fde20a4008800b000e0bc4032817f1c0501160088007008a49d470c404781d649fa022c4dd002100b60008011000e00b418e94531ca900b600591f509660c1c05580070022000428082d523d20c7461b9337284606dc73086d30d121a4425b8e67065e03ca000c02d000e00046934041a8460042016c011005a00de3338fd50f1a2b649b0402d802213fc0168675006e01040c887970c1613d49414041806e0264008802d09d619d40058007000232848fa82d3000e000426381b71ada1a4c25b8d66806f0264008802d09d619d40058235000e000401b8ca10a46011c13391f5206a04ac25987eb2846131c43180a31ad900de04c8011005a13ac33a800b046a000499c84c7192247d401b94e7057612dc6b04037802219d400084eb098e488477787ef1052002c14382f10636112c07b402d8022508c0168011000e000405580371a8a2e7c5ce86670f1a345c1b184f506ee18bc0ca8fd501ea1ee4036832b06a900de04c802d0022002c0038001015600dc5d38ba91ac6381433383ed290e357c3f587d30f1a345ca418d6106c63bb427a8c9b0c5e0d540ca8297014a01b201bc0011a52002c178802d0022001c00094870fde20a413d806504fa00dc65086731a2e4c141aa944b09ba1a2433e8ec504e60ac201bc2f10016521c3f7882904f609f401680110156199c9e38fd5006e03d201ecae701c62c5a01bc35526c100b60bf801180b2001c2b98188801701540168007000202ac00581d903f6004428482cf006e010401e86950da90106167868f225100f618482cf0f261e0c99e871d1e86236445c8530806f08bc1678509002207ec3cb834b006e19a4022400b815600f400581fc807b0b8c77f803d01560f4c02080e701dd010677f80ab06323bfc070804080ab0fe401640459e86174c7a192af016100de347949e805b00b4a11802d000e0ffc2b78060805b015c01680011a3500b6016933727a2001c01b8e8f0a423a0c07480e51c9a33a4205802f0fd6218c26e8d171d0e0e6456d936b245900de01b8045063a3912022c037008a148c33382f100aa03a47238e4f19ae00bc81a87e90fd6137426388550fa6218c724924f15b647b425b812b0d42160429b85b704fa15a416d86b880ab199c7ea40458cce03947dc4037a6a637bc6f38de3290e1fa442a8be117ba32e40178d171bd242042f884b705d900b617080eb000e2c3c6f64007800e00b4a298007005a140468b8673006e4d4c02a90350fd61f4ca11933709ba011416a91e908720c2ca4186890efa049409582671d12493c7424055808a001ca118cc6806f00dc6fd80458a4601140d68055016a1fb444b85c30c92189c3cc88110fd2223407e8007011205ec0bf8df0811319cc32481ff089612f43da405581fa2f94003802d00aa039402286490a020bac0448df102f602445bf82d51a2e3b3c159920d0da608cc1e0876321f64ae43b6878702ea1c743f4858119960a844468246812301142e18523012207949a286e70fe20df400380fd005a4cdc6f940fd800e05fc0038673008a06b417886490c22079c01680ab01fa2bc469b8b2d05aa2cc418b8b1881fb001c33985c3008a192429181ad22861fb444b86270f320cfc2c0861103ce00b405580e305aa18845758317062a2bdc1958ae081c711148a2830480cb0a1c13d4055a7a2001a022c02d008a0c740034045808a001c01693d101d63752022c055000e038c016850105aa47a421c86d30d221a2403287e910aa0112032c2f1000e00b42808edd206a2dd41978cde808b001c0718d17008901561788dc100ca435c3f48855060e001ca1184dd01c600b428085e501560b548f484390da603cc022ccb70d121a0c0168007266e015426e80fd1c8e099c339877d008903f602a8007005e04bc09085691c9249ec095826681e71404292810f095616441a74065860e001ca11802d266e015426e80e30a0217940558e4f1cc6338c8fa84b71cd2149408784ab05aa417c2c886d30ec2178a02ac02d059a08bc1588065045e001c01685011f420b3401e82d901560ad40ac805480cb001c01685011f420b6405585e5033208bc16680651fbd038e0169353000d00b6000802d006e34a2059c52709fe134c1b0825a80eb1374813869520dd00b6003817f005a000403a8d1c810f13743e88861249e04ac0514075810e170c016800709fe02cc18584dd0002) (q (ReplayFast.packedGroup 6 0x20618e800e80ff01fc0bf800e80ff003c16a807f046202042648305088e19cc3db408185aa0acc766800f290619cc20187b680ff14047d2407385aa00a40264053801e4cdc0494047896e02d2014c14d001d005638b870a8007002c0fe8187001e020c0c3800b03fa000c014800f0a5e17740eb864300a617fc53583c906060c046078167002a08ea014c16d001607f40c380030bda004401480310ad209348cc87e11dea0fdc0c54003801607f400193710021000e0b681e90052061c0188569008e090c00180730bed000e0f3888b11221ff43f2800280e719240c5404783d2011c0da8187006215a482e86830016086c0fe4047830e003c567852f02c6011a02cd2cb07ed00a60c3944d00e605b40c3800b03fa00a402c8031289a06d42b4868d293d00a6007805305f2312a005c1870016020482b802880e32ad403f4029801e035c03880310ad202240148177057e15e40da8bc9206501ce1178039001e014c03980308103003c00580570072014c018944d045e01ce16780f8808f4554050400b830e292c0078c3b00163d740da81d502d9002e0c48187006215a400780d7008e0334012816d0eb202040b680310ad2003c06b802502f6002a023c18700e6011c0b640738102079c243850d0081011e0c38011006215a499687e11dea0fdc00780d7004a011c03981b5001740cc341818b001e292c0b1800a80e7003c01d8acf09b2058c0a8818a808f05dc0bd81d8804b0f4c1ae82bb0049010600781b50082179461d8046808301040da85e500ca05b48e887e11dea01cc07ec5e5031604f42b48031007d01ce29780628083179402081b501fa061c00780310ad201cc081813d11221f948e8816c8207179407e8187001e06d403980310ad20104525816302da062c82e86830017002c98240fd836a03ee03385e5008e003a07cc703004d03de047809711d64312000c001071503ce0008d0a81df00040de40eb800206e2074c001037d039e0008d8881cb00046bb40e3800235e2070c0011afd03660008bbe81ab00045e040b980022f0a05ac0011b0502c60008cb0815700046d040a7800232aa052c0011af502760008d9481330004647409380023602046c0011b6501e60008cb280bf00046cb404d80023292018c089009a00c400780d70116067c00780d701160134044803126ee0652018d371009a022400780d70116065c046804d02d2022426d805f00f2003c06b808b0366024c03d806700220f241b487e11dea1f8c40d82bd006206cc00780d701160704a76805305a6483c1c18219056a070c114801725be1db404c8683066a091204cc2d30d9d024e165819680f3003c06b8079028604ec02680890116065c007943b0222058c70f4079801e035c0458089009a065c03c82d30792024c15a84e3274d024e00782d32736154a03cc2d3009a017c046800f01ae022c0448079057a16c402b407980be1a0c00780d7011601340b490d10966022402981971496058c1e485b1241e086415a8057211e08a400b811480bf02240b6404d811205b403380790022003c06b8081011a01340fe82bf0066022c11b809d0fc23bd4525815502c6114c049805f25be02640c5405f811a003c06b808b009a08dc0fe82bf010201e4033801102aa114c02f809302c6063c5258033013a1f8477a88110fc620a43ed805108f6023c3b8876f0132062c3249121027a3f1c36083b30ad606bc0d4827e8133035c8a0800b0cbe0d54130409389c6058c00780d7011605545258033013a1f8477a847b0eda4b7c0c5914101a2146c04986c50d962ae455b84891579024e007852f013a1f8c41487db011e0e9c10385c10bb21fcc7a6837f0765024605e8a0a80bf415c02b404d801e035c045805f04120134046800f05a6045c088928723b202e450582bd00ad017e026879702ae469c106840e809b0234044800f01ae022c033814700be0204026809100221e5c8d38163081d02460aa81450fb61f843fe88111dea062c1698345034a192496f83c1097e07fa026c081011a019c04880110f1e003c16985c901ae022c044814700be014c0a287db0ffa197c13082bd00ae00e4117804c812317449c6408d801e035c09f40899876003a040c4db036901b60f6864903910196104816c80c30afc014405f82aa05b402cc16b022d000e10980030062042c88b807680ab035c2f281e7007d012e08c80fa807f011c0da8187008e012c0aa9087027e2de401f816d23361f8477a817900ae0af407f8013050e440402f856905a60fdc0fe819f0316114c5088a09255a076c198400980121f7a025cb7d0369011e0238055030e055402581630a0e015a025c0d102da12dc23d808f00a205e48cd936921a21f6c3ef856b0ada217c3e9924f025a063c7d3851b257a0dd43f985190d46171c309404782aa0154023818700961f6c3e788532336016477680d080b3061c017811d08b20092025c055008e061c02c813f009603fc030806503fa0aec0688287096e11548b44065850e217c23d82d101a2045c25b92bd0a36019477640618a1a114c1ca81fc8097217c0308287046a017c15d81fd0432012c04f84b70092120c082404b8a1a452405382d101a20ad41a584b70092012c19440658fa21f5c04985c9083220a406a828a80c30a1c15c82d305aa07f404f8453096e4af477687d71052) (ReplayFast.packedGroup 6 0x168c2978611022603a40758435085e10ac0a38b2d168a2ce409180b70c62009a021c047039a1994836852f002600542d28597005e079c30880431666017401c8b4280bb2a6c089842b01d2202442691b907a6534459b83d507ce2cfc1558b2680870734332906d0a5e004c2cb80531f12010a029c3850722223a021c013002a1694332947f0c22079c0ee889d100a011c0e6906d0a5e4a040678597005e3e5c02980e9086a10bc2158b2f168e2cec05b8631021a009e1568027040e124c0214053802600542d2866528fe18440f381dd114a3ca444e8805039a41b42979281019e0dec08980ef152e051c1ad83d307de0672023c1cd0cca41b400980150b4a165c2d193b1005e3e5c0f3861105d610cc85a805d1f12011c1b8811300a61d4c54d8a9703ba2294794845b06222a72029c433119e23444508f2903ba2a5422d83111531011e2198047100e202c40488c91042229442681dd00c6014c98d826315362d0c5a4830d051d018e46482a9073e1d4c5a1845b06222d3a029cb1504962a1a023c43301d100560098597039a1994836852f002a011c318803924dd011e98580130b56165c094802f039a1994836852f20c64b9c3cf888f1e9a0e1423a861f0f0e1c7486f86b106d5005600980150c6219942df81cd20da14bc27b846524dd005633285bf028204a40e6906d0a5e418c973879f232a444413582771e9a1aea009d13b002a07343329171008e41b431e87a30a5e44442de8475216a0174214801d002618ec2ec85db09e2410c7a6805329fa0a7a029c6b10d0215643dc4015808e0734332863d0a5e18ec2ec802f1f2e00547c3915d20621ac435987b921be156200ac0470cca0734297863b0bb245c48ae903109ae00548228e64808f0734332863d0f4614bc83684f680630734332906d0a5e03749889281006251f422380470c7900c606e8665039a41b4919852f0d5900be0e6866520da14bc042802f01ba0104940804725ce00c2023c5ab0a8d00c606e81cd24664652017c047005e0214018855b07de15fa01cc4650071011e0e6866520da00bc042870d0e6a1ce42cb85a30f721afc1498f88807311d44474031805e02142d18fee805f126c01781cd0cca41b45cd805b1e12387c05b8038805f292c0e6866500a645643cf802f261604d2017c1cd0cca41b48c680db018a06d493580530a5e13c497380850b2e16547cb8187216a4a1c18084f71c3e4a6c167803103fa3e241e0825f053e49f41ab876d005e05b415f813e805f00bc1fd884310821f8c8168047013d014e297805300c6020a042c1cd0cca14bc31d85db23d6020e1728134810305b41e8818880ff170c03bcafd284d007e00f807700f2412c8b180b280ef295430880ae803f14a400f40758cea3f42037c4ff164a153401080f480db008404c40418ce62afc29484dd204d005e3228029002e010433c804d809a149429480b4809b14a4292850f00da14a4026406d805a0084079930b09ba01b403780751fae0ae413e8a5080df01240009099010d01b626e80af261600840798049005602340be83f9012e01b4055404d89d60132036c2870fb61f7c42f87d31f66028a020c0170a5200a407380170a521924071403f8042019c07a8fd480730e1c1c28faa806307dc1294017808200a400b800b0062394c08d40318bca00a400b800f0062071c03b8002806300a400b806d0bca003c29684ed0c8a19247af8031059e08bc784929b018202fc8388ae9024e009c01c803e80633d7c2e1806f00fe061c018856909b606d41ca81fd02fa4cb481987e10d063bd483586cc80ff179403bc067007d005e00b8073801605b2023c4b70092216443290391f7a128200bc0410116061c007852d005213b402380ed02360c2c035801700ed011e00780470a5a0342023c041008e04fa035c4d722021a4c05686be808f4c2c020808b030e023c007864503fa0afc7c987db0a32011c0fe82bf1f261f7c3e987e3105205f402480950bca06740358057059e0244784406b80560a1c1bc806b089604ac11080bb044d011e04780410116061c15f8f930fb614643ef87d30fc620a4024802b001e13b432281c5008e0c2c02b82871e960de2023c4f5001e07140be852d0052191405e83eb20e2058410a926e8083003c2968029018e0f64324820a805314bc293800e802f42740e1400b8052005c1e9802118760b547ac920f0d3e01040f3813f008e002c1774047802e0f4c010850d0a5e0eec11682068017015c229800b03ce0f4c14382bb022e062c0d28047160a2b9ca398d2b0551011e0428205261a2b72020c02102aa033c17e40298052458c0108fa9008100a60108f5900423ea43984017a2c600a42868021002e011c0fe8529040e178406982ee808f1c54389870f05d20a6402340538a5e0e9a00bc0290e221c2438a870f00420f1429481fd05d248bc00b834a805300a4029937103f9014e010802901a6064c8fc830e805300a40fe804780424794020c50d031201040aa40298042034c294850d27950086007945300e600b4007850100fe0b4402982d5036e1a44344830b00420294143802905760382014ca2b017247a42808b5b065e100429f8047160d008616a800f0a020c2c0db869100fe0cec168808123d200a45a990f11ff20acc0108017229241c413480a90712056c3db85410801)))) (q (q (ReplayFast.packedGroup 6 0x36001815480134dc402780090a121e3400680110ce210f443587af0f8e11d4838801b0786008c01a805b006219f2008c0110cd20082008c00d0f1a002428486cd0d2a1a24866801500920944008802304a900560fe839b0f61004601280490096094400a8033086e10ec15b801d00710026334878d009e142421e87af0012003400d40098f1a002c01b84b30a1213d41bb85930c1601f415c86830d2a05a4008816d0f9640b4004807a80431e343d7886b087a002c284800d0f8e006c38a85d5004e0084305821f00a60652022c0050052280c0228a108077019c01d403180ce00c2008c4e30021016e1ef8010801f0f7c00740598bca019202ac5e50411014e38783ce808f079c1044035806a5042017c02f27a101160238044803f007c644404f89fa013600f88b6800303f4000400f801e01aa025c00f04090126007873c808f52ec0004045801e3eb2021c11f000101065aa8000807f44ec000403d9da2000201dc00f01fd00e60618000806f003c09f403586020002019c00f08f100c600782a8805f0374000402d83960002013c0bb0001008e2968000804302f4000401f8a52000200ace1f0001003e00080c7001e00bc0aa400f8046003c0ae8000801f000401781b5060e50bc00f80230a5a0084007802d0fb6009c3fe810902d60bec1648055002a0d440e8402d8042003c9228116804f00040178027004614b4007802d00aa07ac080402d800200843ed87fd02d600c2011c001005e0084183942f004605ac016801f036a0f6492287db0ffa00c69ef8344805b00bc018802d004e0c1ca1783f4806300040178054802f286400b8a02803f000489d8001003e0464000801f041600042b780550135007e00f800080430004018802101be3f9a018c021005f000406f865d0002037c294800f05f63b9c064801d00b6302415b4021804205b2011c001001e012a00dc1530f4900660158058801f04dc0008307001e50bc00c80270036157c00780190061006e000800f003244ec01740198002001406d81c50032008c838801a80630004017c20b00aa00b600081190135009e000811900e100867ac8000802f07e4508400f8a9e0002006c3ef0001001e0008005183a4adc4224001801e508c00b80070062039c0178035004203cc047800100ce170c00780d901aa024c016847b0066147c27580e30c9205e439491d100b21f8c3ed87e1009e20a440d87fd0fe6173440880a50d820af4022800d0fea0394013834301c100d601080f3001e13fc00080e70b8600bc341809309d6038c32487290eda1b32018c00f01e20002017c00f09f6134499a8017007600040034017a672005c01b800e802f024c00b802f004203cc007866f007a4a0a017c011001e199c01f4017801e137c01080f309fa19b401e85448003003c27f88b7004200bc2e1803109ba005c27f80f3002200ac2928001270a00e401a809c8073170c0158adf00be00d60bc80768003004401080f3005e170c01884ff007241bc3698695006a1e3c0004035807241bc3418525005600d47c940398b86149426e801705723e4c3f08ef50072164c3b685f902fa0b4c070403980561a0c01ac0930fbe215c09780b48063137400b80f300221a4c12b85690062164c837876d057208f42fa40318d26137427f854900ea03d435f833320a1005e3228017204d00be0739423001d00360d29115068a3cb40ff800d084e17ac124402788a63f1c1d9820103521072012c385077219f200fc0df0cb900460128cb70006007c0128cb700064d040088025196e000c01780a6804b061c3de801107f2029a008c187003e106c0178025197e009c008801f284601e401a84ff0c9201b40bc807e805f153c00f4027a746007a012d087003f508c26e93f90ce614a4037806d003e013465f803d016100562e082b1056600741e08c6701950016a118005001d004e27387df10ae1f6c42f802b009204bc84e903903ea4ffa002c0130082001400a82b9002600bc7cb942f04560ffc143822b23d207ec89d910103e629440da4005800a010400940058ad2005415c801307020e340178f97285e0c1c154838f04560ffc14383ef287647a456281d3000a07f40fd823f295e1f8c3f088291dea0c6c51485fa802b50e4009c0270c22079c29781cd1f2e1994836802f0062004c2cb93b1002a16942d1803900861d4c46788a103ba2c0453f8afb119a22d494080cf02524c2c0f081fd030e00940348aeb15c251cc447838508ea187c93787350d9618c420440438c2214bc0e68f970cca41b401780310026165c9d88595002a16942d180270072079c58181dd114a3ca40298f8928fe2be433e82a9076a2bcc93787b90c62010c0fe83e7082a2bb2021c3d3081a115c2138af48073079c1cf803903ba227c46480431506014c1d683a91f120aa45884043875e44fc8e6874f07620eac540872114ee29ec53e8365150900e653f83b11605009e0e6866520da14bc00980150b4a165c0f38611004e0e7c1b7837101d2202c45281dd00721194447403980722d0c1d88a9480730ea41d58a9a804f011c0e6866520da14bc0098595002a169494080cf0b2e168c9d88031005e3e5c0f3861100861d4c46288cf11a220144508f2903ba00e40138a8d152a10ac8dc845b004a2a241558e1f15220f841ea8a8e804b009403040278b2e) (ReplayFast.packedGroup 3 0x15c13e8695059e0abc9bc4001803601540da91d10fc23bd400081548007000c02d81548023007c00a800303ce0044005803a8023007c00580170052004200bc01f001605b4004801f0312007c00a800b002e000c0f3919b0fc23bd400040178012007c00a81e7008e01640ec40118012005400f8003006e114c0f3844b0082197c00e8081032e005c1368011076e28245068f1f143900760048006802b00540178073002a006c22580138012016c0158037012a023c002930b0cee094c83a875d012e00b401e87e51f82003c0c581b500a20df400980d0801f2df4007401b8012062200ac01f02a9004602183bd04d9)) (q (ReplayFast.packedGroup 2 0x28440008041000a0114501846904d9000e000800502a9000600d800b00060004880856902da062c00c81550002135c3498b7d0006006c009800f0d6a1afc23a86a900610006005816d001200440008003006e00ac047800b0036062c0da930b002611ec0fe825308ea0afc04b87e30fb620a489083790766) (q (ReplayFast.packedGroup 1 0x2400880950002001401d80070102065c005865f143200ac01b803f000607c40c4811701a2172414e80fb0a36209c0da80f716fa0de402b400b8022) (ReplayFast.packedGroup 0 0x3009a0002001c4ff000301cc0008005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31937 : (runProg 6 (evenMask 217) (s31937,get4 s31937 0) p31937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3954 := (m.poolC true [50] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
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
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h8 h10 h38 h54 h55 h74 h85 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u119 := (R u55 Z2806 55)
  have u120 := (R u128 (R u118 (R u116 Z2896 116) 118) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s31937 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3446,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z803 u8 8),(R Z4728 u124 124),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1529,(R (R Z6204 u10 10) u74 74),Z1529,Z1529⟩,⟨Z2368,(R (R Z7240 u10 10) u74 74),Z2368,Z2368⟩⟩,⟨⟨Z186,Z3713,Z186,Z186⟩,⟨Z992,Z4931,Z992,Z992⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6584,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2537 u117 117),Z7523,(R Z2537 u117 117),(R Z2537 u117 117)⟩⟩,⟨⟨Z406,(R Z4016 u8 8),Z406,Z406⟩,⟨(R u85 Z1186 85),(R Z5294 u120 120),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1935 101),Z6848,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z2925 57)⟩,⟨⟨Z699,(R Z4360 u124 124),Z699,Z699⟩,⟨(R u91 Z1378 91),Z5985,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2170,(R (R Z7043 u10 10) u74 74),Z2170,Z2170⟩,(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3510,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z826,(R Z4767 u8 8),Z826,Z826⟩,⟨Z1548,Z6303,Z1548,Z1548⟩,⟨Z2401,Z7310,Z2401,Z2401⟩⟩,⟨⟨(R Z294 u69 69),Z3762,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u116 Z1031 116),Z5060,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1787,Z6725,Z1787,Z1787⟩,⟨Z2594,Z7661,Z2594,Z2594⟩⟩,⟨⟨(R u91 Z548 91),Z4104,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1226 u8 8),Z5479,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u37 Z1973 37),(R (R Z6907 u10 10) u74 74),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2947 57)⟩,⟨⟨Z724,Z4452,Z724,Z724⟩,⟨(R u27 Z1395 27),Z6046,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2222,Z7085,Z2222,Z2222⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3602,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z898,(R Z4812 u8 8),Z898,Z898⟩,⟨(R u91 Z1591 91),Z6364,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2433,Z7372,Z2433,Z2433⟩⟩,⟨⟨Z346,Z3841,Z346,Z346⟩,⟨Z1112,Z5100,Z1112,Z1112⟩,⟨(R u108 Z1846 108),(R (R Z6755 u10 10) u74 74),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u55 (R u37 Z2712 37) 55)⟩,⟨⟨(R u108 Z610 108),Z4172,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1252 u120 120),(R Z5713 u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2046,Z6936,Z2046,Z2046⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z750,Z4548,Z750,Z750⟩,⟨Z1447,(R (R Z6103 u10 10) u74 74),Z1447,Z1447⟩,⟨Z2276,(R (R Z7173 u10 10) u74 74),Z2276,Z2276⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z936,(R Z4874 u8 8),Z936,Z936⟩,⟨Z1640,Z6496,Z1640,Z1640⟩,⟨(R u108 Z2468 108),Z7447,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z390,Z3880,Z390,Z390⟩,⟨(R u118 Z1137 118),Z5201,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u116 Z1863 116),Z6787,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u55 Z2815 55)⟩,⟨⟨(R Z666 u69 69),Z4264,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1344,Z5954,Z1344,Z1344⟩,⟨(R u121 Z2102 121),Z6983,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3137 121)⟩,⟨⟨Z773,(R Z4640 u124 124),Z773,Z773⟩,⟨Z1508,(R (R Z6180 u10 10) u74 74),Z1508,Z1508⟩,⟨(R u101 Z2322 101),(R (R Z7197 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3465,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z809,(R Z4752 u8 8),Z809,Z809⟩,⟨Z1534,(R (R Z6213 u10 10) u74 74),Z1534,Z1534⟩,⟨Z2378,(R (R Z7249 u10 10) u74 74),Z2378,Z2378⟩⟩,⟨⟨Z191,Z3724,Z191,Z191⟩,⟨Z1003,Z4959,Z1003,Z1003⟩,⟨Z1726,Z6610,Z1726,Z1726⟩,⟨(R u118 (R u116 Z2568 116) 118),Z7534,(R u118 (R u116 Z2568 116) 118),(R u118 (R u116 Z2568 116) 118)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4032 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1202,Z5326,Z1202,Z1202⟩,⟨(R u118 (R u101 Z1939 101) 118),Z6869,(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,(R u121 Z2931 121)⟩,⟨⟨Z706,Z4384,Z706,Z706⟩,⟨(R u91 Z1382 91),Z5994,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2193 u44 44),(R (R Z7048 u10 10) u74 74),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨Z35,Z3550,Z35,Z35⟩,⟨Z830,(R Z4782 u8 8),Z830,Z830⟩,⟨(R u27 Z1558 27),Z6311,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2407,Z7333,Z2407,Z2407⟩⟩,⟨⟨(R Z298 u69 69),Z3776,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1036,Z5068,Z1036,Z1036⟩,⟨Z1812,Z6733,Z1812,Z1812⟩,⟨(R u116 Z2630 116),Z7691,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z560,Z4120,Z560,Z560⟩,⟨Z1230,Z5492,Z1230,Z1230⟩,⟨(R u101 Z1988 101),(R (R Z6912 u10 10) u74 74),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z731,Z4468,Z731,Z731⟩,⟨(R u27 Z1400 27),Z6060,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2256 108),Z7108,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z908,(R (R Z4834 u8 8) u120 120),Z908,Z908⟩,⟨(R u91 Z1598 91),Z6379,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2439,Z7402,Z2439,Z2439⟩⟩,⟨⟨(R Z350 u69 69),Z3860,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5126,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1851,Z6764,Z1851,Z1851⟩,(R u118 Z2798 118)⟩,⟨⟨Z621,Z4188,Z621,Z621⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5771 u124 124),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2060 u120 120),Z6947,(R Z2060 u120 120),(R Z2060 u120 120)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z755,Z4572,Z755,Z755⟩,⟨(R u85 Z1481 85),Z6122,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u37 Z2285 37),(R (R Z7178 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3341⟩⟩,⟨⟨⟨Z161,Z3656,Z161,Z161⟩,⟨(R u91 Z964 91),(R (R Z4890 u8 8) u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u128 Z1645 128),Z6534,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u128 (R u108 Z2473 108) 128),Z7456,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩⟩,⟨⟨Z394,(R Z3976 u8 8),Z394,Z394⟩,⟨(R u118 Z1141 118),Z5214,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u37 Z1885 37),Z6800,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u55 Z2824 55)⟩,⟨⟨Z671,Z4280,Z671,Z671⟩,⟨(R Z1357 u74 74),(R (R Z5962 u10 10) u74 74),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2117,Z6996,Z2117,Z2117⟩,(R u121 Z3150 121)⟩,⟨⟨Z778,(R Z4657 u120 120),Z778,Z778⟩,⟨Z1512,(R (R Z6188 u10 10) u74 74),Z1512,Z1512⟩,⟨Z2333,(R (R Z7206 u10 10) u74 74),Z2333,Z2333⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3472,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z814,(R Z4757 u8 8),Z814,Z814⟩,⟨Z1538,Z6249,Z1538,Z1538⟩,⟨Z2382,(R (R Z7259 u10 10) u74 74),Z2382,Z2382⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3749,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1018,Z4995,Z1018,Z1018⟩,⟨(R Z1737 u38 38),(R (R Z6714 u10 10) u74 74),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u118 (R u116 Z2578 116) 118),Z7633,(R u118 (R u116 Z2578 116) 118),(R u118 (R u116 Z2578 116) 118)⟩⟩,⟨⟨(R u27 Z515 27),(R Z4048 u8 8),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1210,(R Z5370 u124 124),Z1210,Z1210⟩,⟨(R u37 Z1959 37),Z6891,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2939 121)⟩,⟨⟨Z713,(R Z4412 u124 124),Z713,Z713⟩,⟨(R u91 Z1387 91),Z6005,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2198 108),Z7068,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3570,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4799 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1566 27),Z6318,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2420,Z7347,Z2420,Z2420⟩⟩,⟨⟨(R Z322 u8 8),Z3823,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5088,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨Z1817,Z6742,Z1817,Z1817⟩,⟨(R u116 Z2683 116),Z7742,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4136,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1238,(R Z5568 u120 120),Z1238,Z1238⟩,⟨(R Z2009 u119 119),Z6922,(R Z2009 u119 119),(R Z2009 u119 119)⟩,(R u57 Z2956 57)⟩,⟨⟨Z739,(R Z4504 u124 124),Z739,Z739⟩,⟨(R u27 Z1404 27),Z6064,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2264 108),Z7113,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨Z113,Z3620,Z113,Z113⟩,⟨Z924,(R Z4842 u8 8),Z924,Z924⟩,⟨Z1618,Z6460,Z1618,Z1618⟩,⟨(R (R Z2460 u44 44) u64 64),Z7424,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨Z382,Z3864,Z382,Z382⟩,⟨(R u85 Z1129 85),(R Z5153 u120 120),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u108 Z1855 108),Z6770,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R (R u118 (R Z2802 u117 117) 118) u120 120)⟩,⟨⟨Z643,Z4220,Z643,Z643⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5849 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2064,Z6953,Z2064,Z2064⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z761,Z4588,Z761,Z761⟩,⟨Z1496,(R (R Z6169 u10 10) u74 74),Z1496,Z1496⟩,⟨(R u101 Z2304 101),(R (R Z7183 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3352⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3670,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z973 91),(R (R Z4899 u8 8) u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1649,Z6545,Z1649,Z1649⟩,⟨(R u128 Z2477 128),Z7503,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z398,(R Z3988 u8 8),Z398,Z398⟩,⟨(R u55 Z1158 55),Z5228,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u101 Z1891 101),Z6821,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u55 Z2831 55)⟩,⟨⟨Z679,Z4308,Z679,Z679⟩,⟨(R u27 Z1365 27),Z5969,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2141 u10 10) u44 44),Z7010,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,Z3177⟩,⟨⟨Z784,(R Z4696 u120 120),Z784,Z784⟩,⟨Z1518,(R (R Z6192 u10 10) u74 74),Z1518,Z1518⟩,⟨Z2345,(R (R Z7227 u10 10) u74 74),Z2345,Z2345⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z819,(R Z4761 u8 8),Z819,Z819⟩,⟨Z1544,Z6269,Z1544,Z1544⟩,⟨Z2389,(R (R Z7278 u10 10) u74 74),Z2389,Z2389⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3756,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1027,(R Z5038 u120 120),Z1027,Z1027⟩,⟨Z1761,Z6719,Z1761,Z1761⟩,⟨(R u116 Z2582 116),Z7647,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u27 Z528 27),Z4072,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1219,Z5424,Z1219,Z1219⟩,⟨(R u37 Z1969 37),(R (R Z6902 u10 10) u74 74),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z720 u74 74),Z4428,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1391 91),(R (R Z6036 u10 10) u74 74),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2205 108),Z7076,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3578,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z887,(R Z4806 u8 8),Z887,Z887⟩,⟨(R u91 Z1584 91),Z6332,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2429,Z7362,Z2429,Z2429⟩⟩,⟨⟨Z334,Z3833,Z334,Z334⟩,⟨Z1095,Z5093,Z1095,Z1095⟩,⟨Z1825,(R (R Z6750 u10 10) u74 74),Z1825,Z1825⟩,⟨(R (R u116 Z2696 116) u120 120),Z7771,(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R u108 Z598 108),Z4152,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1248,Z5656,Z1248,Z1248⟩,⟨(R (R Z2033 u8 8) u38 38),Z6927,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2980 121)⟩,⟨⟨Z746,Z4524,Z746,Z746⟩,⟨(R u91 Z1425 91),Z6080,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R u108 Z2272 108) u124 124),Z7131,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z932,(R (R Z4855 u8 8) u120 120),Z932,Z932⟩,⟨(R Z1630 u64 64),Z6472,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u128 Z2464 128),Z7434,(R u128 Z2464 128),(R u128 Z2464 128)⟩⟩,⟨⟨Z386,Z3874,Z386,Z386⟩,⟨Z1133,Z5177,Z1133,Z1133⟩,⟨(R u108 Z1859 108),Z6781,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u55 Z2808 55)⟩,⟨⟨Z650,(R Z4244 u124 124),Z650,Z650⟩,⟨Z1318,Z5898,Z1318,Z1318⟩,⟨(R u57 Z2080 57),Z6974,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u57 Z3112 57)⟩,⟨⟨Z768,(R Z4612 u124 124),Z768,Z768⟩,⟨Z1504,(R (R Z6176 u10 10) u74 74),Z1504,Z1504⟩,⟨(R u101 Z2313 101),(R (R Z7192 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3359⟩⟩,⟨⟨⟨Z178,Z3694,Z178,Z178⟩,⟨(R u91 Z982 91),Z4922,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1653,Z6570,Z1653,Z1653⟩,⟨(R u128 Z2481 128),Z7512,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z402,(R Z4000 u8 8),Z402,Z402⟩,⟨(R u85 Z1176 85),(R Z5265 u124 124),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),Z6833,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,(R u57 Z2918 57)⟩,⟨⟨Z686,Z4324,Z686,Z686⟩,⟨(R u27 Z1371 27),Z5974,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2154 108),(R (R Z7038 u10 10) u74 74),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R (R Z3182 u54 54) u64 64)⟩,⟨⟨Z796,(R (R Z4712 u120 120) u124 124),Z796,Z796⟩,⟨Z1524,(R (R Z6198 u10 10) u74 74),Z1524,Z1524⟩,⟨(R Z2353 u38 38),(R (R Z7232 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z805,(R Z4733 u8 8),Z805,Z805⟩,⟨Z1530,(R (R Z6209 u10 10) u74 74),Z1530,Z1530⟩,⟨Z2371,(R (R Z7242 u10 10) u74 74),Z2371,Z2371⟩⟩,⟨⟨Z188,Z3716,Z188,Z188⟩,⟨Z995,(R Z4934 u124 124),Z995,Z995⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6605,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2541,Z7525,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z417 1),(R Z4020 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1188 85),(R Z5295 u124 124),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1936 101),Z6850,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 Z2928 57)⟩,⟨⟨Z700,Z4364,Z700,Z700⟩,⟨(R u91 Z1379 91),Z5990,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2181,(R (R Z7044 u10 10) u74 74),Z2181,Z2181⟩,(R u118 Z3192 118)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3512,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z827,(R Z4768 u8 8),Z827,Z827⟩,⟨Z1549,Z6305,Z1549,Z1549⟩,⟨Z2403,Z7311,Z2403,Z2403⟩⟩,⟨⟨(R Z295 u69 69),Z3763,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u116 Z1033 116),Z5062,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1788,Z6726,Z1788,Z1788⟩,⟨(R u55 Z2606 55),Z7662,(R u55 Z2606 55),(R u55 Z2606 55)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4108 u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1227 u8 8),Z5481,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u55 (R u37 Z1974 37) 55),(R (R Z6908 u10 10) u74 74),(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,(R u57 Z2948 57)⟩,⟨⟨Z726,(R Z4456 u120 120),Z726,Z726⟩,⟨(R u27 Z1397 27),Z6054,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2251 108),Z7086,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3603,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z904,(R (R Z4822 u8 8) u120 120),Z904,Z904⟩,⟨(R u91 Z1592 91),Z6369,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2434,Z7383,Z2434,Z2434⟩⟩,⟨⟨(R Z347 u69 69),Z3854,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1122 85),Z5102,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u116 Z1847 116),(R (R Z6756 u10 10) u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u55 (R u37 Z2714 37) 55)⟩,⟨⟨(R u108 Z611 108),(R Z4176 u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1253 u120 120),(R Z5735 u124 124),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2055,Z6938,Z2055,Z2055⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z751,Z4556,Z751,Z751⟩,⟨(R Z1469 u21 21),(R (R Z6104 u10 10) u74 74),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2278 37),(R (R Z7174 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z941 27),(R (R Z4879 u8 8) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1641 128),Z6509,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2470,Z7448,Z2470,Z2470⟩⟩,⟨⟨Z391,Z3881,Z391,Z391⟩,⟨Z1138,Z5208,Z1138,Z1138⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6788,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u55 Z2817 55)⟩,⟨⟨(R Z668 u69 69),Z4268,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1354 u74 74),Z5956,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u121 Z2106 121),Z6986,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3138 121)⟩,⟨⟨Z774,Z4644,Z774,Z774⟩,⟨Z1509,(R (R Z6185 u10 10) u74 74),Z1509,Z1509⟩,⟨Z2325,(R (R Z7203 u10 10) u74 74),Z2325,Z2325⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3467,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z810,(R Z4753 u8 8),Z810,Z810⟩,⟨Z1535,Z6233,Z1535,Z1535⟩,⟨Z2379,(R (R Z7251 u10 10) u74 74),Z2379,Z2379⟩⟩,⟨⟨Z192,Z3742,Z192,Z192⟩,⟨Z1006,(R Z4962 u120 120),Z1006,Z1006⟩,⟨(R Z1734 u38 38),Z6612,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2570 116),Z7540,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4036 u8 8) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1205,Z5340,Z1205,Z1205⟩,⟨(R u101 Z1940 101),(R (R Z6884 u10 10) u74 74),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z707,Z4388,Z707,Z707⟩,⟨(R u91 Z1383 91),Z5996,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2194 u44 44),Z7054,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z852 u21 21),(R Z4784 u8 8),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1559 27),Z6312,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2412,Z7334,Z2412,Z2412⟩⟩,⟨⟨Z300,Z3780,Z300,Z300⟩,⟨(R u85 Z1070 85),(R Z5069 u120 120),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1813,Z6734,Z1813,Z1813⟩,⟨(R Z2646 u119 119),Z7699,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨Z565,Z4124,Z565,Z565⟩,⟨Z1232,Z5493,Z1232,Z1232⟩,⟨(R u101 Z1995 101),Z6917,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z732,Z4472,Z732,Z732⟩,⟨(R u27 Z1401 27),Z6061,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2258 108),Z7109,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3616,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z911,(R Z4836 u8 8),Z911,Z911⟩,⟨Z1606,Z6381,Z1606,Z1606⟩,⟨Z2444,Z7403,Z2444,Z2444⟩⟩,⟨⟨(R Z352 u69 69),Z3861,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1126 85),Z5127,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6767,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u118 Z2799 118)⟩,⟨⟨Z639,Z4196,Z639,Z639⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5819 u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2061 u120 120),Z6949,(R Z2061 u120 120),(R Z2061 u120 120)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z758,(R Z4576 u120 120),Z758,Z758⟩,⟨(R u85 Z1482 85),Z6129,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u37 Z2287 37),(R (R Z7179 u10 10) u74 74),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3343⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3661,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z967 91),(R Z4892 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1646,Z6536,Z1646,Z1646⟩,⟨(R u108 Z2474 108),Z7463,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z395,(R Z3979 u8 8),Z395,Z395⟩,⟨Z1148,Z5215,Z1148,Z1148⟩,⟨(R (R u37 Z1888 37) u38 38),Z6801,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u55 Z2827 55)⟩,⟨⟨Z673,Z4296,Z673,Z673⟩,⟨(R Z1358 u74 74),(R (R Z5963 u10 10) u74 74),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2122,Z7001,Z2122,Z2122⟩,(R Z3155 u117 117)⟩,⟨⟨Z780,(R Z4664 u124 124),Z780,Z780⟩,⟨Z1513,(R (R Z6189 u10 10) u74 74),Z1513,Z1513⟩,⟨Z2336,(R (R Z7207 u10 10) u74 74),Z2336,Z2336⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3475,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z815,(R Z4758 u8 8),Z815,Z815⟩,⟨Z1539,Z6261,Z1539,Z1539⟩,⟨Z2383,(R (R Z7260 u10 10) u74 74),Z2383,Z2383⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3750,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1019 116),(R Z4999 u124 124),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1756,Z6715,Z1756,Z1756⟩,⟨(R u118 (R u116 Z2579 116) 118),Z7643,(R u118 (R u116 Z2579 116) 118),(R u118 (R u116 Z2579 116) 118)⟩⟩,⟨⟨(R u27 Z518 27),Z4052,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1212,(R Z5378 u120 120),Z1212,Z1212⟩,⟨(R u37 Z1960 37),Z6895,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2940 121)⟩,⟨⟨Z717,Z4416,Z717,Z717⟩,⟨(R u91 Z1388 91),Z6008,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2200 108),Z7070,(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u118 Z3201 118)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4800 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1570 27),Z6320,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2424,Z7353,Z2424,Z2424⟩⟩,⟨⟨(R Z323 u8 8),Z3824,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5089,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨Z1818,Z6743,Z1818,Z1818⟩,⟨(R u116 Z2689 116),Z7743,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4140,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1239,(R Z5569 u124 124),Z1239,Z1239⟩,⟨Z2011,Z6923,Z2011,Z2011⟩,(R u121 Z2977 121)⟩,⟨⟨Z742,Z4508,Z742,Z742⟩,⟨(R u91 Z1421 91),Z6066,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2267 108),Z7118,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z927,(R (R Z4845 u8 8) u120 120),Z927,Z927⟩,⟨Z1620,Z6461,Z1620,Z1620⟩,⟨(R (R Z2461 u44 44) u64 64),Z7426,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨Z383,Z3866,Z383,Z383⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5165,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u116 Z1856 116),Z6773,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R (R u118 (R Z2803 u117 117) 118) u120 120)⟩,⟨⟨Z644,Z4224,Z644,Z644⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5874,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u57 Z2067 57),Z6954,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z763,Z4596,Z763,Z763⟩,⟨Z1500,(R (R Z6173 u10 10) u74 74),Z1500,Z1500⟩,⟨(R u101 Z2307 101),(R (R Z7188 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3353⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3689,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z977 91),(R (R Z4900 u8 8) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u128 Z1650 128),Z6547,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u128 (R u108 Z2478 108) 128),Z7504,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨Z399,(R Z3991 u8 8),Z399,Z399⟩,⟨(R u55 Z1167 55),(R Z5244 u124 124),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u101 Z1894 101),Z6823,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u55 Z2869 55)⟩,⟨⟨Z680,Z4312,Z680,Z680⟩,⟨(R u27 Z1367 27),Z5971,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R Z2143 u10 10) u44 44),Z7011,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨Z787,(R Z4700 u124 124),Z787,Z787⟩,⟨Z1519,(R (R Z6194 u10 10) u74 74),Z1519,Z1519⟩,⟨Z2348,(R (R Z7228 u10 10) u74 74),Z2348,Z2348⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z820,(R (R Z4764 u8 8) u120 120),Z820,Z820⟩,⟨Z1545,Z6275,Z1545,Z1545⟩,⟨Z2392,Z7296,Z2392,Z2392⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3757,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u116 Z1028 116),(R Z5039 u124 124),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1763,Z6720,Z1763,Z1763⟩,⟨(R u116 Z2583 116),Z7652,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u27 Z531 27),Z4080,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1222 u8 8),(R Z5427 u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u55 (R u37 Z1970 37) 55),(R (R Z6903 u10 10) u74 74),(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,(R u121 Z2944 121)⟩,⟨⟨Z721,Z4432,Z721,Z721⟩,⟨(R u91 Z1392 91),Z6038,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2207,Z7077,Z2207,Z2207⟩,(R u55 Z3225 55)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z890,(R Z4808 u8 8),Z890,Z890⟩,⟨(R u91 Z1585 91),Z6353,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2430,Z7364,Z2430,Z2430⟩⟩,⟨⟨Z335,Z3835,Z335,Z335⟩,⟨Z1106,Z5095,Z1106,Z1106⟩,⟨Z1831,(R (R Z6752 u10 10) u74 74),Z1831,Z1831⟩,⟨(R (R u116 Z2697 116) u124 124),Z7782,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨(R u108 Z600 108),Z4156,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1249 u120 120),(R Z5660 u124 124),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6932,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z2981 121)⟩,⟨⟨Z747,Z4536,Z747,Z747⟩,⟨(R u91 Z1426 91),Z6081,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R u108 Z2273 108) u124 124),Z7132,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z933,(R Z4857 u8 8),Z933,Z933⟩,⟨(R Z1631 u64 64),Z6475,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2465,Z7438,Z2465,Z2465⟩⟩,⟨⟨Z387,Z3875,Z387,Z387⟩,⟨(R u118 Z1134 118),(R Z5190 u124 124),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u116 Z1860 116),Z6782,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u55 Z2810 55)⟩,⟨⟨Z654,Z4248,Z654,Z654⟩,⟨Z1329,Z5906,Z1329,Z1329⟩,⟨(R u121 Z2093 121),Z6976,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3117 57)⟩,⟨⟨Z770,Z4616,Z770,Z770⟩,⟨Z1505,(R (R Z6177 u10 10) u74 74),Z1505,Z1505⟩,⟨(R u101 Z2316 101),(R (R Z7193 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3372⟩⟩,⟨⟨⟨Z179,Z3696,Z179,Z179⟩,⟨Z985,Z4924,Z985,Z985⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6571,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u57 Z2490 57),Z7513,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z403,(R Z4004 u8 8),Z403,Z403⟩,⟨(R u85 Z1177 85),Z5270,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1932 101),Z6839,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z2921 57)⟩,⟨⟨Z687,Z4328,Z687,Z687⟩,⟨(R u27 Z1372 27),Z5975,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2155 108),(R (R Z7039 u10 10) u74 74),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R (R Z3184 u54 54) u64 64)⟩,⟨⟨(R Z798 u8 8),(R Z4716 u120 120),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1525,(R (R Z6201 u10 10) u74 74),Z1525,Z1525⟩,⟨(R Z2354 u38 38),(R (R Z7233 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3460,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z806,(R (R Z4747 u8 8) u120 120),Z806,Z806⟩,⟨Z1532,(R (R Z6211 u10 10) u74 74),Z1532,Z1532⟩,⟨Z2376,(R (R Z7243 u10 10) u74 74),Z2376,Z2376⟩⟩,⟨⟨Z189,Z3718,Z189,Z189⟩,⟨Z1000,Z4935,Z1000,Z1000⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6606,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2561,Z7526,Z2561,Z2561⟩⟩,⟨⟨(R Z429 u10 10),(R Z4024 u8 8),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R Z1199 u119 119),Z5316,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u118 (R u101 Z1937 101) 118),Z6851,(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,(R u57 Z2929 57)⟩,⟨⟨Z701,Z4372,Z701,Z701⟩,⟨(R u91 Z1380 91),Z5991,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2188,(R (R Z7045 u10 10) u74 74),Z2188,Z2188⟩,(R u118 Z3193 118)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3545,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z828,(R Z4777 u8 8),Z828,Z828⟩,⟨Z1550,Z6308,Z1550,Z1550⟩,⟨Z2404,Z7312,Z2404,Z2404⟩⟩,⟨⟨(R Z296 u69 69),Z3764,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u116 Z1034 116),Z5065,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1791,(R (R Z6731 u10 10) u74 74),Z1791,Z1791⟩,⟨(R Z2618 u52 52),Z7673,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4112 u124 124),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1228,Z5487,Z1228,Z1228⟩,⟨(R u101 Z1985 101),(R (R Z6909 u10 10) u74 74),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z728,(R Z4460 u124 124),Z728,Z728⟩,⟨(R u27 Z1398 27),Z6056,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2253 108),Z7089,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3263 u119 119)⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨Z906,(R Z4826 u8 8),Z906,Z906⟩,⟨(R u91 Z1596 91),Z6370,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2435,Z7399,Z2435,Z2435⟩⟩,⟨⟨(R Z348 u69 69),Z3858,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1123 85),Z5116,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u108 Z1849 108),(R (R Z6758 u10 10) u74 74),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u118 Z2796 118)⟩,⟨⟨(R Z612 u74 74),(R Z4180 u124 124),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1254,Z5737,Z1254,Z1254⟩,⟨(R Z2058 u120 120),Z6940,(R Z2058 u120 120),(R Z2058 u120 120)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z752,Z4560,Z752,Z752⟩,⟨Z1470,Z6112,Z1470,Z1470⟩,⟨(R u37 Z2281 37),(R (R Z7176 u10 10) u74 74),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3339⟩⟩,⟨⟨⟨Z139,Z3647,Z139,Z139⟩,⟨(R u27 Z945 27),(R (R Z4885 u8 8) u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u128 Z1642 128),Z6512,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u128 Z2471 128),Z7453,(R u128 Z2471 128),(R u128 Z2471 128)⟩⟩,⟨⟨Z392,Z3885,Z392,Z392⟩,⟨(R u118 Z1139 118),Z5209,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u37 Z1879 37),Z6795,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u55 Z2819 55)⟩,⟨⟨(R Z669 u69 69),Z4272,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1355,Z5959,Z1355,Z1355⟩,⟨(R u121 Z2109 121),Z6992,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z3143 121)⟩,⟨⟨Z775,Z4648,Z775,Z775⟩,⟨Z1510,(R (R Z6186 u10 10) u74 74),Z1510,Z1510⟩,⟨Z2329,(R (R Z7204 u10 10) u74 74),Z2329,Z2329⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R Z4755 u8 8),Z811,Z811⟩,⟨Z1536,Z6237,Z1536,Z1536⟩,⟨Z2380,(R (R Z7252 u10 10) u74 74),Z2380,Z2380⟩⟩,⟨⟨Z193,Z3743,Z193,Z193⟩,⟨(R Z1011 u52 52),Z4972,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1735 u38 38),Z6656,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u118 Z2573 118),Z7541,(R u118 Z2573 118),(R u118 Z2573 118)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4040 u8 8) u124 124),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1206,Z5341,Z1206,Z1206⟩,⟨(R u118 (R u101 Z1941 101) 118),Z6886,(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,(R u121 Z2934 121)⟩,⟨⟨Z711,Z4404,Z711,Z711⟩,⟨(R u91 Z1384 91),Z5998,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2195 u44 44),Z7056,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u128 (R u118 Z3198 118) 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z859 65),(R Z4787 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1560 27),Z6316,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2415,Z7337,Z2415,Z2415⟩⟩,⟨⟨Z317,Z3783,Z317,Z317⟩,⟨(R u85 Z1079 85),Z5071,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1814,Z6737,Z1814,Z1814⟩,⟨(R u116 Z2676 116),Z7735,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z570,Z4128,Z570,Z570⟩,⟨Z1233,Z5535,Z1233,Z1233⟩,⟨(R u101 Z1997 101),Z6920,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z733,Z4476,Z733,Z733⟩,⟨(R u27 Z1402 27),Z6062,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2260 108),Z7110,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z920,(R Z4838 u8 8),Z920,Z920⟩,⟨Z1614,Z6449,Z1614,Z1614⟩,⟨Z2450,Z7405,Z2450,Z2450⟩⟩,⟨⟨Z380,Z3862,Z380,Z380⟩,⟨(R u85 Z1127 85),(R Z5144 u120 120),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u108 Z1853 108),Z6768,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R (R u118 (R Z2800 u117 117) 118) u120 120)⟩,⟨⟨Z640,Z4200,Z640,Z640⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5829 u124 124),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2062 u120 120),Z6950,(R Z2062 u120 120),(R Z2062 u120 120)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z759,(R Z4580 u124 124),Z759,Z759⟩,⟨(R u85 Z1487 85),Z6132,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u37 Z2290 37),(R (R Z7180 u10 10) u74 74),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3347⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3663,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z970 91),(R Z4893 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u128 Z1647 128),Z6538,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u128 Z2475 128),Z7474,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z396,(R Z3980 u8 8),Z396,Z396⟩,⟨Z1154,(R Z5219 u124 124),Z1154,Z1154⟩,⟨(R u101 Z1889 101),Z6819,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u55 Z2829 55)⟩,⟨⟨Z674,(R Z4300 u120 120),Z674,Z674⟩,⟨(R u27 Z1362 27),(R (R Z5964 u10 10) u74 74),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2134,Z7003,Z2134,Z2134⟩,Z3158⟩,⟨⟨Z781,Z4668,Z781,Z781⟩,⟨Z1515,(R (R Z6190 u10 10) u74 74),Z1515,Z1515⟩,⟨Z2341,(R (R Z7209 u10 10) u74 74),Z2341,Z2341⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3477,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z817,(R Z4759 u8 8),Z817,Z817⟩,⟨Z1540,Z6262,Z1540,Z1540⟩,⟨Z2386,(R (R Z7266 u10 10) u74 74),Z2386,Z2386⟩⟩,⟨⟨Z247,Z3752,Z247,Z247⟩,⟨(R u116 Z1022 116),Z5005,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1759,Z6716,Z1759,Z1759⟩,⟨(R u118 (R u116 Z2580 116) 118),Z7644,(R u118 (R u116 Z2580 116) 118),(R u118 (R u116 Z2580 116) 118)⟩⟩,⟨⟨(R u27 Z522 27),Z4056,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1214,(R Z5400 u124 124),Z1214,Z1214⟩,⟨(R u55 (R u37 Z1961 37) 55),Z6896,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z718 u74 74),Z4420,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1389 91),Z6030,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2201 108),Z7072,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u118 Z3202 118)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,(R Z4802 u8 8),Z883,Z883⟩,⟨(R u27 Z1572 27),Z6325,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2425,Z7356,Z2425,Z2425⟩⟩,⟨⟨(R Z324 u8 8),Z3829,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5090,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨Z1819,(R (R Z6748 u10 10) u74 74),Z1819,Z1819⟩,⟨(R (R (R u116 Z2694 116) u120 120) u124 124),Z7754,(R (R (R u116 Z2694 116) u120 120) u124 124),(R (R (R u116 Z2694 116) u120 120) u124 124)⟩⟩,⟨⟨(R Z590 u44 44),Z4144,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1241,(R Z5613 u120 120),Z1241,Z1241⟩,⟨Z2028,Z6924,Z2028,Z2028⟩,(R u121 Z2978 121)⟩,⟨⟨Z744,Z4516,Z744,Z744⟩,⟨(R u91 Z1422 91),Z6070,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R u108 Z2270 108) u124 124),Z7128,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z930,(R (R Z4846 u8 8) u124 124),Z930,Z930⟩,⟨(R Z1628 u64 64),Z6469,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u108 Z2462 108),Z7428,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨Z384,Z3868,Z384,Z384⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5171,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1857,Z6774,Z1857,Z1857⟩,(R u118 (R Z2804 u117 117) 118)⟩,⟨⟨Z647,Z4228,Z647,Z647⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5890,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u57 Z2074 57),Z6972,(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3105⟩,⟨⟨Z764,Z4604,Z764,Z764⟩,⟨Z1501,(R (R Z6174 u10 10) u74 74),Z1501,Z1501⟩,⟨(R u101 Z2310 101),(R (R Z7190 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3355⟩⟩,⟨⟨⟨Z172,Z3690,Z172,Z172⟩,⟨(R u91 Z979 91),(R (R Z4901 u8 8) u124 124),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u128 Z1651 128),Z6548,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u108 Z2479 108),Z7506,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨Z400,(R Z3992 u8 8),Z400,Z400⟩,⟨(R u55 Z1168 55),(R Z5255 u124 124),(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u101 Z1895 101),Z6829,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R (R (R Z2885 u52 52) u54 54) u64 64)⟩,⟨⟨Z681,Z4316,Z681,Z681⟩,⟨(R u27 Z1368 27),Z5972,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2144 108),Z7022,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨Z790,Z4704,Z790,Z790⟩,⟨Z1520,(R (R Z6196 u10 10) u74 74),Z1520,Z1520⟩,⟨(R Z2350 u38 38),(R (R Z7229 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3508,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z822,(R (R Z4765 u8 8) u124 124),Z822,Z822⟩,⟨Z1546,Z6293,Z1546,Z1546⟩,⟨Z2394,Z7297,Z2394,Z2394⟩⟩,⟨⟨(R Z272 u38 38),Z3758,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1029,(R (R Z5051 u120 120) u124 124),Z1029,Z1029⟩,⟨Z1765,Z6721,Z1765,Z1765⟩,⟨(R u118 Z2585 118),Z7654,(R u118 Z2585 118),(R u118 Z2585 118)⟩⟩,⟨⟨(R u91 Z544 91),Z4084,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1224 u8 8),Z5431,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u37 Z1971 37),(R (R Z6905 u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z722 u74 74),Z4436,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1393 91),Z6042,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2211,Z7083,Z2211,Z2211⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z894,(R (R Z4809 u8 8) u120 120),Z894,Z894⟩,⟨(R u91 Z1586 91),Z6357,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2431,Z7365,Z2431,Z2431⟩⟩,⟨⟨Z336,Z3839,Z336,Z336⟩,⟨Z1107,Z5096,Z1107,Z1107⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z6753 u10 10) u74 74),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R (R u116 Z2698 116) u120 120) u124 124),Z7803,(R (R (R u116 Z2698 116) u120 120) u124 124),(R (R (R u116 Z2698 116) u120 120) u124 124)⟩⟩,⟨⟨Z608,Z4164,Z608,Z608⟩,⟨(R Z1250 u120 120),(R Z5677 u124 124),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6934,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2982 121)⟩,⟨⟨Z748,(R Z4540 u120 120),Z748,Z748⟩,⟨(R u91 Z1428 91),Z6083,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R u108 Z2274 108) u124 124),Z7139,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z934,(R (R Z4864 u8 8) u120 120),Z934,Z934⟩,⟨(R Z1632 u64 64),Z6476,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u108 Z2466 108),Z7444,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z388,Z3876,Z388,Z388⟩,⟨Z1135,Z5193,Z1135,Z1135⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6783,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u55 Z2811 55)⟩,⟨⟨Z660,Z4252,Z660,Z660⟩,⟨(R Z1330 u10 10),Z5910,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u121 Z2096 121),Z6977,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z3118 57)⟩,⟨⟨Z771,Z4624,Z771,Z771⟩,⟨Z1506,(R (R Z6178 u10 10) u74 74),Z1506,Z1506⟩,⟨(R u101 Z2317 101),(R (R Z7194 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3373⟩⟩,⟨⟨⟨Z180,Z3707,Z180,Z180⟩,⟨Z989,Z4926,Z989,Z989⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6572,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2516 121),Z7516,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z404,(R Z4008 u8 8),Z404,Z404⟩,⟨Z1180,(R Z5282 u124 124),Z1180,Z1180⟩,⟨(R u101 Z1933 101),Z6842,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u57 Z2923 57)⟩,⟨⟨Z691,Z4332,Z691,Z691⟩,⟨(R u27 Z1376 27),Z5982,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2157 108),(R (R Z7041 u10 10) u74 74),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u128 (R u118 Z3186 118) 128)⟩,⟨⟨(R Z799 u8 8),(R Z4720 u120 120),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1527,(R (R Z6202 u10 10) u74 74),Z1527,Z1527⟩,⟨(R Z2355 u38 38),(R (R Z7238 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3463,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z808,(R Z4751 u8 8),Z808,Z808⟩,⟨Z1533,(R (R Z6212 u10 10) u74 74),Z1533,Z1533⟩,⟨Z2377,(R (R Z7248 u10 10) u74 74),Z2377,Z2377⟩⟩,⟨⟨Z190,Z3722,Z190,Z190⟩,⟨Z1001,Z4945,Z1001,Z1001⟩,⟨Z1712,Z6608,Z1712,Z1712⟩,⟨(R (R Z2563 u52 52) u54 54),Z7533,(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4028 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1201,Z5317,Z1201,Z1201⟩,⟨(R u101 Z1938 101),Z6858,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2930 121)⟩,⟨⟨Z705,Z4380,Z705,Z705⟩,⟨(R u91 Z1381 91),Z5992,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2191 u44 44),(R (R Z7047 u10 10) u74 74),(R Z2191 u44 44),(R Z2191 u44 44)⟩,(R u128 (R u118 Z3195 118) 128)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3546,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z829,(R (R Z4781 u8 8) u124 124),Z829,Z829⟩,⟨(R u27 Z1554 27),Z6309,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2406,Z7315,Z2406,Z2406⟩⟩,⟨⟨(R Z297 u69 69),Z3775,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u116 Z1035 116),Z5066,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1799,Z6732,Z1799,Z1799⟩,⟨(R u116 Z2623 116),Z7688,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u91 Z558 91),Z4116,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1229,(R Z5491 u124 124),Z1229,Z1229⟩,⟨(R u101 Z1986 101),(R (R Z6911 u10 10) u74 74),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z729,Z4464,Z729,Z729⟩,⟨(R u27 Z1399 27),Z6058,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2254 108),Z7090,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z907,(R Z4827 u8 8),Z907,Z907⟩,⟨(R u91 Z1597 91),Z6377,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2437,Z7401,Z2437,Z2437⟩⟩,⟨⟨(R Z349 u69 69),Z3859,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1124 85),(R Z5123 u120 120),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u116 Z1850 116),(R (R Z6759 u10 10) u74 74),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u118 Z2797 118)⟩,⟨⟨Z618,Z4184,Z618,Z618⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5751 u124 124),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2059,Z6941,Z2059,Z2059⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z754,Z4564,Z754,Z754⟩,⟨(R u85 Z1475 85),Z6114,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u37 Z2284 37),(R (R Z7177 u10 10) u74 74),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3340⟩⟩,⟨⟨⟨Z141,Z3651,Z141,Z141⟩,⟨(R u27 Z954 27),(R Z4887 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1643,Z6513,Z1643,Z1643⟩,⟨(R u108 Z2472 108),Z7455,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z393,Z3954,Z393,Z393⟩,⟨(R u118 Z1140 118),Z5211,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u37 Z1880 37),Z6796,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u55 Z2821 55)⟩,⟨⟨(R Z670 u69 69),Z4276,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1356 u74 74),(R (R Z5961 u10 10) u74 74),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2112,Z6995,Z2112,Z2112⟩,(R u121 Z3144 121)⟩,⟨⟨Z777,Z4656,Z777,Z777⟩,⟨Z1511,(R (R Z6187 u10 10) u74 74),Z1511,Z1511⟩,⟨Z2330,(R (R Z7205 u10 10) u74 74),Z2330,Z2330⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3470,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z812,(R Z4756 u8 8),Z812,Z812⟩,⟨Z1537,Z6245,Z1537,Z1537⟩,⟨Z2381,(R (R Z7257 u10 10) u74 74),Z2381,Z2381⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3746,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1014 u52 52),Z4984,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1736,Z6713,Z1736,Z1736⟩,⟨(R u118 Z2574 118),Z7552,(R u118 Z2574 118),(R u118 Z2574 118)⟩⟩,⟨⟨Z512,(R Z4044 u8 8),Z512,Z512⟩,⟨Z1208,Z5354,Z1208,Z1208⟩,⟨Z1958,Z6889,Z1958,Z1958⟩,(R u121 Z2935 121)⟩,⟨⟨Z712,(R Z4408 u120 120),Z712,Z712⟩,⟨(R u91 Z1385 91),Z6000,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2197 108),Z7058,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u128 (R u118 Z3199 118) 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3569,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4797 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1565 27),Z6317,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2418,Z7343,Z2418,Z2418⟩⟩,⟨⟨(R Z321 u8 8),Z3784,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5072,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1815,Z6738,Z1815,Z1815⟩,⟨(R u116 Z2677 116),Z7736,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z582,Z4132,Z582,Z582⟩,⟨Z1235,(R Z5539 u124 124),Z1235,Z1235⟩,⟨(R u101 Z1999 101),Z6921,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2954 57)⟩,⟨⟨Z734,Z4496,Z734,Z734⟩,⟨(R u27 Z1403 27),Z6063,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2262 108),Z7112,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z922,(R Z4840 u8 8),Z922,Z922⟩,⟨Z1617,Z6456,Z1617,Z1617⟩,⟨(R (R Z2458 u44 44) u64 64),Z7406,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨Z381,Z3863,Z381,Z381⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5146,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u116 Z1854 116),Z6769,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R u118 (R Z2801 u117 117) 118) u120 120)⟩,⟨⟨Z642,Z4216,Z642,Z642⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5847 u120 120) u124 124),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2063 u120 120),Z6951,(R Z2063 u120 120),(R Z2063 u120 120)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z760,Z4584,Z760,Z760⟩,⟨(R u85 Z1493 85),Z6134,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u37 Z2291 37),(R (R Z7182 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3351⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3665,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z971 91),(R (R (R Z4898 u8 8) u120 120) u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1648 128),Z6540,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2476,Z7502,Z2476,Z2476⟩⟩,⟨⟨Z397,(R Z3984 u8 8),Z397,Z397⟩,⟨Z1156,Z5221,Z1156,Z1156⟩,⟨(R u101 Z1890 101),Z6820,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u55 Z2830 55)⟩,⟨⟨Z675,(R Z4304 u124 124),Z675,Z675⟩,⟨(R u27 Z1363 27),Z5965,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2140 u10 10) u44 44),Z7004,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,Z3168⟩,⟨⟨Z783,Z4672,Z783,Z783⟩,⟨Z1517,(R (R Z6191 u10 10) u74 74),Z1517,Z1517⟩,⟨Z2342,(R (R Z7210 u10 10) u74 74),Z2342,Z2342⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z818,(R Z4760 u8 8),Z818,Z818⟩,⟨Z1542,Z6264,Z1542,Z1542⟩,⟨Z2388,(R (R Z7267 u10 10) u74 74),Z2388,Z2388⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3754,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u116 Z1025 116),(R Z5009 u124 124),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1760,Z6717,Z1760,Z1760⟩,⟨(R u116 Z2581 116),Z7646,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u27 Z524 27),Z4064,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1216,Z5420,Z1216,Z1216⟩,⟨(R u37 Z1962 37),(R (R Z6901 u10 10) u74 74),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z719 u74 74),Z4424,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1390 91),(R (R Z6034 u10 10) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2203 108),Z7073,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u118 Z3204 118)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z884,(R Z4803 u8 8),Z884,Z884⟩,⟨(R u91 Z1580 91),Z6328,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2427,Z7357,Z2427,Z2427⟩⟩,⟨⟨Z332,Z3830,Z332,Z332⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5092,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z1822,(R (R Z6749 u10 10) u74 74),Z1822,Z1822⟩,⟨(R (R (R u116 Z2695 116) u120 120) u124 124),Z7770,(R (R (R u116 Z2695 116) u120 120) u124 124),(R (R (R u116 Z2695 116) u120 120) u124 124)⟩⟩,⟨⟨Z596,Z4148,Z596,Z596⟩,⟨Z1244,(R Z5635 u124 124),Z1244,Z1244⟩,⟨(R Z2032 u38 38),Z6926,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z2979 121)⟩,⟨⟨Z745,Z4520,Z745,Z745⟩,⟨(R u91 Z1423 91),Z6072,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2271 108),Z7129,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z931,(R Z4847 u8 8),Z931,Z931⟩,⟨(R Z1629 u64 64),Z6471,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2463,Z7429,Z2463,Z2463⟩⟩,⟨⟨Z385,Z3873,Z385,Z385⟩,⟨Z1132,(R Z5174 u120 120),Z1132,Z1132⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6779,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u55 Z2807 55)⟩,⟨⟨Z648,(R Z4240 u120 120),Z648,Z648⟩,⟨Z1307,Z5894,Z1307,Z1307⟩,⟨(R u57 Z2076 57),Z6973,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z3106 57)⟩,⟨⟨Z765,(R Z4608 u120 120),Z765,Z765⟩,⟨Z1502,(R (R Z6175 u10 10) u74 74),Z1502,Z1502⟩,⟨(R u101 Z2311 101),(R (R Z7191 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3357⟩⟩,⟨⟨⟨Z174,Z3691,Z174,Z174⟩,⟨(R u91 Z980 91),Z4921,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u128 Z1652 128),Z6552,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u128 (R u108 Z2480 108) 128),Z7507,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩⟩,⟨⟨Z401,(R Z3996 u8 8),Z401,Z401⟩,⟨(R u85 Z1175 85),Z5261,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1898 101),Z6830,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2915 57)⟩,⟨⟨Z685,Z4320,Z685,Z685⟩,⟨(R u27 Z1369 27),Z5973,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2145 108),(R (R Z7037 u10 10) u74 74),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R Z3181 u64 64)⟩,⟨⟨Z793,Z4708,Z793,Z793⟩,⟨Z1521,(R (R Z6197 u10 10) u74 74),Z1521,Z1521⟩,⟨(R Z2351 u38 38),(R (R Z7230 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3509,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z823,(R Z4766 u8 8),Z823,Z823⟩,⟨Z1547,Z6301,Z1547,Z1547⟩,⟨Z2395,Z7301,Z2395,Z2395⟩⟩,⟨⟨Z287,Z3760,Z287,Z287⟩,⟨(R u116 Z1030 116),Z5059,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1786,Z6722,Z1786,Z1786⟩,⟨(R u118 Z2586 118),Z7655,(R u118 Z2586 118),(R u118 Z2586 118)⟩⟩,⟨⟨(R u91 Z546 91),Z4088,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1225 u8 8),Z5474,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u55 (R u37 Z1972 37) 55),(R (R Z6906 u10 10) u74 74),(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,Z2946⟩,⟨⟨(R Z723 u74 74),Z4444,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1394,Z6044,Z1394,Z1394⟩,⟨Z2214,Z7084,Z2214,Z2214⟩,(R u128 Z3240 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z896,(R (R Z4810 u8 8) u124 124),Z896,Z896⟩,⟨(R u91 Z1590 91),Z6359,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2432,Z7371,Z2432,Z2432⟩⟩,⟨⟨Z345,Z3840,Z345,Z345⟩,⟨Z1109,(R Z5098 u120 120),Z1109,Z1109⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z6754 u10 10) u74 74),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R (R (R u116 Z2699 116) u120 120) u124 124)⟩,⟨⟨(R u108 Z609 108),Z4168,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1251 u120 120),(R Z5690 u124 124),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2044,Z6935,Z2044,Z2044⟩,Z2999⟩,⟨⟨Z749,(R Z4544 u124 124),Z749,Z749⟩,⟨(R Z1446 u124 124),(R (R Z6101 u10 10) u74 74),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R (R u108 Z2275 108) u124 124),Z7158,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z935,(R Z4869 u8 8),Z935,Z935⟩,⟨(R u128 Z1636 128),Z6494,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u128 (R u108 Z2467 108) 128),Z7445,(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩⟩,⟨⟨Z389,Z3879,Z389,Z389⟩,⟨(R u118 Z1136 118),Z5199,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u108 Z1862 108),Z6784,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u55 Z2813 55)⟩,⟨⟨(R Z665 u69 69),Z4256,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1331 u10 10),Z5930,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u121 Z2100 121),Z6982,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3132 121)⟩,⟨⟨Z772,Z4632,Z772,Z772⟩,⟨Z1507,(R (R Z6179 u10 10) u74 74),Z1507,Z1507⟩,⟨(R u101 Z2320 101),(R (R Z7196 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3375⟩⟩,⟨⟨⟨Z184,Z3708,Z184,Z184⟩,⟨Z990,Z4930,Z990,Z990⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6580,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2529 121),Z7522,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z405,(R Z4012 u8 8),Z405,Z405⟩,⟨Z1182,(R Z5288 u120 120),Z1182,Z1182⟩,⟨(R u118 (R u101 Z1934 101) 118),Z6843,(R u118 (R u101 Z1934 101) 118),(R u118 (R u101 Z1934 101) 118)⟩,(R u57 Z2924 57)⟩,⟨⟨(R Z694 u10 10),(R Z4356 u120 120),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1377 27),Z5984,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2168 u74 74),(R (R Z7042 u10 10) u74 74),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u128 Z3187 128)⟩,⟨⟨(R Z801 u8 8),(R Z4724 u124 124),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1528,(R (R Z6203 u10 10) u74 74),Z1528,Z1528⟩,⟨Z2365,(R (R Z7239 u10 10) u74 74),Z2365,Z2365⟩,Z3443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31937 ok31937)
