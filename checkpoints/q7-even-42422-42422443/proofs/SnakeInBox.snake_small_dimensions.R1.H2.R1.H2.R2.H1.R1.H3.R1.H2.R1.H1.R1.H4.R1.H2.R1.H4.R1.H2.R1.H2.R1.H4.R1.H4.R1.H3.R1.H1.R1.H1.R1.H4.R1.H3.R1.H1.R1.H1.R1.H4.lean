import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s31116 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 1071986461069115472) (lf 57349)) (node (lf 15503515783) (lf 1135023663994601556) (lf 15503515783) (lf 15503515783)) (node (lf 44535120437257) (lf 6862999539014284247086) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298240007367613317292) (lf 130851279847436) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 147336437276676) (lf 878304192522305566) (lf 147336437276676) (lf 147336437276676)) (node (lf 11745419407) (lf 9371810764144247308312) (lf 11745419407) (lf 11745419407)) (node (lf 14967038163) (lf 1144046259633373248) (lf 14967038163) (lf 14967038163)) (node (lf 974951) (lf 8117459183229922230286) (lf 974951) (lf 974951))) (node (node (lf 10805780631) (lf 1135014320964337722) (lf 10805780631) (lf 10805780631)) (node (lf 1466535) (lf 9150422815860589019164) (lf 1466535) (lf 1466535)) (node (lf 8265136760400524181660) (lf 1071955127135223822) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889394241) (lf 14898937936) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 53328528777241) (lf 837755302262030364) (lf 53328528777241) (lf 53328528777241)) (node (lf 1135009372759752860) (lf 1080958479843557416) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 1892455) (lf 1112511168515915868) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 90168544067620) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1089541) (lf 107214464483380) (lf 1089541) (lf 1089541)) (node (lf 101716168319113) (lf 136355549151352) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794243) (lf 1117024660661141550) (lf 1794243) (lf 1794243)) (node (lf 132507124990128) (lf 7305793435686459179020) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 783713206245908614) (lf 963877533915988008) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 106114751783085) (lf 6862900449926877265948) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430052505) (lf 9372062992111659581512) (lf 14430052505) (lf 14430052505)) (node (lf 8389615675) (lf 90170288537626) (lf 8389615675) (lf 8389615675))) (node (node (lf 981886983818403986) (lf 1035937878545055816) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825541145) (lf 9150539909450900865052) (lf 3825541145) (lf 3825541145)) (node (lf 140202699579551) (lf 16577708126) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260685) (lf 8117360110635189665818) (lf 3260685) (lf 3260685))) (node (node (lf 88521223381137) (lf 963857191340261406) (lf 88521223381137) (lf 88521223381137)) (node (lf 12819325087) (lf 9298113868637915480104) (lf 12819325087) (lf 12819325087)) (node (lf 16175128777) (lf 96766150443016) (lf 16175128777) (lf 16175128777)) (node (lf 3178833) (lf 891809491833110576) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2617319431) (lf 878296495538143256) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416781) (lf 9150287705672744402968) (lf 59926672416781) (lf 59926672416781)) (node (lf 909383) (lf 9150611980239078457396) (lf 909383) (lf 909383)) (node (lf 2023635) (lf 990868892426141708) (lf 2023635) (lf 2023635))) (node (node (lf 792713258540826760) (lf 1135014320024813612) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 132504104607889) (lf 9150341751067296202780) (lf 132504104607889) (lf 132504104607889)) (node (lf 1117015867253129368) (lf 9298276029010826690656) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 14020102025499227619420) (lf 129753110380576) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14832345229) (lf 1117010368419266646) (lf 14832345229) (lf 14832345229)) (node (lf 1414197357364863026) (lf 1135039057962696732) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 70925010214945) (lf 999897534573559844) (lf 70925010214945) (lf 70925010214945)) (node (lf 3178785) (lf 891800692518862880) (lf 3178785) (lf 3178785))) (node (node (lf 1351843) (lf 900814493138354220) (lf 1351843) (lf 1351843)) (node (lf 12953460897) (lf 1080966176693501996) (lf 12953460897) (lf 12953460897)) (node (lf 1117024664420122792) (lf 738665114269679624) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3342685) (lf 999906875724660804) (lf 3342685) (lf 3342685)))) (node (node (node (lf 9740205143286557491204) (lf 878297595318222876) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11611185293) (lf 6862999526919656341528) (lf 11611185293) (lf 11611185293)) (node (lf 12544308438262509879364) (lf 9150620990736868098106) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852564565) (lf 8781370833098833657870) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671546515) (lf 954870335466537012) (lf 10671546515) (lf 10671546515)) (node (lf 1387172460663054386) (lf 8486285986010308657180) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 68725718556701) (lf 891811141637423112) (lf 68725718556701) (lf 68725718556701)) (node (lf 140204578824383) (lf 129754184122416) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 105014032031887) (lf 1135033563021803622) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980074669) (lf 8264952079822667284510) (lf 16980074669) (lf 16980074669)) (node (lf 13134604257418382426180) (lf 1112510067527876678) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3326257) (lf 8781442902787499622436) (lf 3326257) (lf 3326257))) (node (node (lf 8412526040113757855906) (lf 1135009370343440442) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7822338331541218279556) (lf 9298113870836938735660) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 200119438647396) (lf 8191345235418162102280) (lf 200119438647396) (lf 200119438647396)) (node (lf 3309933) (lf 8707854103567829532742) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1161947396767268868) (lf 3473789) (lf 8781650099156684619868) (lf 1161947396767268868)) (node (lf 26940786647049) (lf 1117010364996714582) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512069) (lf 1080969475362652206) (lf 13490512069) (lf 13490512069)) (node (lf 132507192058031) (lf 6493974566855176880140) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95118293082253) (lf 1008913529518686238) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452239) (lf 9298122867041077215256) (lf 16040452239) (lf 16040452239)) (node (lf 14967038103) (lf 9371900862525073948744) (lf 14967038103) (lf 14967038103)) (node (lf 2023655) (lf 891790800135438350) (lf 2023655) (lf 2023655))) (node (node (lf 12416458905) (lf 963877535526600768) (lf 12416458905) (lf 12416458905)) (node (lf 2023615) (lf 8265006121918684200988) (lf 2023615) (lf 2023615)) (node (lf 9298167940976408625308) (lf 12013928496) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3252619) (lf 122060555403356) (lf 3252619) (lf 3252619))) (node (node (lf 10625756967207516225564) (lf 963856091828633628) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592303) (lf 9371756729744811786280) (lf 4362592303) (lf 4362592303)) (node (lf 16040911075) (lf 7305541231908302716936) (lf 16040911075) (lf 16040911075)) (node (lf 3375425) (lf 1071946879858491428) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 116561319952468) (lf 2483134469) (lf 2483134469)) (node (lf 11879653513) (lf 1144050654458658936) (lf 11879653513) (lf 11879653513)) (node (lf 14832738501) (lf 7896044232040197341236) (lf 14832738501) (lf 14832738501)) (node (lf 1007715) (lf 8781532961585907662860) (lf 1007715) (lf 1007715))) (node (node (lf 95668115988614) (lf 131954482937896) (lf 95668115988614) (lf 95668115988614)) (node (lf 97318524493969) (lf 9150296715071022415900) (lf 97318524493969) (lf 97318524493969)) (node (lf 15101239449) (lf 9150611997831264501844) (lf 15101239449) (lf 15101239449)) (node (lf 16980599003) (lf 10335420442) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129505521691) (lf 1144024269602144328) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622761) (lf 9371909845535072895004) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621446814) (lf 1112511164086730778) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3408153) (lf 990876589007536154) (lf 3408153) (lf 3408153))) (node (node (lf 123705863938193) (lf 1134993977180651550) (lf 123705863938193) (lf 123705863938193)) (node (lf 17114325151) (lf 9298167911833444024360) (lf 17114325151) (lf 17114325151)) (node (lf 15503794345) (lf 120955406614536) (lf 15503794345) (lf 15503794345)) (node (lf 3391829) (lf 1071953475720052784) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208302727) (lf 878307490654584856) (lf 11208302727) (lf 11208302727)) (node (lf 11879686285) (lf 8264852997332330070040) (lf 11879686285) (lf 11879686285)) (node (lf 909327) (lf 1080969476167958586) (lf 909327) (lf 909327)) (node (lf 1859795) (lf 90169483231246) (lf 1859795) (lf 1859795))) (node (node (lf 5570256915) (lf 900827139535339566) (lf 5570256915) (lf 5570256915)) (node (lf 8855301943827497287824) (lf 6862963500321660567580) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16846135515) (lf 9372063007504822370404) (lf 16846135515) (lf 16846135515)) (node (lf 16980599005) (lf 107763145932836) (lf 16980599005) (lf 16980599005))) (node (node (lf 18144022421519) (lf 1035951072684589152) (lf 18144022421519) (lf 18144022421519)) (node (lf 1532059) (lf 9372080982320913285148) (lf 1532059) (lf 1532059)) (node (lf 123710025212065) (lf 882803945067020336) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227941) (lf 990879885126402080) (lf 3227941) (lf 3227941))) (node (node (lf 1351717) (lf 1026915282704957484) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 1080969475228434476) (lf 1630403) (lf 1630403)) (node (lf 1117024664285675688) (lf 7305793433487435923464) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3514795) (lf 8191345268403510935620) (lf 3514795) (lf 3514795)))) (node (node (node (lf 84122371432583) (lf 900827138327379996) (lf 84122371432583) (lf 84122371432583)) (node (lf 1433647) (lf 7379535382582227583000) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 9298276008120105762874) (lf 14295916741) (lf 14295916741)) (node (lf 16712114405) (lf 7305649321597894688782) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642887) (lf 1035935128759353396) (lf 14429642887) (lf 14429642887)) (node (lf 1098979476296319140) (lf 9371729701549977747484) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1567320846287667228) (lf 999897532694511624) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 1148555360443678910) (lf 13153992772) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 7010483411371519295630) (lf 139654084452478) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980123829) (lf 8264979101420431556638) (lf 16980123829) (lf 16980123829)) (node (lf 15369789637) (lf 1112519963132674118) (lf 15369789637) (lf 15369789637)) (node (lf 3473717) (lf 8191237164420267802660) (lf 3473717) (lf 3473717))) (node (node (lf 8412526040113757855876) (lf 1116998270368809024) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 9150593961442522431532) (lf 1630279) (lf 1630279)) (node (lf 139104396091627) (lf 7305550241306580729868) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391859) (lf 8781650087062056714310) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 10920724719606218145800) (lf 1035951069262037088) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490512009) (lf 9371846805035894243374) (lf 13490512009) (lf 13490512009)) (node (lf 1080995317913796782) (lf 7231862344203410636812) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 918820095555379332) (lf 1135014319085289502) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1450033) (lf 9371954879332323426328) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 9298167929425630068808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515448) (lf 8191345238716696985614) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 32437673631771) (lf 131954483134528) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515577) (lf 9371810766343270563868) (lf 1515577) (lf 1515577)) (node (lf 69825498701855) (lf 13289021510) (lf 69825498701855) (lf 69825498701855)) (node (lf 3383707) (lf 129757271130206) (lf 3383707) (lf 3383707))) (node (node (lf 106113677910173) (lf 131951865495580) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228341791) (lf 9297996775047603634216) (lf 4228341791) (lf 4228341791)) (node (lf 15503777959) (lf 6051171642093026263048) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 8191237171017337569328) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 126456924602470) (lf 11074084997) (lf 11074084997)) (node (lf 102266259734690) (lf 6420169582758764707864) (lf 102266259734690) (lf 102266259734690)) (node (lf 14832738445) (lf 9150422829054728552500) (lf 14832738445) (lf 14832738445)) (node (lf 111830139851395718072385586) (lf 8781541968785162420236) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88520417992841) (lf 878300894926897196) (lf 88520417992841) (lf 88520417992841)) (node (lf 132503030849681) (lf 6641584557038233780252) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711950537) (lf 9298167937122211463254) (lf 16711950537) (lf 16711950537)) (node (lf 17114816699) (lf 10335813658) (lf 17114816699) (lf 17114816699))) (node (node (lf 1279072873855819788) (lf 1035944475614822484) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 12953526425) (lf 9298167905236374257692) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329693) (lf 1112497970349654048) (lf 70925010329693) (lf 70925010329693)) (node (lf 3162395) (lf 7305703374689027883040) (lf 3162395) (lf 3162395))) (node (node (lf 123708011454617) (lf 963862688898400296) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862534689) (lf 1117024660258488360) (lf 70922862534689) (lf 70922862534689)) (node (lf 16711983305) (lf 7231844327605877866504) (lf 16711983305) (lf 16711983305)) (node (lf 3359063) (lf 8781650074967428808752) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355835527) (lf 1026927927625547800) (lf 13355835527) (lf 13355835527)) (node (lf 15906218149) (lf 8264916047727113371672) (lf 15906218149) (lf 15906218149)) (node (lf 14698586323) (lf 8486403096093294919738) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 9530114062) (lf 2007157) (lf 2007157))) (node (node (lf 945853788618670227) (lf 1035935128356700206) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 417811) (lf 9150359765465805717532) (lf 417811) (lf 417811)) (node (lf 14967070875) (lf 1144052859924365436) (lf 14967070875) (lf 14967070875)) (node (lf 16980484317) (lf 122056797306916) (lf 16980484317) (lf 16980484317))) (node (node (lf 122606352326811) (lf 1144037463741677664) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953542837) (lf 1080958479172468766) (lf 12953542837) (lf 12953542837)) (node (lf 6913040483) (lf 135801497845808) (lf 6913040483) (lf 6913040483)) (node (lf 3457321) (lf 8191345248612301635616) (lf 3457321) (lf 3457321))) (node (node (lf 55528894341157) (lf 1144008873016803372) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 1080973873275011116) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941739) (lf 8191246156226359771144) (lf 1941739) (lf 1941739)) (node (lf 3457381) (lf 8781650085962545086532) (lf 3457381) (lf 3457381)))) (node (node (node (lf 110512261177481) (lf 1026927927893983260) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702695) (lf 8412553050711841521688) (lf 11879702695) (lf 11879702695)) (node (lf 16443416773) (lf 9371846814931498893376) (lf 16443416773) (lf 16443416773)) (node (lf 16980549845) (lf 7305703364793423233038) (lf 16980549845) (lf 16980549845))) (node (node (lf 31338296188937) (lf 1144021519816441908) (lf 31338296188937) (lf 31338296188937)) (node (lf 319511) (lf 8486313007608072929308) (lf 319511) (lf 319511)) (node (lf 123709890928797) (lf 98415686582284) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023841401) (lf 130855037943876) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8191210140627843072142) (lf 702645114417414168) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12148121757) (lf 9297996769550045495326) (lf 12148121757) (lf 12148121757)) (node (lf 15906676933) (lf 122057803939920) (lf 15906676933) (lf 15906676933)) (node (lf 3408183) (lf 8117459195324550135844) (lf 3408183) (lf 3408183))) (node (node (lf 6912598055) (lf 1026930675867746376) (lf 6912598055) (lf 6912598055)) (node (lf 963880284776317062) (lf 9298185928430976794668) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104396091565) (lf 87970325725196) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408249) (lf 1071965571556163654) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335443) (lf 107212988088350) (lf 1335443) (lf 1335443)) (node (lf 11342766217) (lf 1144037460319125600) (lf 11342766217) (lf 11342766217)) (node (lf 1646729) (lf 9150593962542034059310) (lf 1646729) (lf 1646729)) (node (lf 16175194349) (lf 7305703363693911605260) (lf 16175194349) (lf 16175194349))) (node (node (lf 1171471) (lf 878304193193394216) (lf 1171471) (lf 1171471)) (node (lf 35737416605737) (lf 9298275989428408090648) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101255881) (lf 1117024662405972040) (lf 15101255881) (lf 15101255881)) (node (lf 16712114361) (lf 999877191192526862) (lf 16712114361) (lf 16712114361))) (node (node (lf 102815008776339) (lf 954873085252239432) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639541) (lf 9150485866255372320796) (lf 8120639541) (lf 8120639541)) (node (lf 123710025162911) (lf 974928) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326217) (lf 15838740588) (lf 3326217) (lf 3326217))) (node (node (lf 123705863954585) (lf 756691608480841758) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575599) (lf 9298023796645367906344) (lf 12953575599) (lf 12953575599)) (node (lf 16711999717) (lf 8781289765007005958152) (lf 16711999717) (lf 16711999717)) (node (lf 3342661) (lf 8117459201921619902512) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 139651064135806) (lf 13221798021) (lf 13221798021)) (node (lf 128655344124066) (lf 7895909108658213191704) (lf 128655344124066) (lf 128655344124066)) (node (lf 778321) (lf 1080987067951611956) (lf 778321) (lf 778321)) (node (lf 2007251) (lf 1071933684510752780) (lf 2007251) (lf 2007251))) (node (node (lf 97316510998665) (lf 1008913530458210348) (lf 97316510998665) (lf 97316510998665)) (node (lf 132503030833297) (lf 8264898035527627112476) (lf 132503030833297) (lf 132503030833297)) (node (lf 1117015867253227720) (lf 9298194964217533874272) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 68727732019293) (lf 108862389141536) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14832345243) (lf 1144030866671910996) (lf 14832345243) (lf 14832345243)) (node (lf 16711622809) (lf 9298185919634883772444) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329633) (lf 891811143516471332) (lf 70925010329633) (lf 70925010329633)) (node (lf 3359007) (lf 8191237162221244547104) (lf 3359007) (lf 3359007))) (node (node (lf 8265006124671624741008) (lf 1144006673993547816) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953575601) (lf 9372062974519473537064) (lf 12953575601) (lf 12953575601)) (node (lf 16712081577) (lf 720650715760164872) (lf 16712081577) (lf 16712081577)) (node (lf 3490135) (lf 8707755023276515573828) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 1144021517937393688) (lf 1122313) (lf 1122313)) (node (lf 11879686309) (lf 6862972505321892069400) (lf 11879686309) (lf 11879686309)) (node (lf 8043744303020015894674) (lf 9150593969139103825978) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131061) (lf 130851414065166) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838725143) (lf 1144021519413788718) (lf 5838725143) (lf 5838725143)) (node (lf 1466515) (lf 6862972507520915324956) (lf 1466515) (lf 1466515)) (node (lf 1810525) (lf 882780298319126536) (lf 1810525) (lf 1810525)) (node (lf 70927023726655) (lf 108863462883376) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 122606352326799) (lf 1135032463510175844) (lf 122606352326799) (lf 122606352326799)) (node (lf 12550840493) (lf 6641611579735509680158) (lf 12550840493) (lf 12550840493)) (node (lf 1876069) (lf 999906881429028932) (lf 1876069) (lf 1876069)) (node (lf 3440943) (lf 7231916400593078714404) (lf 3440943) (lf 3440943))) (node (node (lf 125905692598437) (lf 963872584503050298) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747322053) (lf 7896161321232462676012) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925347) (lf 999873890375827464) (lf 1925347) (lf 1925347)) (node (lf 3457383) (lf 1062958370958999622) (lf 3457383) (lf 3457383)))) (node (node (node (lf 7379454317793297612932) (lf 1135014318951071772) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403519221927) (lf 9297996766251510611992) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232641372183) (lf 9298167925027583557696) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443416757) (lf 7305793436785970806798) (lf 16443416757) (lf 16443416757))) (node (node (lf 1261038683667218440) (lf 1008913531397734458) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1515687) (lf 8264979100320919928860) (lf 1515687) (lf 1515687)) (node (lf 121510330736797) (lf 12013649934) (lf 121510330736797) (lf 121510330736797)) (node (lf 70927023808577) (lf 129755660517446) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 53328528793629) (lf 756690508969213980) (lf 53328528793629) (lf 53328528793629)) (node (lf 864793395117523100) (lf 9298275992726942973982) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15369543845) (lf 130849870561360) (lf 15369543845) (lf 15369543845)) (node (lf 3522871) (lf 990882084149657636) (lf 3522871) (lf 3522871))) (node (node (lf 11745419427) (lf 1144024266179592264) (lf 11745419427) (lf 11745419427)) (node (lf 1646665) (lf 1144046258291195948) (lf 1646665) (lf 1646665)) (node (lf 9298240007368016167084) (lf 108861046964236) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3506553) (lf 120954869743696) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 129750962896976) (lf 155653)) (node (lf 8486285992611741450374) (lf 1008923973939626070) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1477224663142154308) (lf 9150395804158429397038) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1957999) (lf 9396289548) (lf 1957999) (lf 1957999))) (node (node (lf 147337511018500) (lf 878307491057238046) (lf 147337511018500) (lf 147337511018500)) (node (lf 16040452263) (lf 1080973871932833816) (lf 16040452263) (lf 16040452263)) (node (lf 14430134471) (lf 9298276011418640646208) (lf 14430134471) (lf 14430134471)) (node (lf 974935) (lf 8191246159524894654478) (lf 974935) (lf 974935))) (node (node (lf 10268893321) (lf 1144021520219095098) (lf 10268893321) (lf 10268893321)) (node (lf 1466519) (lf 9297996768450533867548) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811344028) (lf 10335739930) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926620958785) (lf 15838576720) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 53330676293657) (lf 864776900026302492) (lf 53330676293657) (lf 53330676293657)) (node (lf 1135012671294636188) (lf 9297933724652820332584) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 13208400242012121219110) (lf 135804585246814) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506491) (lf 8191345250811324891172) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 107214867136570) (lf 872488965) (lf 872488965)) (node (lf 12416524453) (lf 138554572406908) (lf 12416524453) (lf 12416524453)) (node (lf 1925315) (lf 1135039059170656302) (lf 1925315) (lf 1925315)) (node (lf 1007733) (lf 882782498147827724) (lf 1007733) (lf 1007733))) (node (node (lf 86871083442310) (lf 1008913530189774888) (lf 86871083442310) (lf 86871083442310)) (node (lf 97318524526737) (lf 7895918118056491204636) (lf 97318524526737) (lf 97318524526737)) (node (lf 16711868569) (lf 9372081006510169096264) (lf 16711868569) (lf 16711868569)) (node (lf 8523833403) (lf 96767358402586) (lf 8523833403) (lf 8523833403))) (node (node (lf 981886983952621714) (lf 131954818703432) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120639529) (lf 9298113862040845713436) (lf 8120639529) (lf 8120639529)) (node (lf 1144037465621479638) (lf 15839158380) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3293453) (lf 8117450182627737239578) (lf 3293453) (lf 3293453))) (node (node (lf 106113677893785) (lf 1008893187614048286) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325179) (lf 8412724196293774934056) (lf 17114325179) (lf 17114325179)) (node (lf 16175128745) (lf 107761266884616) (lf 16175128745) (lf 16175128745)) (node (lf 3211601) (lf 990888681219424304) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4764803079) (lf 878297595049787416) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 9297861658262689251352) (lf 59926403915789) (lf 59926403915789)) (node (lf 581647) (lf 9298185932829023305780) (lf 581647) (lf 581647)) (node (lf 2056419) (lf 8781650055176219508748) (lf 2056419) (lf 2056419))) (node (node (lf 792721505079378060) (lf 1144021519279570988) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 7084346957107568115856) (lf 9297915703657241051164) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1117015867118911640) (lf 9372063005305799114848) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 14020088513050675347548) (lf 130852622024736) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 990879889489084556) (lf 1135024766928781398) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11585104751532957909018) (lf 1144046257217454108) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12986944728738600452128) (lf 1112511164757819428) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211553) (lf 8117459193125526880288) (lf 3211553) (lf 3211553))) (node (node (lf 15235063971) (lf 954857688666898476) (lf 15235063971) (lf 15235063971)) (node (lf 106115288670369) (lf 9150422824656682041388) (lf 106115288670369) (lf 106115288670369)) (node (lf 1080990369708572840) (lf 7231916385199915925512) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3318163) (lf 1062957271447371844) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205152082650513412) (lf 878300893853155356) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15906218149) (lf 8264952076524132401176) (lf 15906218149) (lf 15906218149)) (node (lf 1531287651155091538) (lf 9298194943326812946490) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 7852564533) (lf 720654014295048206) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429642899) (lf 963877534721294388) (lf 14429642899) (lf 14429642899)) (node (lf 11363716797751741530148) (lf 1080959578549895196) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1567320846489067604) (lf 1112497968739041288) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 140204578693311) (lf 130853695766576) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 122606218076303) (lf 1144040762276560998) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980074653) (lf 9150395795362336374814) (lf 16980074653) (lf 16980074653)) (node (lf 13134604257418382426148) (lf 1112511167039520838) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375413) (lf 7305793448880598712356) (lf 3375413) (lf 3375413))) (node (node (lf 8412490009117514285188) (lf 900825488254632000) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 9371900847131911159852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 200118431940652) (lf 990866693402886152) (lf 200118431940652) (lf 200118431940652)) (node (lf 3285391) (lf 8781641079862801956934) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 999920072146010204) (lf 1106053)) (node (lf 89462576903014139050622984) (lf 1135024763506229334) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 110514274869385) (lf 9150449847353957941294) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203907735727) (lf 7231844329804901122060) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112711552868493) (lf 1026927928028200990) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384938639) (lf 1080987066072563736) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430036119) (lf 9371909869724328706120) (lf 14430036119) (lf 14430036119)) (node (lf 2023639) (lf 999877188910710798) (lf 2023639) (lf 2023639))) (node (node (lf 12416393353) (lf 1008913531800387648) (lf 12416393353) (lf 12416393353)) (node (lf 2023591) (lf 1080969474154692636) (lf 2023591) (lf 2023591)) (node (lf 1826911) (lf 16577331248) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 129757136912476) (lf 3416479) (lf 3416479))) (node (node (lf 10625756967207516225560) (lf 1008892088102420508) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362592287) (lf 8412553059507934543912) (lf 4362592287) (lf 4362592287)) (node (lf 15504007367) (lf 630578719991365640) (lf 15504007367) (lf 15504007367)) (node (lf 3408193) (lf 7305793455477668479024) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 117660831580246) (lf 4630618117) (lf 4630618117)) (node (lf 12416524425) (lf 1144052853481914492) (lf 12416524425) (lf 12416524425)) (node (lf 15906480325) (lf 8264979113515059462196) (lf 15906480325) (lf 15906480325)) (node (lf 1007699) (lf 891789697402585100) (lf 1007699) (lf 1007699))) (node (node (lf 79724190736521) (lf 1116999921246863400) (lf 79724190736521) (lf 79724190736521)) (node (lf 132503030849705) (lf 9371657643955939688476) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711852233) (lf 9298185950421209350228) (lf 16711852233) (lf 16711852233)) (node (lf 16980598971) (lf 120956614574106) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237069837) (lf 963886881576763476) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622745) (lf 8486511165991677591580) (lf 12416622745) (lf 12416622745)) (node (lf 1144036915530088606) (lf 882803943993278496) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3473689) (lf 7231862355198526914592) (lf 3473689) (lf 3473689))) (node (node (lf 123708011454621) (lf 1144001176435408926) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 9371954888128416448552) (lf 1581121) (lf 1581121)) (node (lf 16712081637) (lf 129751499767816) (lf 16712081637) (lf 16712081637)) (node (lf 3424597) (lf 8191345257408394657840) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355786375) (lf 900827138058944536) (lf 13355786375) (lf 13355786375)) (node (lf 15906250925) (lf 9150296712871999160344) (lf 15906250925) (lf 15906250925)) (node (lf 184724396580936) (lf 9150449853951027707962) (lf 184724396580936) (lf 184724396580936)) (node (lf 1859763) (lf 96766553096206) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 954870335063883822) (lf 10403111059) (lf 10403111059)) (node (lf 434227) (lf 7822194192156302082076) (lf 434227) (lf 434227)) (node (lf 14832853147) (lf 9372081021903331885156) (lf 14832853147) (lf 14832853147)) (node (lf 139104664527069) (lf 108862657576996) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86441664369572614550798358) (lf 131956429316192) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2056379) (lf 6346436652957855711262) (lf 2056379) (lf 2056379)) (node (lf 15101321377) (lf 1112496871911751728) (lf 15101321377) (lf 15101321377)) (node (lf 3309861) (lf 999887084515360800) (lf 3309861) (lf 3309861))) (node (node (lf 29140078370853) (lf 131952939237420) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 9150449846254446313516) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 8117450172732132589576) (lf 16040960235) (lf 16040960235)) (node (lf 3375461) (lf 8707854102468317904964) (lf 3375461) (lf 3375461)))) (node (node (node (lf 84122371432581) (lf 954870333855924252) (lf 84122371432581) (lf 84122371432581)) (node (lf 11142112670088899641358) (lf 7822257240352062128152) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 121510330785989) (lf 8265042170506912530496) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114389) (lf 738668409583337486) (lf 16712114389) (lf 16712114389))) (node (node (lf 7895918115861830975622) (lf 131954483036212) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516153) (lf 6862999529118679597084) (lf 516153) (lf 516153)) (node (lf 12839492374438441811996) (lf 16577036300) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1148555360443547838) (lf 120959433146436) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8191075032088930599054) (lf 1135043458626453624) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953428125) (lf 8412553054010376405022) (lf 12953428125) (lf 12953428125)) (node (lf 15369789605) (lf 108863664685126) (lf 15369789605) (lf 15369789605)) (node (lf 3506485) (lf 8707745998485074772004) (lf 3506485) (lf 3506485))) (node (node (lf 1368103) (lf 1135012668878323776) (lf 1368103) (lf 1368103)) (node (lf 6912811079) (lf 9298167914032467279916) (lf 6912811079) (lf 6912811079)) (node (lf 139104396091621) (lf 8190993956846249820172) (lf 139104396091621) (lf 139104396091621)) (node (lf 3539315) (lf 999907977518104646) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1204359) (lf 3342721) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 131956428898400) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646789) (lf 9298113871936450363438) (lf 1646789) (lf 1646789)) (node (lf 1144046262788374702) (lf 738667310071709708) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 918828891648401540) (lf 1144021518340046878) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941189365801) (lf 1117024659184746520) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101255893) (lf 9371954905720602493000) (lf 15101255893) (lf 15101255893)) (node (lf 1693419988264583224) (lf 8781641049076476379150) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1270031589472165906) (lf 1116999922857476160) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 4362543157) (lf 8265042150715703230492) (lf 4362543157) (lf 4362543157)) (node (lf 69825364418591) (lf 16577511494) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211529) (lf 130856782774366) (lf 3211529) (lf 3211529))) (node (node (lf 123705863954589) (lf 1116978479159509020) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341883) (lf 8265006128515753967656) (lf 8523341883) (lf 8523341883)) (node (lf 131407143297191) (lf 639585919246123016) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227973) (lf 8707746005082144538672) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 16107724944) (lf 13221568645) (lf 13221568645)) (node (lf 128654538801314) (lf 6641530511643681980440) (lf 128654538801314) (lf 128654538801314)) (node (lf 15906480269) (lf 9297996781644673400884) (lf 15906480269) (lf 15906480269)) (node (lf 2023669) (lf 990868890010124300) (lf 2023669) (lf 2023669))) (node (node (lf 97316511015049) (lf 878307491996762156) (lf 97316511015049) (lf 97316511015049)) (node (lf 132503030833321) (lf 6862945485923151052828) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101141145) (lf 9150621006130030886998) (lf 15101141145) (lf 15101141145)) (node (lf 9372081034554964132026) (lf 90170691190816) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10805813403) (lf 131955624009812) (lf 10805813403) (lf 10805813403)) (node (lf 16711688377) (lf 9371954881531346681884) (lf 16711688377) (lf 16711688377)) (node (lf 53332690051105) (lf 98417028759584) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195163) (lf 8117360113933724549152) (lf 3195163) (lf 3195163))) (node (node (lf 123708011454609) (lf 1008898685172187176) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862469153) (lf 1135039058768003112) (lf 70922862469153) (lf 70922862469153)) (node (lf 16711983273) (lf 7305631303900850290696) (lf 16711983273) (lf 16711983273)) (node (lf 3408215) (lf 891820483728162884) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13355901063) (lf 131954482806808) (lf 13355901063) (lf 13355901063)) (node (lf 1417357) (lf 1080958478769815576) (lf 1417357) (lf 1417357)) (node (lf 14295916691) (lf 1080973874214535226) (lf 14295916691) (lf 14295916691)) (node (lf 8389599349) (lf 120955809267726) (lf 8389599349) (lf 8389599349))) (node (node (lf 1237015) (lf 131954482987054) (lf 1237015) (lf 1237015)) (node (lf 1482931) (lf 9297933718055750565916) (lf 1482931) (lf 1482931)) (node (lf 14698569883) (lf 9372081032898448162936) (lf 14698569883) (lf 14698569883)) (node (lf 1139548161054703836) (lf 129753378816036) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88521357582479) (lf 1035953271707844708) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953542829) (lf 9150359766565317345310) (lf 12953542829) (lf 12953542829)) (node (lf 15772475619) (lf 1112497972765573188) (lf 15772475619) (lf 15772475619)) (node (lf 3522857) (lf 990879887542419488) (lf 3522857) (lf 3522857))) (node (node (lf 88255274378863047984037892) (lf 131953073455150) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1459212463588810756) (lf 9150485875051465343020) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16040943843) (lf 8707754990291166740488) (lf 16040943843) (lf 16040943843)) (node (lf 3539301) (lf 999906878006476868) (lf 3539301) (lf 3539301)))) (node (node (node (lf 6198790635083801870468) (lf 1035935127148740636) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819243183) (lf 8486340027006813945880) (lf 12819243183) (lf 12819243183)) (node (lf 134705007206597) (lf 9298113881832055013440) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549813) (lf 792711605111881742) (lf 16980549813) (lf 16980549813))) (node (node (lf 10330428900450345598984) (lf 878307492936286266) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 93696104730989123072213014) (lf 1080962877084827676) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218701) (lf 135799081926668) (lf 139103322218701) (lf 139103322218701)) (node (lf 70927023841377) (lf 13288210502) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1318945) (lf 864774701003046936) (lf 1318945) (lf 1318945)) (node (lf 16980025517) (lf 9371846796239801221150) (lf 16980025517) (lf 16980025517)) (node (lf 15906676901) (lf 129754385449040) (lf 15906676901) (lf 15906676901)) (node (lf 3424567) (lf 8707755005684329529380) (lf 3424567) (lf 3424567))) (node (node (lf 11342766243) (lf 131954818285640) (lf 11342766243) (lf 11342766243)) (node (lf 1035937878814244998) (lf 9371972904725949218860) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507057627309) (lf 90169349013516) (lf 132507057627309) (lf 132507057627309)) (node (lf 3424633) (lf 999920069864292432) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597587) (lf 107213659177000) (lf 1597587) (lf 1597587)) (node (lf 101716705222821) (lf 1117018061578109028) (lf 101716705222821) (lf 101716705222821)) (node (lf 1679555) (lf 9298167915131978907694) (lf 1679555) (lf 1679555)) (node (lf 132507192107185) (lf 792710505600253964) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 87420906365063) (lf 878307491728326696) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369121227842879528) (lf 9372062965723380514840) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711950551) (lf 1135039060915486792) (lf 16711950551) (lf 16711950551)) (node (lf 2039993) (lf 8781713106670514438158) (lf 2039993) (lf 2039993))) (node (node (lf 837756402579759250) (lf 963880284506996808) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362543145) (lf 9298059818845317169180) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862815) (lf 2023504) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178765) (lf 7305649328194964455450) (lf 3178765) (lf 3178765))) (node (node (lf 106113677910161) (lf 774706006990356510) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575583) (lf 9371810772940340330536) (lf 12953575583) (lf 12953575583)) (node (lf 15504023753) (lf 639585922467348488) (lf 15504023753) (lf 15504023753)) (node (lf 3375433) (lf 8191246178216592326704) (lf 3375433) (lf 3375433)))) (node (node (node (lf 882795696314450053) (lf 878287699444989976) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1417261) (lf 8264843990133075312664) (lf 1417261) (lf 1417261)) (node (lf 909393) (lf 9150593965840568942644) (lf 909393) (lf 909393)) (node (lf 2007219) (lf 76974404534284) (lf 2007219) (lf 2007219))) (node (node (lf 97317584773261) (lf 1026927928967725100) (lf 97317584773261) (lf 97317584773261)) (node (lf 106114751733905) (lf 8412471988117571960860) (lf 106114751733905) (lf 106114751733905)) (node (lf 1008923978503880856) (lf 1117024664016584800) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70926889558109) (lf 10738073632) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10805813389) (lf 1008923977362178134) (lf 10805813389) (lf 10805813389)) (node (lf 9150449853405299277976) (lf 9150620974244193681436) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010313297) (lf 1112497970618089508) (lf 70925010313297) (lf 70925010313297)) (node (lf 3408159) (lf 8707745996286051516448) (lf 3408159) (lf 3408159))) (node (node (lf 8265006124671490523280) (lf 810742500590780460) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12953575585) (lf 9372080988917983051816) (lf 12953575585) (lf 12953575585)) (node (lf 16174882985) (lf 7231862342004387381256) (lf 16174882985) (lf 16174882985)) (node (lf 3178845) (lf 8781541999571487998020) (lf 3178845) (lf 3178845)))) (node (node (node (lf 40133852209157) (lf 878288799225069596) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390243469) (lf 8264925054926368129048) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 8486529196882861523002) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 7305604285601620901902) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671562903) (lf 878304193998700596) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 7379481341585722294300) (lf 1482805) (lf 1482805)) (node (lf 68725987057749) (lf 882803942382665736) (lf 68725987057749) (lf 68725987057749)) (node (lf 70927023595583) (lf 11811815472) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 122608365609119) (lf 1144039662764933220) (lf 122608365609119) (lf 122608365609119)) (node (lf 12550840477) (lf 7895990176750040891422) (lf 12550840477) (lf 12550840477)) (node (lf 59930162520133) (lf 108863664291910) (lf 59930162520133) (lf 59930162520133)) (node (lf 3457327) (lf 7305703376888051138596) (lf 3457327) (lf 3457327))) (node (node (lf 125906229469349) (lf 1008908580776837178) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377247941) (lf 8265096202707324796972) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056427) (lf 1062924286098538504) (lf 2056427) (lf 2056427)) (node (lf 3539303) (lf 1071965570347958342) (lf 3539303) (lf 3539303)))) (node (node (node (lf 7379454317793767399558) (lf 1144021518205829148) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 105015240155279) (lf 8265006119719660945432) (lf 105015240155279) (lf 105015240155279)) (node (lf 12618104422856248672278) (lf 9371954901322555981888) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040562678857908) (lf 8191237152325639897102) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10330428900450345598984) (lf 1026927929907249210) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515671) (lf 8412553052910864777244) (lf 1515671) (lf 1515671)) (node (lf 139103053717661) (lf 891811142040076302) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023611969) (lf 130855172161606) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 35736342749209) (lf 774704907478728732) (lf 35736342749209) (lf 35736342749209)) (node (lf 1135012671697354924) (lf 6862963506918730334248) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 134706081079493) (lf 135805658841168) (lf 134706081079493) (lf 134706081079493)) (node (lf 3359035) (lf 999889283538616356) (lf 3359035) (lf 3359035))) (node (node (lf 15503515811) (lf 1008922874427998292) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453701) (lf 9298276000423524368428) (lf 44535120453701) (lf 44535120453701)) (node (lf 8855504637150434525356) (lf 9395896332) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3539321) (lf 1062971565098647632) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155655) (lf 3416479) (lf 130850474541136) (lf 155655)) (node (lf 1384489) (lf 1026938372449140822) (lf 1384489) (lf 1384489)) (node (lf 1477224663142137864) (lf 8412553062806469427246) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 140203907735787) (lf 693631313797922828) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 147337511141389) (lf 954870333990141982) (lf 147337511141389) (lf 147337511141389)) (node (lf 12819226767) (lf 9371846792941266337816) (lf 12819226767) (lf 12819226767)) (node (lf 14430134423) (lf 9372062987713613070400) (lf 14430134423) (lf 14430134423)) (node (lf 2040055) (lf 8707754993589701623822) (lf 2040055) (lf 2040055))) (node (node (lf 101715631349897) (lf 900827140743299136) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564839) (lf 9371783744745506291740) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811278492) (lf 16577151002) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 14167680482238421270592) (lf 15972810832) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 10625612834976808796184) (lf 900805697045331996) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1564735) (lf 9371720700947792756776) (lf 1564735) (lf 1564735)) (node (lf 13208400238163494748198) (lf 5239505895649074839560) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3522875) (lf 8707854084876131860516) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 107215269789760) (lf 2483101701) (lf 2483101701)) (node (lf 11342749833) (lf 139654084034686) (lf 11342749833) (lf 11342749833)) (node (lf 1925339) (lf 9298276001523035996206) (lf 1925339) (lf 1925339)) (node (lf 958563) (lf 8117450174931155845132) (lf 958563) (lf 958563))) (node (node (lf 95667176464518) (lf 1026927928699289640) (lf 95667176464518) (lf 95667176464518)) (node (lf 132503030849709) (lf 8264852999531353325596) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101239497) (lf 8412724220483030745172) (lf 15101239497) (lf 15101239497)) (node (lf 17114833147) (lf 107762474844186) (lf 17114833147) (lf 17114833147))) (node (node (lf 1286173) (lf 1117002671837872200) (lf 1286173) (lf 1286173)) (node (lf 8120639513) (lf 8265105201110486532124) (lf 8120639513) (lf 8120639513)) (node (lf 1008928926708973726) (lf 16577822828) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3326221) (lf 8781532969282489057306) (lf 3326221) (lf 3326221))) (node (node (lf 123705863938201) (lf 131951999713310) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819226783) (lf 1080987067146305576) (lf 12819226783) (lf 12819226783)) (node (lf 16711999689) (lf 108860778528776) (lf 16711999689) (lf 16711999689)) (node (lf 3244369) (lf 999895880608383024) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9597689991) (lf 878300893584719896) (lf 9597689991) (lf 9597689991)) (node (lf 11879686309) (lf 6641539518842936737816) (lf 11879686309) (lf 11879686309)) (node (lf 909407) (lf 9150620987438333214772) (lf 909407) (lf 909407)) (node (lf 2056403) (lf 8781713105571002810380) (lf 2056403) (lf 2056403))) (node (node (lf 792721505079378056) (lf 878300895061114926) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 8855301943827497320616) (lf 9371702679952213475356) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967087323) (lf 9372081019704308629600) (lf 14967087323) (lf 14967087323)) (node (lf 139105067180253) (lf 10738466848) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1302559) (lf 1144031966183538774) (lf 1302559) (lf 1302559)) (node (lf 1414197357163462682) (lf 9298275991627431346204) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 12987084341976450695200) (lf 1062947929356861476) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3277089) (lf 8191246169420499304480) (lf 3277089) (lf 3277089))) (node (node (lf 1368227) (lf 963864887921655852) (lf 1368227) (lf 1368227)) (node (lf 869299194036617376) (lf 9297996777246626889772) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1117019166727536808) (lf 7305703361494888349704) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3440993) (lf 1071964470836330564) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740205152083657170950) (lf 878304192388087836) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 130303739076749) (lf 9150395792063801491480) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531287651155091524) (lf 1117024661466447930) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 7852433461) (lf 6493992582353198022670) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546503) (lf 1008913530995081268) (lf 10671546503) (lf 10671546503)) (node (lf 12416622757) (lf 9150368772665060474908) (lf 12416622757) (lf 12416622757)) (node (lf 1567305453124878364) (lf 98415418146824) (lf 1567305453124878364) (lf 1567305453124878364)) (node (lf 140203773386943) (lf 11812208688) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122606218043535) (lf 136355549569144) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953493677) (lf 9297969747952281223198) (lf 12953493677) (lf 12953493677)) (node (lf 13134604253569890156580) (lf 1062958375723958342) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391797) (lf 882795692287361060) (lf 3391797) (lf 3391797))) (node (node (lf 8412526037914533249156) (lf 1008911879311720512) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 9150548925446248644652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 200119438647340) (lf 8781650052977196253192) (lf 200119438647340) (lf 200119438647340)) (node (lf 3482023) (lf 990900778263347270) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 8781713150650979549278) (lf 1204357)) (node (lf 10920724719606218145828) (lf 1144031962760986710) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1646791) (lf 9298023799943902789678) (lf 1646791) (lf 1646791)) (node (lf 140203773452463) (lf 7305631306099873546252) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552966797) (lf 131954482855966) (lf 112711552966797) (lf 112711552966797)) (node (lf 131404458745999) (lf 9150593950447406153752) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609976631495) (lf 8486511190180933402696) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 1071934784022380558) (lf 2039929) (lf 2039929))) (node (node (lf 828750302635278472) (lf 1026927930309902400) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023575) (lf 9150449837458353291292) (lf 2023575) (lf 2023575)) (node (lf 69825498701911) (lf 13154803780) (lf 69825498701911) (lf 69825498701911)) (node (lf 3514795) (lf 130856648556636) (lf 3514795) (lf 3514795))) (node (node (lf 10625756967207516209176) (lf 1026906486611935260) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523358271) (lf 8486340035802906968104) (lf 8523358271) (lf 8523358271)) (node (lf 16040911047) (lf 78074452492296) (lf 16040911047) (lf 16040911047)) (node (lf 3522881) (lf 882802289357127728) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 123158389719136) (lf 4630814725) (lf 4630814725)) (node (lf 6789194545579406164104) (lf 5829873772398985314328) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13758931085) (lf 8412553066105004310580) (lf 13758931085) (lf 13758931085)) (node (lf 1007667) (lf 8191246158425383026700) (lf 1007667) (lf 1007667))) (node (node (lf 88520417992845) (lf 1135014319756378152) (lf 88520417992845) (lf 88520417992845)) (node (lf 106114751783057) (lf 6346436651858344083484) (lf 106114751783057) (lf 106114751783057)) (node (lf 14295834777) (lf 1135039061720793172) (lf 14295834777) (lf 14295834777)) (node (lf 17114816747) (lf 129752707727386) (lf 17114816747) (lf 17114816747))) (node (node (lf 51129505521677) (lf 1008922877850550356) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622837) (lf 1080987066340999196) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 1112496870838009888) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 7305649331493499338784) (lf 3490073) (lf 3490073))) (node (node (lf 106113677861009) (lf 774711504548495400) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738356162593) (lf 9298185926231953539112) (lf 35738356162593) (lf 35738356162593)) (node (lf 16175112393) (lf 130851011411976) (lf 16175112393) (lf 16175112393)) (node (lf 3490133) (lf 8781641067768174051376) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10134610055) (lf 954870333587488792) (lf 10134610055) (lf 10134610055)) (node (lf 1417381) (lf 9297870665461944008728) (lf 1417381) (lf 1417381)) (node (lf 5839167571) (lf 9298023806540972556346) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 107761669537806) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 1008913530592428078) (lf 14161207443) (lf 14161207443)) (node (lf 483379) (lf 8264916049926136627228) (lf 483379) (lf 483379)) (node (lf 14967070931) (lf 1135043461646352504) (lf 14967070931) (lf 14967070931)) (node (lf 16980549869) (lf 11006509092) (lf 16980549869) (lf 16980549869))) (node (node (lf 86441664369572614550765582) (lf 1117015865977405536) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16845856923) (lf 6862945487022662680606) (lf 16845856923) (lf 16845856923)) (node (lf 15101304993) (lf 1112497971423395888) (lf 15101304993) (lf 15101304993)) (node (lf 3375401) (lf 1071944679627030560) (lf 3375401) (lf 3375401))) (node (node (lf 55528357437477) (lf 1116987275252531244) (lf 55528357437477) (lf 55528357437477)) (node (lf 1859779) (lf 9298023798844391161900) (lf 1859779) (lf 1859779)) (node (lf 15906726115) (lf 891787498379329544) (lf 15906726115) (lf 15906726115)) (node (lf 3391845) (lf 990899678751719492) (lf 3391845) (lf 3391845)))) (node (node (node (lf 92919001391241) (lf 963877533110681628) (lf 92919001391241) (lf 92919001391241)) (node (lf 11142328850567662002214) (lf 7896044216647034552344) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14832804037) (lf 1080973874617188416) (lf 14832804037) (lf 14832804037)) (node (lf 16712114357) (lf 8191093037137563779086) (lf 16712114357) (lf 16712114357))) (node (node (lf 1253401) (lf 1116999922052169780) (lf 1253401) (lf 1253401)) (node (lf 466983) (lf 8264952078723155656732) (lf 466983) (lf 466983)) (node (lf 123709890928845) (lf 891811141905858572) (lf 123709890928845) (lf 123709890928845)) (node (lf 1148553160883421374) (lf 122058944790596) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8191210140627843104918) (lf 1144050657881211000) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980123821) (lf 8486340030305348829214) (lf 16980123821) (lf 16980123821)) (node (lf 130307497681093) (lf 135802974634054) (lf 130307497681093) (lf 130307497681093)) (node (lf 3522869) (lf 8781532974780047196196) (lf 3522869) (lf 3522869))) (node (node (lf 3154452519) (lf 1144019868133081152) (lf 3154452519) (lf 3154452519)) (node (lf 56630687899719) (lf 9371954890327439704108) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507057823917) (lf 8781289767206029213708) (lf 132507057823917) (lf 132507057823917)) (node (lf 3252619) (lf 8781713137456840015942) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335431) (lf 107212585435160) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 1117015862554853472) (lf 11342766245) (lf 11342766245)) (node (lf 13490495625) (lf 8412724199592309817390) (lf 13490495625) (lf 13490495625)) (node (lf 1144046262788341934) (lf 8117306059743079727116) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 918828892453732493) (lf 878296496611885096) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 35737416622125) (lf 1135039057694261272) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711868629) (lf 9371972920119112007752) (lf 16711868629) (lf 16711868629)) (node (lf 1693423836756623416) (lf 8707863079980758712334) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1270046982769180699) (lf 1135014321366990912) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 3825639465) (lf 8486403079600620503068) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862875) (lf 655411) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227913) (lf 14899216478) (lf 3227913) (lf 3227913))) (node (node (lf 88521357598865) (lf 1134992877669023772) (lf 88521357598865) (lf 88521357598865)) (node (lf 4228243487) (lf 1080969474959999016) (lf 4228243487) (lf 4228243487)) (node (lf 9076870067985174806694) (lf 8117206978352254140424) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260741) (lf 8781532981377116962864) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074117765) (lf 136352529252472) (lf 11074117765) (lf 11074117765)) (node (lf 128655344124076) (lf 6862891440528599253016) (lf 128655344124076) (lf 128655344124076)) (node (lf 1062970472097415308) (lf 9371846808334429126708) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056437) (lf 999876089399083020) (lf 2056437) (lf 2056437))) (node (node (lf 97317584773263) (lf 900827139401121836) (lf 97317584773263) (lf 97317584773263)) (node (lf 106114751766673) (lf 7084306414808068325404) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950489) (lf 9150612004428334268512) (lf 16711950489) (lf 16711950489)) (node (lf 2072701) (lf 96767761055776) (lf 2072701) (lf 2072701))) (node (node (lf 10537361549) (lf 1117009268907638868) (lf 10537361549) (lf 10537361549)) (node (lf 12416524441) (lf 8486529180390187106332) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329681) (lf 882803944261713956) (lf 70925010329681) (lf 70925010329681)) (node (lf 3244315) (lf 882793493264105504) (lf 3244315) (lf 3244315))) (node (node (lf 8264866511433774596240) (lf 131952670801960) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 11806208975238511067168) (lf 1144046258022760488) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15369576617) (lf 8117288043145546956808) (lf 15369576617) (lf 15369576617)) (node (lf 3424599) (lf 8117459212916736180292) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13356032135) (lf 1116999920173121560) (lf 13356032135) (lf 13356032135)) (node (lf 1941677) (lf 9150359763266782461976) (lf 1941677) (lf 1941677)) (node (lf 14698602707) (lf 9371846811632964010042) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 122055320911886) (lf 8121131109) (lf 8121131109))) (node (node (lf 2080579607) (lf 1116999921649516590) (lf 2080579607) (lf 2080579607)) (node (lf 1532083) (lf 9371720694350722990108) (lf 1532083) (lf 1532083)) (node (lf 16846119067) (lf 806222407751811080) (lf 16846119067) (lf 16846119067)) (node (lf 2089087) (lf 130852890460196) (lf 2089087) (lf 2089087))) (node (node (lf 122606352326807) (lf 131956697751652) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953542813) (lf 9297933719155262193694) (lf 12953542813) (lf 12953542813)) (node (lf 15504007331) (lf 107764152664132) (lf 15504007331) (lf 15504007331)) (node (lf 3359023) (lf 8781650066171335786528) (lf 3359023) (lf 3359023))) (node (node (lf 125906229436579) (lf 900818891184865332) (lf 125906229436579) (lf 125906229436579)) (node (lf 1459221259681832964) (lf 9298059827641410191404) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 16846282987) (lf 8781541966586139164680) (lf 16846282987) (lf 16846282987)) (node (lf 3359079) (lf 990900775847329862) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7379382255801213173892) (lf 131954482839580) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702671) (lf 1080966175351324696) (lf 11879702671) (lf 11879702671)) (node (lf 1098999269653364932) (lf 1080987068756918336) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443547861) (lf 8191147080333092323342) (lf 16443547861) (lf 16443547861))) (node (node (lf 1261025489527685128) (lf 900827140340645946) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1515699) (lf 9150395794262824747036) (lf 1515699) (lf 1515699)) (node (lf 123709890863261) (lf 1112510063635562508) (lf 123709890863261) (lf 123709890863261)) (node (lf 70927023841345) (lf 120959567364166) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 18144022470681) (lf 900803498022076440) (lf 18144022470681) (lf 18144022470681)) (node (lf 16980025501) (lf 9298122870339612098590) (lf 16980025501) (lf 16980025501)) (node (lf 16443547845) (lf 135805524607056) (lf 16443547845) (lf 16443547845)) (node (lf 3473719) (lf 8781541981979301953572) (lf 3473719) (lf 3473719))) (node (node (lf 11745435815) (lf 1117002668415320136) (lf 11745435815) (lf 11745435815)) (node (lf 8486466154191170060422) (lf 1117024660526923820) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127590573) (lf 96766418878476) (lf 139104127590573) (lf 139104127590573)) (node (lf 3449251) (lf 1062970465587003472) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597603) (lf 107213927612460) (lf 1597603) (lf 1597603)) (node (lf 97318121808009) (lf 1135032460087623780) (lf 97318121808009) (lf 97318121808009)) (node (lf 1794253) (lf 9371954891426951331886) (lf 1794253) (lf 1794253)) (node (lf 16175194289) (lf 8117360102938608271372) (lf 16175194289) (lf 16175194289))) (node (node (lf 96216999387271) (lf 900827139132686376) (lf 96216999387271) (lf 96216999387271)) (node (lf 1369129474381430828) (lf 9372080980121890029592) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101255833) (lf 1144046260170244168) (lf 15101255833) (lf 15101255833)) (node (lf 2056315) (lf 1071934785230585870) (lf 2056315) (lf 2056315))) (node (node (lf 981871590655615122) (lf 1008916280780783688) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362543129) (lf 9371846795140289593372) (lf 4362543129) (lf 4362543129)) (node (lf 140202699612375) (lf 16577691740) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195149) (lf 738675006653104154) (lf 3195149) (lf 3195149))) (node (node (lf 123705863954577) (lf 837756401773658142) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114341567) (lf 9371846801737359360040) (lf 17114341567) (lf 17114341567)) (node (lf 15504023721) (lf 84671522357256) (lf 15504023721) (lf 15504023721)) (node (lf 3457353) (lf 8707755012281399296048) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1105927) (lf 878288798956634136) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 8486204919017992585240) (lf 26941055082509) (lf 26941055082509)) (node (lf 663567) (lf 9298167918430513791028) (lf 663567) (lf 663567)) (node (lf 2056439) (lf 8191345237617185357836) (lf 2056439) (lf 2056439))) (node (node (lf 97317584773257) (lf 131954482970668) (lf 97317584773257) (lf 97317584773257)) (node (lf 132504104607913) (lf 8486258964412544385052) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117015867253227672) (lf 1135039062526099552) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889492573) (lf 120957017227296) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506840682637) (lf 1026938375871692886) (lf 121506840682637) (lf 121506840682637)) (node (lf 1531963) (lf 9298194926834138529820) (lf 1531963) (lf 1531963)) (node (lf 53332555735073) (lf 98417297195044) (lf 53332555735073) (lf 53332555735073)) (node (lf 3440927) (lf 8781532972581023940640) (lf 3440927) (lf 3440927))) (node (node (lf 1335331) (lf 837764098355052588) (lf 1335331) (lf 1335331)) (node (lf 12953526449) (lf 7822257251347178405932) (lf 12953526449) (lf 12953526449)) (node (lf 16711753897) (lf 7305649318299359805448) (lf 16711753897) (lf 16711753897)) (node (lf 3195229) (lf 891820486949388356) (lf 3195229) (lf 3195229)))) (node (node (node (lf 40134926082057) (lf 878294296783290396) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686285) (lf 9150368770466037219352) (lf 11879686285) (lf 11879686285)) (node (lf 51132995625029) (lf 9150611983537613340730) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566549) (lf 7305631307199385174030) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893319) (lf 878307492533633076) (lf 10268893319) (lf 10268893319)) (node (lf 1387139475112869924) (lf 7895990175650529263644) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 53332555767837) (lf 1112496869227397128) (lf 53332555767837) (lf 53332555767837)) (node (lf 115457138711704186634616894) (lf 120958090969136) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 87421577519247) (lf 131956831969382) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980074677) (lf 8264925058224903012382) (lf 16980074677) (lf 16980074677)) (node (lf 59930162520101) (lf 135802974240838) (lf 59930162520101) (lf 59930162520101)) (node (lf 3211569) (lf 792723699739787300) (lf 3211569) (lf 3211569))) (node (node (lf 125906229436549) (lf 1026922979286351930) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 8412670155297269645356) (lf 117111747289221) (lf 117111747289221)) (node (lf 1941613) (lf 1071931485487497224) (lf 1941613) (lf 1941613)) (node (lf 3195245) (lf 108860241739846) (lf 3195245) (lf 3195245)))) (node (node (node (lf 7379454317793767399556) (lf 878294296917508126) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131404458762415) (lf 1080969473886257176) (lf 131404458762415) (lf 131404458762415)) (node (lf 12618104419007622332438) (lf 1117024661869101120) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 991351) (lf 8781532962685419290638) (lf 991351) (lf 991351))) (node (node (lf 1261038684137005064) (lf 131954483085370) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 2023609) (lf 8486340029205837201436) (lf 2023609) (lf 2023609)) (node (lf 139103053652125) (lf 1112497969141694478) (lf 139103053652125) (lf 139103053652125)) (node (lf 70926889590881) (lf 13288603718) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 53328528793625) (lf 783712106733486108) (lf 53328528793625) (lf 53328528793625)) (node (lf 1135012671697354908) (lf 7822194198753371848744) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 130307497435301) (lf 12013535312) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391803) (lf 1062939679261327396) (lf 3391803) (lf 3391803))) (node (node (lf 11745419399) (lf 1026937272937513044) (lf 11745419399) (lf 11745419399)) (node (lf 40136939708425) (lf 9372062976718496792620) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007368015970476) (lf 120955675049996) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3187075) (lf 1071978764487606352) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286727) (lf 3441021) (lf 8707863122861712195676) (lf 286727)) (node (lf 26940786663433) (lf 131955757809750) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512069) (lf 9150422825756193669166) (lf 13490512069) (lf 13490512069)) (node (lf 140203907735783) (lf 8117261023746805940236) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1206988891270258692) (lf 963877533244899358) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 16040583343) (lf 8265105198911463276568) (lf 16040583343) (lf 16040583343)) (node (lf 14967038151) (lf 9372081002112122585152) (lf 14967038151) (lf 14967038151)) (node (lf 2089207) (lf 8781541969884674048014) (lf 2089207) (lf 2089207))) (node (node (lf 10805780617) (lf 954870336271843392) (lf 10805780617) (lf 10805780617)) (node (lf 1564823) (lf 7379562406379015110684) (lf 1564823) (lf 1564823)) (node (lf 9298154428528259072156) (lf 16577200160) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3162371) (lf 1048656) (lf 3162371) (lf 3162371))) (node (node (lf 10625756950164884652056) (lf 954848892573876252) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592315) (lf 6862999535715749363752) (lf 4362592315) (lf 4362592315)) (node (lf 13208400242012120989734) (lf 7231754255613330292744) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3350935) (lf 8781650068370359042084) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 109964250185800) (lf 4630585349) (lf 4630585349)) (node (lf 12416589993) (lf 1135043455203901560) (lf 12416589993) (lf 12416589993)) (node (lf 128657491853506) (lf 7379535397975390371892) (lf 128657491853506) (lf 128657491853506)) (node (lf 958547) (lf 8191237151226128269324) (lf 958547) (lf 958547))) (node (node (lf 95668115996815) (lf 1035935127954047016) (lf 95668115996815) (lf 95668115996815)) (node (lf 106114751783081) (lf 8486213928416270598172) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711950549) (lf 9298167936022699835476) (lf 16711950549) (lf 16711950549)) (node (lf 16980599019) (lf 108861986488346) (lf 16980599019) (lf 16980599019))) (node (node (lf 18143888236557) (lf 1135017070347386952) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 8486466129995403804700) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621479582) (lf 135800021450778) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3375385) (lf 891797393983979546) (lf 3375385) (lf 3375385))) (node (node (lf 106113677893777) (lf 1116979578671136798) (lf 106113677893777) (lf 106113677893777)) (node (lf 17114325167) (lf 9150593959243499175976) (lf 17114325167) (lf 17114325167)) (node (lf 16711999657) (lf 9127460872) (lf 16711999657) (lf 16711999657)) (node (lf 3375445) (lf 1062946276331094064) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10134560903) (lf 878304192119652376) (lf 10134560903) (lf 10134560903)) (node (lf 1450157) (lf 6862900447727854010392) (lf 1450157) (lf 1450157)) (node (lf 778255) (lf 9298276004821570879540) (lf 778255) (lf 778255)) (node (lf 2056371) (lf 87970459942926) (lf 2056371) (lf 2056371))) (node (node (lf 792721505079361672) (lf 878307492130979886) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8855234388183685070992) (lf 6420241642551826022428) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832853203) (lf 9298276031209849946212) (lf 14832853203) (lf 14832853203)) (node (lf 16980599021) (lf 96768029491236) (lf 16980599021) (lf 16980599021))) (node (node (lf 52229017165851) (lf 1026943873429831776) (lf 52229017165851) (lf 52229017165851)) (node (lf 1564859) (lf 9372062967922403770396) (lf 1564859) (lf 1564859)) (node (lf 15101321437) (lf 1112519960850972708) (lf 15101321437) (lf 15101321437)) (node (lf 3326241) (lf 8781541979780278698016) (lf 3326241) (lf 3326241))) (node (node (lf 1859747) (lf 1008900884195442732) (lf 1859747) (lf 1859747)) (node (lf 1614019) (lf 9371783753541599313964) (lf 1614019) (lf 1614019)) (node (lf 1117024664419893416) (lf 8117360100739585015816) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3490145) (lf 107760730112068) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740205152083657170948) (lf 878307490923020316) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15906218125) (lf 9297969744653746339864) (lf 15906218125) (lf 15906218125)) (node (lf 14832804051) (lf 1135039059975962682) (lf 14832804051) (lf 14832804051)) (node (lf 16980582645) (lf 7231862345302922264590) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429708439) (lf 1026927929504596020) (lf 14429708439) (lf 14429708439)) (node (lf 16443154597) (lf 9297942725255005323292) (lf 16443154597) (lf 16443154597)) (node (lf 1567320846489067548) (lf 135798813491208) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1148555360443678942) (lf 108864805060676) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 122608365592719) (lf 138554572824700) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953493661) (lf 7379535385880762466334) (lf 12953493661) (lf 12953493661)) (node (lf 15906676963) (lf 1112518863621029958) (lf 15906676963) (lf 15906676963)) (node (lf 3424565) (lf 8117450188125295378468) (lf 3424565) (lf 3424565))) (node (node (lf 8412526040113556504708) (lf 131954281414720) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 1080987067414741036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1639378441399468076) (lf 1071931486695702536) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3359091) (lf 8707863110767084290118) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1071978765695696990) (lf 1335429)) (node (lf 10920724715757726105608) (lf 1026943870007279712) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13490512009) (lf 9298059828740921819182) (lf 13490512009) (lf 13490512009)) (node (lf 1144046262788374758) (lf 720652911562194956) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 774704907479523460) (lf 1116999920575774750) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8781505959783715618958) (lf 9298167903037351002136) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976631447) (lf 1080987069293789256) (lf 122609976631447) (lf 122609976631447)) (node (lf 1693423836756623476) (lf 78073916162062) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1269787) (lf 1035935129564659776) (lf 1269787) (lf 1269787)) (node (lf 9076653869361316282518) (lf 9298023790048298139676) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690001951) (lf 16577495108) (lf 53332690001951) (lf 53332690001951)) (node (lf 3547567) (lf 14764998748) (lf 3547567) (lf 3547567))) (node (node (lf 88521357631633) (lf 1035913685866692636) (lf 88521357631633) (lf 88521357631633)) (node (lf 4228341807) (lf 9150422822457658785832) (lf 4228341807) (lf 4228341807)) (node (lf 16040911015) (lf 5903597689503081414664) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 8117450194722365145136) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 125357412974692) (lf 9463472261) (lf 9463472261)) (node (lf 12550791341) (lf 6198808653873847435288) (lf 12550791341) (lf 12550791341)) (node (lf 15906611405) (lf 8486340042399976734772) (lf 15906611405) (lf 15906611405)) (node (lf 811091) (lf 8707754992490189996044) (lf 811091) (lf 811091))) (node (node (lf 97316511015053) (lf 1144021519011135528) (lf 97316511015053) (lf 97316511015053)) (node (lf 132504104607919) (lf 6420223628153316507676) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711852185) (lf 9298276022413756923988) (lf 16711852185) (lf 16711852185)) (node (lf 17114816731) (lf 130852219371546) (lf 17114816731) (lf 17114816731))) (node (node (lf 1279072873855819802) (lf 1026937276360065108) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 12953526441) (lf 9150593952646429409308) (lf 12953526441) (lf 12953526441)) (node (lf 53332690051153) (lf 891811143248035872) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522841) (lf 738678305187987488) (lf 3522841) (lf 3522841))) (node (node (lf 123705863905425) (lf 864783497096069160) (lf 123705863905425) (lf 123705863905425)) (node (lf 70922862583857) (lf 9371972902526925963304) (lf 70922862583857) (lf 70922862583857)) (node (lf 16175112361) (lf 7231817306008113594376) (lf 16175112361) (lf 16175112361)) (node (lf 3539285) (lf 8707863098672456384560) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11208351879) (lf 1008913529116033048) (lf 11208351879) (lf 11208351879)) (node (lf 11611185293) (lf 6862945483724127797272) (lf 11611185293) (lf 11611185293)) (node (lf 14430150867) (lf 8412616119798322495546) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 108861181181966) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161240211) (lf 1026927929101942830) (lf 14161240211) (lf 14161240211)) (node (lf 417827) (lf 1080958479038251036) (lf 417827) (lf 417827)) (node (lf 16846151899) (lf 1144050660901109880) (lf 16846151899) (lf 16846151899)) (node (lf 16980549853) (lf 120957285662756) (lf 16980549853) (lf 16980549853))) (node (node (lf 88521357615247) (lf 1135030264486920288) (lf 88521357615247) (lf 88521357615247)) (node (lf 16845856923) (lf 7822194193255813709854) (lf 16845856923) (lf 16845856923)) (node (lf 123709958095008) (lf 98418102501424) (lf 123709958095008) (lf 123709958095008)) (node (lf 3408169) (lf 87969520812064) (lf 3408169) (lf 3408169))) (node (node (lf 55528894308389) (lf 1135001673762045996) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 9371810775139363586092) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 8117459179931387346952) (lf 16846266603) (lf 16846266603)) (node (lf 3424613) (lf 8707863109667572662340) (lf 3424613) (lf 3424613)))) (node (node (node (lf 110511187435657) (lf 1008913529384468508) (lf 110511187435657) (lf 110511187435657)) (node (lf 91277957943850287122137102) (lf 8264979098121896673304) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443482325) (lf 9298059838636526469184) (lf 16443482325) (lf 16443482325)) (node (lf 16980549861) (lf 8781388847497343172622) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143619768329) (lf 1135014320561684532) (lf 18143619768329) (lf 18143619768329)) (node (lf 466967) (lf 8412526031313100505116) (lf 466967) (lf 466967)) (node (lf 139103322218709) (lf 1112497969007476748) (lf 139103322218709) (lf 139103322218709)) (node (lf 9408965512754617893054) (lf 129755526299716) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191210140627843104910) (lf 1144052856904466556) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16980123805) (lf 9150422816960100646942) (lf 16980123805) (lf 16980123805)) (node (lf 16443613413) (lf 120958292295760) (lf 16443613413) (lf 16443613413)) (node (lf 3359031) (lf 891802891542118436) (lf 3359031) (lf 3359031))) (node (node (lf 6912548903) (lf 1008916277358231624) (lf 6912548903) (lf 6912548903)) (node (lf 1035945575462789314) (lf 9150611975841031946284) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104396091597) (lf 84671790792716) (lf 139104396091597) (lf 139104396091597)) (node (lf 3375481) (lf 1062958372301406278) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597575) (lf 107212853870620) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 1135030261064368224) (lf 11879653543) (lf 11879653543)) (node (lf 13490495625) (lf 1080987067548958766) (lf 13490495625) (lf 13490495625)) (node (lf 1144045712696983726) (lf 7231916387398939181068) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 918828892453707908) (lf 878300894658461736) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 35737416622121) (lf 1144046256949018648) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430150809) (lf 9371981927318366765128) (lf 14430150809) (lf 14430150809)) (node (lf 2040053) (lf 8781650056275731136526) (lf 2040053) (lf 2040053))) (node (node (lf 87421711769747) (lf 1144021520621748288) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825639449) (lf 1080973872201269276) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862871) (lf 1466448) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260681) (lf 130857722298476) (lf 3260681) (lf 3260681))) (node (node (lf 106113677910169) (lf 1144000076923781148) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575611) (lf 9150449844055423057960) (lf 12953575611) (lf 12953575611)) (node (lf 16175128805) (lf 8190993954647226564616) (lf 16175128805) (lf 16175128805)) (node (lf 3293509) (lf 891809488611885104) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221601413) (lf 138551552508028) (lf 13221601413) (lf 13221601413)) (node (lf 128655344107682) (lf 7084252369413516525592) (lf 128655344107682) (lf 128655344107682)) (node (lf 663623) (lf 8265096207105371308084) (lf 663623) (lf 663623)) (node (lf 2007267) (lf 1062926485121794060) (lf 2007267) (lf 2007267))) (node (node (lf 88520417976457) (lf 954870334929666092) (lf 88520417976457) (lf 88520417976457)) (node (lf 132504104607917) (lf 7822176177757792567324) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711753881) (lf 9298185957018279116896) (lf 16711753881) (lf 16711753881)) (node (lf 70926889607277) (lf 107762877497376) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 121506572230797) (lf 1135023667417153620) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711622825) (lf 9150611967044938924060) (lf 16711622825) (lf 16711622825)) (node (lf 53332689952801) (lf 1112496871106445348) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490077) (lf 8117450185926272122912) (lf 3490077) (lf 3490077))) (node (node (lf 8265006124671624773784) (lf 1134999474738790440) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 11806492703664705568800) (lf 9298275998224501112872) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712081609) (lf 8191075019440519381000) (lf 16712081609) (lf 16712081609)) (node (lf 3473751) (lf 8191246189211708604484) (lf 3473751) (lf 3473751)))) (node (node (node (lf 7305658333200028598407) (lf 1135014318682636312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906218125) (lf 9297933715856727310360) (lf 15906218125) (lf 15906218125)) (node (lf 14430134419) (lf 9150548933142830039098) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 129751902421006) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838675991) (lf 1135014320159031342) (lf 5838675991) (lf 5838675991)) (node (lf 1466531) (lf 6641611578635998052380) (lf 1466531) (lf 1466531)) (node (lf 9224371956933029675162) (lf 16577003528) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70927023726687) (lf 107763951239216) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 105014166282383) (lf 1117018065000661092) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980123835) (lf 9371720695450234617886) (lf 16980123835) (lf 16980123835)) (node (lf 8634112179769926238370) (lf 135802840023108) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408175) (lf 999887086797176864) (lf 3408175) (lf 3408175))) (node (node (lf 99517413531813) (lf 1144013271063314484) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459221260487139332) (lf 9371846803936382615596) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1958123) (lf 891787501600555016) (lf 1958123) (lf 1958123)) (node (lf 3408231) (lf 999907975236288582) (lf 3408231) (lf 3408231)))) (node (node (node (lf 7379454313395251101828) (lf 1116999920441557020) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040468655) (lf 9150422813661565763608) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 9150593972437638709312) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 8781442890692871716878) (lf 16443547829) (lf 16443547829))) (node (node (lf 1261038684137005078) (lf 954870335869190202) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1564857) (lf 9297969746852769595420) (lf 1564857) (lf 1564857)) (node (lf 139103322218653) (lf 999897532962947084) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023808609) (lf 122059079008326) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 35736342749213) (lf 711654512695427100) (lf 35736342749213) (lf 35736342749213)) (node (lf 16979959965) (lf 9298167906335885885470) (lf 16979959965) (lf 16979959965)) (node (lf 16443547813) (lf 130849266335795) (lf 16443547813) (lf 16443547813)) (node (lf 3506487) (lf 891802894763343908) (lf 3506487) (lf 3506487))) (node (node (lf 15503532199) (lf 1135017066924834888) (lf 15503532199) (lf 15503532199)) (node (lf 1035945575395639430) (lf 1135039059036438572) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9298240007368016167116) (lf 107761535320076) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3473785) (lf 1071977664975962192) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 873787397950718084) (lf 107214061830190) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879653541) (lf 1144039659342381156) (lf 11879653541) (lf 11879653541)) (node (lf 1925325) (lf 9298185929530488422446) (lf 1925325) (lf 1925325)) (node (lf 16175177905) (lf 8781442889593360089100) (lf 16175177905) (lf 16175177905))) (node (node (lf 96217938927759) (lf 954870334661230632) (lf 96217938927759) (lf 96217938927759)) (node (lf 1369129474381414440) (lf 6641539521041959993372) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16711868617) (lf 9298276015816687157320) (lf 16711868617) (lf 16711868617)) (node (lf 8523849851) (lf 87971265249306) (lf 8523849851) (lf 8523849851))) (node (node (lf 981886983952629915) (lf 1026930679290298440) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120705081) (lf 1080980469271134236) (lf 8120705081) (lf 8120705081)) (node (lf 140202699612319) (lf 14899634270) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244301) (lf 7305703371390492999706) (lf 3244301) (lf 3244301))) (node (node (lf 123708011454623) (lf 900806796556959774) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325103) (lf 8265096200508301541416) (lf 12819325103) (lf 12819325103)) (node (lf 16712081639) (lf 90169080578056) (lf 16712081639) (lf 16712081639)) (node (lf 3539273) (lf 8781541988576371720240) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1006706695) (lf 878294296514854936) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 1080949682676662296) (lf 59926672416805) (lf 59926672416805)) (node (lf 778311) (lf 9371954894725486215220) (lf 778311) (lf 778311)) (node (lf 2023651) (lf 8707854071681992327180) (lf 2023651) (lf 2023651))) (node (node (lf 720655664502898824) (lf 1116999921515298860) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 132503030800529) (lf 1080956280014962716) (lf 132503030800529) (lf 132503030800529)) (node (lf 1117010369560772760) (lf 1144046261780856928) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 14020102025499227619436) (lf 122056528871456) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14832378013) (lf 131955758227542) (lf 14832378013) (lf 14832378013)) (node (lf 1414164371814629402) (lf 1117024659453181980) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 70925010313249) (lf 135800692539428) (lf 70925010313249) (lf 70925010313249)) (node (lf 3490079) (lf 882793496485330976) (lf 3490079) (lf 3490079))) (node (node (lf 11208532131) (lf 864785696119324716) (lf 11208532131) (lf 11208532131)) (node (lf 12953526433) (lf 8412553061706957799468) (lf 12953526433) (lf 12953526433)) (node (lf 1117024664420122824) (lf 738665111048454152) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3277149) (lf 990899676335702084) (lf 3277149) (lf 3277149)))) (node (node (node (lf 9740061028098481635332) (lf 878296495806578716) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15906250925) (lf 9297942723055982067736) (lf 15906250925) (lf 15906250925)) (node (lf 64327672045637) (lf 9298185936127558189114) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566517) (lf 8191075022739054264334) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429659287) (lf 900827139937992756) (lf 14429659287) (lf 14429659287)) (node (lf 11363716797751741530148) (lf 8412499009715336232988) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725987057693) (lf 891787497708085256) (lf 68725987057693) (lf 68725987057693)) (node (lf 140204578824415) (lf 122057602613296) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122606218076311) (lf 1117019164512288870) (lf 122606218076311) (lf 122606218076311)) (node (lf 12550774941) (lf 6862999530218191224862) (lf 12550774941) (lf 12550774941)) (node (lf 59930162274341) (lf 990900781685899334) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309873) (lf 8117360116132747804708) (lf 3309873) (lf 3309873))) (node (node (lf 6641602578041397330052) (lf 1116994971833925690) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172896167502018) (lf 9150539918246993887276) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 68726792429613) (lf 74775381278728) (lf 68726792429613) (lf 68726792429613)) (node (lf 3244397) (lf 8191345269503022563398) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1155085) (lf 878300893987373086) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 9298023787849274884120) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104422856248573974) (lf 1135039060378615872) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1040503) (lf 891790796914212878) (lf 1040503) (lf 1040503))) (node (node (lf 88520954929289) (lf 1116999922454822970) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564851) (lf 1080966175619760156) (lf 1564851) (lf 1564851)) (node (lf 9298167940976811344076) (lf 98415820800014) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889590849) (lf 14764703824) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 35736342732825) (lf 810733704497758236) (lf 35736342732825) (lf 35736342732825)) (node (lf 1135012671697289372) (lf 8412490009113151242280) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 9003074083391570215076) (lf 16576938064) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440955) (lf 1071946878650286116) (lf 3440955) (lf 3440955))) (node (node (lf 15503581351) (lf 1117009265485086804) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453641) (lf 9372080991117006307372) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298226494919463764140) (lf 129751768203276) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3219847) (lf 122054381387856) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p31116 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c38ec7ff0e39469e1e58426a34b0f1c01c83e28fc7242c48b86f712251efe3df87e30f29450e3059142a347004c05151a18d5e1baa8cfcbb717521bdc5dd519d850a0c3a8cdc53f09cd466614485d70465465e2ed864ea32b093c8c9c1c1046d46462eb82348ec31e1c3b0518f889e193a3f4c7e90c6146360098122a31700540f151778512175c8bb473f8f921cfa8c4c269028a44ea8c3c4431ca1019e8c2864e80cb0f1c214913e8003019c0008064831b1d140c647c58fe61f123dac7f50f6946161e685d9084d460e2ed85d90c9d460602280ab014945fe1449144a1cb1314872517d808a00bc05580768e8f1e1c3a3517b884e45e62ea85d30c9d45de11c9175802a02a28b9c3c7006610541f15171802a08e28b7c29d031209a40a280a8a2db3fa47ed84451fad3fa621d84391fd145ae26785d5084d45a600d8426a2cf134408f5165838e08e28b1c6e50a4d458642d819b10cd457e1e6864ea2bb0704118515b8382077a8acc53109cd455e00587c2a2ab003409047258f0e1c928a9c43d1c9d45462368500a29f0054052514d88723bda3a2c7e30e89452e022914981561f0a8a3c7ff0f7945162eb8612a287175c11c801d084d450621d8efaa24f02b4893800b014544fe2eb8426a27b1314293513b814e02a402280c6a2730a2489bc5d720ed44d602280ab014544c61e3842d006e44c2899c0d920c944c62bc83e2a25f011405880a2a25b008c880512b8bae08e2894c4d10239449e21880ad027a0242892c0230105448e34586870a55448634586870a45447e20f8281038a08ca88ec167074e02a288dc1c1003d446605a911784fe029288ac15921f5444e2039068a223104c34d84c307b616fa887c02300c54436025840b07e5442e2069068a2130934883c1c103c544068808082a20b106c881c2d905ae007a880d02b0bc943fe02890fd8b1a10241f950fb851202a287cc20500f11f0e14480a48ebf1f0c3af50f7829e047287ac7c109c9436601590d8a1e710cc04b504d885e4132878c15302ae0c3a809c1ef202543be29e844a8fc31f0c3f050ed885a025a875c03907c943a62128524a1cf181421350978d0e0e8c84b46eb8d0e1baa799c033082a0f92704ce0902563cca872c5490a091fb63c887a28e2b1fb438a47dd8ffe1f72871c5b9098143860968f2086870b340888342a1bf0b341a1480d901e203286ec3070789435e86b80828f231ffc3c850db88da0f8286cc08107a6435e39287870f31435634090128f1b1e343c7880a8ecf1fd43b3477b901e1dea869c12b1d49434684d82e0a19f1e2c1da4eaf9d6e37dc0938ea48ecb049c757470b8e161d9417050cd8ace193a865c0d9089a11f2864d0a705c1431e34385170dd60c1c24850c58fce0b82861c10700e91db61668391022219f419280d50ed943062438524a17f119c32750bd8cde17ac36950bb87360f1216fc67d06320b7a85cc3a70c21419633e8657204e1a4c3d8d0b90f611db60a582f320ca1cf2387c70f0ed90b8616582e09c1b1a1c35286e68f5320143d44e0b9c1a382c1fd8e0e8edf0bcc349876f2173203c3f750b78e161df41a050ad864619f485647518fca1d4285ac4dd2167044475547f38fea1fca858c0fb215f1c343fc50ad84221a4c855c7510fca1fda854c3230cfa0b2c32c81cb05bf1a4c16f90a7a1321fc20b7c1cb1d6505ae0b5830702dd429638e90a38ffe1d0a850c39d0789427e3db87d98fca1f623f3d09b01ed1c4638887e70c61427683d8726a1371ca484cc8050ec9425e35886eaa12b1c443b782f28fab203c3ea503585e640d43935093825a3a7a395c321042203ec3a887e50e55424633b82e88f131e241da508f8d0e0e9c37586ed0c8e09e4187508d8832422e0838078a1130fec670508783be15fa396c12b024e3af2386c70d0e5936ee6df83fb1b75421616a86870d62193a174c2d305d1420e7c986bd1f1d42061c7907f8d420d026e4c3ed1b9141f60e6820ca0f7203c3d84d8b8d4a1ba26c4cd8b1b0e0fec6c450798ba241de0e08232a0eb06fc101507389960472838cc7d199a1bd4667506f806e0242836c39d0dd539fe73f8e871d1a0f2483484391d2d39fe222843b1cfe3a2c835c3c920d3121c1f847df8fbe1e4e3f6879288ff1a0c23f5021806e4082833c26f05e61d64832c7f50ee50fce1e483f2a0c700dc2168092a0c3096c049475b8fca1d6a82fc029047a020c82ec29b0e3a1ffc3ae505b8146029403b807501ce0e9419a9022a0b309dc308505781061c2638f87090f260f5282ac72120a71f8c3df50518abe00b41ea504f8cde193a826c5d1084d412e2e58426a093095c2fd47978f2e1d2e3e1874aa08f1334327504589a2109a3a4c0290e92020a821c02d04120ff40218062a08309d4052503f802a003c81ec22900ed40ee19883c4a07320143f4503785e61d8c81ac80f0edd40ce10e8076a063007400a858d07e540be1128076a05b0ea4352902481ff03fc18747318ffa1cc2815c7e10f861c8a3a4c1d30e3e1fb43a447c78f921f1a814c38706830b341a05027889a11ea812c6870a361baa811c68903ee0c3a810c42d07c5407e343860d203b07fc2ca501b86260b2c0e882dea033089c10b830e99671a043418cb2a02f0e1c1c48c06a02b014c1fb50138aa2160a347c67d0d1d4046189831d14c9) (ReplayFast.packedGroup 6 0x1ba295fc0d501ed1ce639c8726a57b172c2fe52bb8d4a1baa95cc59700160fca95bc4c5084d470e01c81c10af2470a95ac0290486020a959c61b0c21418601a9060a5631d443b452ad841a4ab42b142c98c3a0b22957c4250bf54ab63bb874ea557008c954c12d01014a9e2658120a54b0424080830ea54715c490252a182b2028a94fc5cf0b9a11cc235864ea53b008c2f1902b01054a6e0ac85268f0b1e143ed517b879245ea94cc4d102e14a5e2e58612a52b175c90c4007800e018a898c40922614a4e2b8841320411e5e3cb81d2a51702bc9455291871e419a945c24925154a3e38c8062a51b0594051528b84ea024c052841f002a08ca933c4cf24cd4a2626784cd0ad94a1e3bc87faa50b133c2135283805a157c1eb528189160fc293fc77b068149f6102927b883201ea8e7c417239d49e689a83a5230149de0b39134a4eb103c3fe5273a4e60f4a3fec04b07e61ff41f8506980960f242079068a4e71efc92a527186321a428d6c0ab008a00bc8d6526f8a0a140433886a70c9d49b62068fe8a4d70144885c3c9221549a635883a30dd115ee2ed81048adb15b42bd864ea23702bc88d52678bb6109a932c46d080e0f82931c037085a11b420983e0a4c3157c2f1525f8a8e13fa929c04524a51ffe10c87fea4bb042c081830ea4b71314826525987a224328cec2812339495e0b28167061d40ce0188045016640ca92ac53309c9494e0599040891b123422c5251861e1a6c2e4524f83aa007a926c57921d5492e0a38112a4930a3489d5247809a013c18751b182c246c2922c44d08f6118c3d487b2a48700540f25241a12a1d34108523f88b6436291ec6130b2e185a91dc3c9209548e62b883dea46f01541875235890211628e2c1c1238941162e590448e131c2404052338bae4112918c58d0b8548be2c883f4a45b08f4041522b838e155a23bc47708b612fa03ec0bd00f948a684a92278e4e03ea897c159225d489605891b321e244ba911c0b1008a1f0a910c54d0369487e2e785cd0c9d138e35a84e2a43b173c2e68104a43746bc32785cf084d48661448238a42f15641ea5215878e10ac2135213840a018a908c24b0bf515f6215857ca3af172c30c91d6a41f00640f1457d8afa46928b6d1252352443a1e1c4d30c9d0b2605a916d04fe46cc0ab815321e240641e182c8a34f0a2483c46cb885e17dc36586c5235e469c32750bf885e15bc2b391af0a0a140436290bea41b08f482191a9224947fe12881c1044a47fa8e7c42b0ae2473a8fdc5d1049647ea905d0cd0bfd4826052818f01511bbe1d186b10ddd43362b790cca40f028c026830ea40b172c30c85fa820b11a4238864e81ff041407f52038f3248063928080a3ff00c48fec57303c547ee215861f0ae217ea8fcc30f23ef0384072801ea3eb11b41f051f38d7a179a8f8c58d07dd47be1f183e123db11a433a85690c9d47ae20a83e08bcb1af42f251e9890e0fba8f3c3fd07a5474e01a91d2a3cb1c3407d51d3849e023a837c42d20dd070e0e191d2a3c709dc30951e184ea029a8efc00f0465477622d84e4a3b71e141a051d9804602028ebc58d0c2147561209124a3a715ac8e8c5890aad45b605a911b84fe029a865c0510f85416e02880a8a0af163c1015027844a01e2809c40d07e53fa62c683f2901f0144051480580960f2488d48038f5a11823fec04520b51fd601590568edb05d43b642df8cb20b7a3f5c68321951fa634090128b0b1a042c245878d02161a2c1c6810b050cfe166833e88f71a0c23d47e58d06409a34ac67d0d291a4633e86908d2719f4349447d8d0611f236ec67f0db90d16166834485bb0b2c16e42e385960b8a3e7d16d0f1f10dc7f447858f1e1e123a9c78f0ea51cbe3c7872e8ee31fd43b847c98fea1f3a3d5c7f50f551ee63e487b88f5b1f243d647378f921cda3e8c7e50fa11e763f2879c8f9b20143f4477d900a200a3bbc8050f991dd6402877c8eab203c3aa4739901e1ce2004c7fd001118c63f5863085e71ddc17947738eea0bca3b8c77305e51c1e3b882f280131c1c00451cf80660f8a799c3c71e65362e3438d8aa1d70f1c875506d8d0e41b21fbc3c907ed0fbe1e483eea02b0f2480a46e78d0e1b9a808c31f20211bbe34386ee8dd31a1c3744459879611621f0c3c707c11bb634386ec81a30b64068501d8d1240722cac6890b29406e331901a87eb0f241fa43f187920fc22abc3cd0aad0f7e1e383de87cf0f1c1f343e5878e0f921f1c3c707c512463458490a0f3094483c4cb38cfa32ca810c3c72041473605a8275029e029a8e5c0b52393014482051c7848a41da8e2c24503c5470e10f81e2a35f13248d7511b8062446a8a8c42922a147062b485750c9d46fe13f8610a37702f420c91baa37b00ac121855f20ad1f7e02387de827b02dc09e47df80920c3a3acc2f30ee61fd43ac826c8f0f1f7c2f1413d886204f401780908e331e1c38c51bb820e01f6114807b80f6002c03e51b9878e10a4236803907c146de2eb8277046546d6021910ea0730bcc31890390ee107a6111830e83c307a400781e0a367013c14580a4a363057418751af898e193a8b6d16d087e11047fe51ad883201d23ffc22b061d1de6179878f0ef11cce3ff8732a357093c89c51658bb24592851c30f009e0a0405447bda1461ef286dc3c70852105c01990daa353)) (q (ReplayFast.packedGroup 6 0x10dc7f15437828e0452a1ac5d104ea08d2a19c5d104ea4dc2a18c2d905aa0482a17c43b26ad50b629b854120150f0e26a83c2a8570f4c3f6c7ed08954bb62e892eca853006408d5427883a509621285fea84705640535421802200740ef520785ca0782878d0f1240d507e2338506a83b1a2c073830ea8131ad42fc4797805a1e5a1dbc6f5076d4b9618b92e4a3df104c8f752d59c1a4b529f3c66527cd4afe18b92bea14f0c6485353bf8caa1a4a16fc2cb05bd4e1612a9408817702ec9c253b587264efa9bbc65926ed4da61269368a62b176498a51c3848a470a968c31925a14b3e1c992cea46b133491a47878f0e0f529b7c43127694d3e2e8936ea68b00dc9a75309885a4d12915c5d92455174e19593088387174c0e14a2b945227b437f8a2aa8370f2492d541987660a72a0bc399051d502e368940aa82b089403d52ed86924bb408d541384ee4dc285cd0b90c1d504626285490a0143b601b90eca81f00e49325261847e498292fc4c524bd502e26581390a0d05460a8940aa81b091c1a382730461502e2688133023950262e883470469501e92e8078a187011405890c2a80b055c3ff503d8066105c81e54038fe61dfaa00c01d046500068d48000a7ff121c20691f0a7fb0144936515f8796457a9fdc0af222d461602891128af70f1c21391850af541662eb861d20b14fe681891b6a7ef124c1f753f58c2218541d485d520494fce2b8936aa7e310ac2039238a7df17441195265885249923cbc79707a94fb611d8232a51f4a3c3cc53cf808a02cc88b4087847a021a853d3cf214e49c2244c4890a494b563769097073a0dfa3c6c27725a90ede34f878d076d4fae35086c0a7d3198c17053e18cb64f829f3c4dd26794f962ef86bea7c70c8c34853e18bbe1a8435f53df86461a529eec77b20fd4f6e3bd8762a7b313dc1bc53d781aa434407953d580ba08429e9c1ed04194f4632f82e08f1b1e3435f53cf8cb20b8a9e6c6a121bd4f2e1d386eca7931a449e3c6c1278b1df43f853c3874e4aea9e0c3f926054efe35186dc83b70ca433b81db05d14ef62ac8708a77720b400f40e580ee03943ff53b9866a0c3a9dbc12d0109088601882e50442077a9dac141272d4ece03a85bb00e548b6014922ca76308ec89c53af842a4eb62c89074a757132c97353a98d9e193a9d3c30f233a0d1c11853a5841208f414f5333a66615829d1c7f10d254e86028801ea73f079c2d781dea73b0b9411181dea72f00d49cb539b84a6025a9ccc4230c2d4e5e1308096a72b182c3105393866a08b29c8c5d70c2d4e3e05792caa71b107c11b51df8846007a124c24923bd4e2e07681b6a7131b5c4fc518b8016462a8e2c03123894e1e87880a0a70b04ec12e808ea707094c9c0c13b011d3fa60288fe8a6ff098c2e89368a6fb02a40ce80a4a6f710ec21c8fd0a55f1074957537980660f929bbc31905c54dd616683910ef14dce0f785858aa216129b8c349046945a626a834d22d14dbe1289192a51715cc21982652409477e057827523be024c00580a4a3bf09d420f91df25154db621982670129044e0948112a3d700bc21691eaa4f3009c20083d28ffb460493c87fca6d7104c236932ea6d307041a48236a6cf10bc21285e90a0d178635a85e0a6af4d5c78253658482020a9b1c2430bc54d861209100a6bf15cc2fc535d825a480627392010f81444e1e49112a6b70ef41625359a0aa02129abc4371df610f472c935580a210e48859354a34b10248d253559e024d4e21d8f12a6a30c5c07b446581b21f9207ec4db0cba119207ac0fd05de03d2917c055245d48de0299236a69f10b41f0534d80da0cd4086534b82c6048a9a4c7fb0d254d1e38e87a308954d1601b83e6a687087c0f05341841a42ac349533f8382079a99ec44d08c54cee2a89038a673049c974533780a20fc2922c0d924894cd616085c8a6671a4c3bb87f0a2d345a40905331880e0f7a921c00b24854cbe21483dea65b26144c383d113194cae4f789fb07a2283a994c6570d214c9e27786710da54c9628d932387521bb2990c4310282025a98fc67d064a03543b8531d8a1e491298dc25307054c66015808299ab10f466a531785060a1c18753158ad216249155313a50e1a42988c6a107224c3e93f87ee8e1300ac384530d81c6007a0e3c2d7038e46ba985c6890d0e185a984c67905d120463be8810a60f11bc8d752718cb249c2982c77b10014c0e01590d707a54c0621e8e70a5ff1a24343860ea5fb109420e8097001e08da97dc7df00f14be622585e307f215641f25055a0aa139297bc23704660e7c141830e8a1312541f845038a06107428452f5883e08e2072c0e501b601d2979c02b25511ff603a807703ea4972205c03308161ff23dfc5d1046d13a63df84e8a5e3107c20e834925df0484976c019046d4bae09592e980560202973c34902414b96171909b01f14b8e2d581e28c03195434745f98bf2107c30052e180ba42b2313c0d7062e03dc393872920f6426423d862705c107e600f910303f20c3a96fc0d502fa03ea96ec6a70d52109a96dc41100963fa296cc3c70852109a96bc4010fe94b562eb91c6a5a71a9436952d18cb21a4a967c6a321bd4b3632e84e10d814b2e02880a4a593197418e82e0a58f3cdc35e8f3aa58b0e9c3058d8a876f1bd41c683b6a587181c37652c1a1ce) (ReplayFast.packedGroup 6 0x2b41449422822f054c3ff80ff00f503c621d84370872045c21b80f0822f38c49358e4282271f442b140f1a7fa37e2077c383045e0df2064c21908321ffca0e80418d0a1302002c3a1022e088c1a78edb000a3aea003c6b50a0500166d387191e06001c766800522aa3aa2002d36f1e02009c0a380050e261c5c8a387330f221d1477f811307a60f54299812909ce345468c80c908be156ca1b81890d7218c41d691da800b4dbc7808147004e3bfc29981291a2a3464939845f08ba1d0c07880ef040e018c00280410e6a044a103c0271e0204a4939845d08be346468a8533028e08141038735286e093c1ea87950e8a414c0c484e7075a1ae485b87068e6b1cd439887930e821eec1ea818909ce156c1d686b920711d0e0948061030e0014a3a87428e33369c78180071d9a49ac779844123563c12003c02720a2157c11f82090f321e5c38c8006a26b0e7437643e9881a51e21a7cdfb0447045c1d08223069e0fa4882c43b08723ec421b8fe9a4d63e7a1f4c34f07d24ff4a3943e987d20d3c8d593ff1fd210dc7984fe99dca150422587a3086e1e448288f5a9b57120432743e99dc20d3e1f48dab005a0d3c7594fe1805a10dc9fe8f2c869f0fa47f08051006a0f248819447221610341f883f30916120c2c5834e9fc310dc21d91ab1e8d37d621b8eb89b573b041f4cdab220a44d41f493911be93c4621c8f869beb36ac882913507d200b493b43e99e2210ec21c8fe107d237d4788926b1fc343bc21b8fe09e23009c3d187a50e2a485c769820900c6001493587331e223c2c8aa8fe91d5944d6882913524f24e46016805124da10ec76a5279a26a00b48829277886e3b2a89ad1051b5644d48c0c439087601441f4910b1be944d68c0845b24f21e6438c9134a42f1e9438a91349beb37d48065181887210dca318fe6a26b3b4c8218ef8a20f10dc77d5105a35650ba7f4c12924953c5e21d8f169beb4ff47f34dab9bea36ac0168d9e9beb46ac21c843b1bca49aca20424f8ab200d4127910699ef070c32742239bea088c1d08cf71bfd342e3ec87f699ef00b46f942239a2610ec700402184460b949ce81e10042485a3ebc7cd0fae1fa2677c7d50fde1a4a08bc3a119ee33bc6798d751aa2045c0168d3e822f00bc0558641061a045a677ccf7074233bc6858d251ae619041868fe9087600b46a34fe9805e02ac08bc045049e07048e98093083644d400f811701a133be67b9447086e33ba6b9c6870d12353e144939099ef33dc6b98e1b22963ea47f4802f1a9e011493b9181050251f4a034d7399ee0e846b99485220a00b4766548599ee37eaa41c37103c9409e0188419204d35ce67b8e371ae61ff28d6c7e10bcd44168d69181008a02ac017810b02060a1488254818abe1e1a882c281061e093c882547f8196007aa3ec0ab24ee4a343ff547ba1561a420c5c3b30a82062aa39c43708723e6a882d105012533de1d08cf7083251caa3cc62113e51ff620c87fca8ef10ec21b8feca8eb1ccc0895473805e02ac02287fd104e440aa33c04521f54b9632f92e4a8b70e3c86f4cf7886e33daa28c6210b85501e20c940699ef33dc6fc411981c20462689c24d227100b6016855f047e1e1a67bc41119ee51421d0c3a11a26511c8d1cce319ce0ff46ae4ce388020fec6714d138742346c345868907f201141fa83fb1a2545f60b191a302453fa62228fa49a730cf408a4ced8bae0a2489d804502c205743ff83490472003c0e28fe899d315046eb43a18742345c1fc840107f633b46708051221610e46744ced8c9618ec1e7804519ee33b46b280ab005e45f488182251a7215fc2af882e99ef01141e49103005e41a421c8cf687430e84a2d946728dd51c61fe8ef2a3e71f848f9546f9de60ff46d34137802610c409b907301360242a33c3f90ffa519aa36c28d02ce02a282bc1c520ad51aea35913b051a0a2c92e546b844a01140b3809f24924972a34c3b30a720622a33d45b1bf55196007912a9fd33fa403c52fd83824bf2a2dc3a108020feca2d8da4a8c7151c21884c5028214020f4c21503d151862008da4a8bf032c091545d8766375aa2dd45b07f21ff2a2dc3fb074237e297ec349049a08c2924c58f20e93fa6085925d236249221d0c0510742442c78083f91fd24bc62228f04a2ab094c1a4813525e24bf48aa8096a8b31dd438354538dae32021d0d45328b10d3e02883c9049e00d40e083a1003e467411181e30aee193c06885db069d5166200945587f25152a2bc34906fd5156028910b1fd210ec8ca43a180a20f24127803503820e8400f5195887237921a7c24f006a07048ca8223069e078c2bb864ea8a70fe4a284e1f8876387aa28c43b0ffa3fa4700480580a20fc4241848b0ffa0fcc2c88031044a201403c80d1021646c48ce913a8743416c1188119874204640b647fd808a02ac01787fca89f4c1c28086cf235d4c1e28293070a05513602280312205424e39690931d55493e0ee924ea41f0034907544b807a484c8c5528d809a4a328c6c163231a02a2a24c6870d16056429554478d121a2c02883f6a88b053c08f5367885e17e49b385fea88710ec21c9008a88310ec21b8dd49b7336e429d8db4a4231744908543f88020fec6d9543d8a36148425e4f578a5e14ec7ab543b8d120fda90dc42f2435481e09692548437086c90354398876))) (q (q (ReplayFast.packedGroup 6 0x160028d30830b1a6c19d4005800a062c120818500c200ac9b2871f0e2a33b46d38ef307fa46d43fa82050ab209348c54d7d87fa46d2676c28919d935961b681b699db33b403087411de610fc7804ced99da34c6002818b00c234c4a388d45a37a3b32698c061030a369a697c0c70f8533b66768061030a51ba676c0050316090403081850fea156401593650e3e1c54391875f00fe031c75d8da71e0e506413480a5049a512a0c2c061079e01140c280b1020e34bc20783f1101e01ec24581571a2e33b2697c185225e488c3e74ced8456086420c81071ec11e5632f831705c2426c07a418580c20014015818b26ca1c8c3f081850f291e5e8d8905a830b3ec40c280611d7506160c2879728ce33b268cc55f1d991e5e0c2879719db142c3e74797830a0014015818b00c201fc67687971a13049c7544ced9ae6106468b8cec8f2f4d943908745028a51a47834185800a00ac0c593650e461f84030818528ce1e5c002806103160614684946700564d9439187e1048201fc89d8d190ab2178a68cc2250206042c20c94510d124074325919c9a1300ac9b287230fc2011481394670f2f49847bf84411edd0616002802b03164d94390874500c21e5c402818500c233a677984411e0920160938f0102c63aa20c2c0ed028a06141d98fff020601140b38d7f1afa1ffc92e828b20ad1e5e002802b03164d9439187e1008a01848138795a4c23b321f4c6970c9d062e781806180c210041fd818b0f2a0fa46e2479583161e5421c90691dbd1e560c5806107f63b6235cc2431a11156e2af824301061c8c3f09362874319bc2bf429b889e12420c5c00500c20fec20083f903160a6ca2a800500c2062c1fc83fb28c20a6e01580450f2e02c4083807b040a0a6ca2383f1101e4b2c245815704d2417c1d0824120ba4d921d0cd450ffd0a6e10280b1008a00ac1d0824126ca1c8c3af829b04d202921d0c205016201147b98d651ace417c10c822b04d24e1a0c5c0610802062c1d083e9a7fa10ec21c8db28743062c002802b0ab64d9439187e100c20fec20083a107d236f21d0c18b00c21004002855b00fe031ca20840107f600ac9b2943f08723744391875f0fc2090435c85e30ab2517414e829f1bae09a410285e5014a0e8400580152316151c0f2836513c91ae61fd840119d250fa0c5c0050ab6062c35c93fd20d200ac9b287230fc210e421d92611f0d1ae60c583c9289a01841fc94471009062e0c5806107f645320c5c0050056156c9b287230fc2062c1f4c55f26c5062e002806107f20fec2ad802b26ca1c8c3af87210e8a4504120807f1d96011481380ed0f2a062c6988d2f07d1062e1d9818b23120a722adc55b1a3251dc2adc06107f64ff477c43e9808a0d3ca35902680c3001403083e91dc2156c88291bd0d7210dc9fe8d09a7623d6a35cc02b086e020c981912d0e3a116c3d1844b0a5a136c9fe86b51e863e622adcd0900c236821f4c0051a12018403f80c70d720fa42ad46b9a1961ae48de8f31086e3d6a798d3b10056020c38e87a3086e112c79885411f411ae621b8f9c80c300140159039048246f49b293030e3a116c3d1843b086e112c9b084390a5a1ad426d80611fc21ae49fe8f431ee13f867ba926b1f0d1ae60028061207200ac9b2871d0f46112c21b91bd1fc215049fe8f7680c3001481c802b26ca1c743d1844b04824c0c9b084db086e1c7c38a87230ebe116c3fa85591a121ae4a17843927fa1ad42968f431b9e3f7c0ac8fe50e020a7414f8269040a02a40058015007a512c0f2806106ca0dc49c54f43827e140a35cc0052072090421b843b1a1201fc06386b91df6103412689c09b6749ac6f246b980564d9438e87a308960904981936109b610dc38f87150e461d7c22d87f50ab2432c21c86b91e8642dc1028db3007a443a7a1cf430a823f9285bc6b50a5a140c6d9800b002a520ca254db3814a09a414e87011df91ae629686b9074213146d980512596121c1fb860d0a4536ce6748db2a0a308f47b95039a3021d0a817c14f0e693d16193830e9a3349ac7cf4d09808a346405881071e8a40bca23840f07e2203c03d848b02ae34243ff502f9e8a346489794729ec303243ff941d0a9a18cc32086850f313d1668c810701620114002802b1e8a09049b287230ebe0294134927d05353d1668c8107016201143a1840f07e601ec2d189f29a33001468c8f451dc24ff48de902f08763d827a2cd1920d200140158f4526ca1c743d1843b089610e49fe8f550a82403a7a2cf451a3241a47cf502f9a323ec62079447079251344024f9f887610e48064f45a7fa346668c8d6d886e3b6268cc00500561d0c8de93650e3a1e8c21b844b285e10e403f8d191e5a15047bb4d19883201141a790271a3215046988f451a5e51aa68ccfeb0f2b01148138419069e35ac6b6946a8e8710dc77c47198a82112a1a7c031205d03c634d84c0800b1e540028719015a03c41a7800b25421d0a68ac4451e01093e01a824e8f2b001438c80ad22ae1e523ccc475097d1e5e01890c28f2b00141a787188e874bc4780474182b202a239ad36906921cce0998425023d1c660788dfa8e2f182c30685c08d734ff46e843a1a7fa373a078c005074203c22adc43b086e3e7a1d6c43908763ec21d0d42f015a455c1a7c0ad2705093e130938084471a2c3438528840f) (ReplayFast.packedGroup 6 0x846d3802b007e059410d87f50ab2020c38f87150bb2008408a824504ea512c0544115822a1f3c13a8245043e046208ac02b01061c6c39881630a1605141228275038208c419e8805022a3aa22ecc0211a89086e8de80210436087c766421b804208ec01f8d450bb21e3410d45d984ea070411880a905aa002c027804d273a346c9d3421b8042086c6744119a38e070497e841f084a17642ed940d046205b408c830d01ce1d940f085591a121c223b2c2d505ce0d6c1ae864f283e1164849923e843708ec0108765007e05946a287cf288e01449d6821b12eb070497e940d046205b40739337202a16842cd82c506a2078210dc50b038208c440282d50e12495c2ac821a8ecb09d401f4165804205922b5c27520b505963e78eba804300fc01081650ad625d48de87650056020c38e87a30e321e346e049758eca00ac041871d0f461c646f34791848e46da3b2c23b288244e412184371b79008601091bd0056020c21b81650ad61c743d187191eee1e3421d91068ad7059421d8437237a1f3c796878d1e8d0f4e027924882cb00fc9fe9354804300fc11d8791004210ec21b91391df500863c8803f12ea1e3413a905b0876014410f93ad288e08ec01591c703824bf42b5841f084a08c4a0682d50eca1c7c38e87930f460f541e980210ab2116c187941d03c2483c22590ef02ca11641ad852d24de510a3b2c76523b125d601f87cf08764ff47614791807e09d48de803f0f2209cc21d84371eea08ec8de85d7236e504c11a80151e360cf40548127028a476438d873102291e467d0843b237a3b52139d1bd0f9e3aca01fc975007e364c4cf8975007e364c3e7807f017e09cc8de8dbf13aa087c11d82c705861e444cfc4431b9900fe4ba8e51230225d403f87cf017e09cc728899f007e275620690b6807f00ac01f91250e3e1c5403182050fea15648de91b52195267e8de823b1a8a087c16382c30c3a0ee48e381c10bb608c4374835106ae07842d685ab13ee27e44ea89f50de2429a4bac43d0f9e25d4139807f017e00ac6c7899f01061c743d187191b35267e8de8d91043e08ec16382c30f22339a4bac43d04e601fc3e780bf0056338c041871d086e1e8c4cf8ce31a7a087c01580830e3a1e8c96b855908761f3c6dd89750e32443a4bac0830e3a1e8c30e89749b7744147304d3d887646f4737843927fe39b2671cce319cf10dc7274ce3847646f4724821f058e0b0c3c8c21f038208c41a881e103be16b495c427384e61e44728844304ee3f824cfce5d0e323a223c8c43d04e610ec13b84371d0d09ce3c8840d00fe1f3c05f82731a8a42dc11d89f3043e485a139ce6b133e087c747823b0f1a07041398e8d23d21bb49c48e8a8f23103403f87cf017e1e4421e89f30c3a36623c8c40d00fe1f3c05f8791133f270415289f28f2327cc671821f047610f43e7861d055e278c67387910f4625d621d844b0a823a723c8c02b0e3a1e448ec83d502ee05fc2ac899f12ea078419580db0219339e30e843d0f9e10ec7304ce3887a46f421d8fb099c333847ee83fd1bbd33861fd84011bad1f3e8dd8dbb1a7a1f3c6708ce707fa472c6714ce79bba339467382c899c73f6c6ae8d5b059133863e78d3d237636ec8e5840107f637546718ce10591086e12c821a9a87356c1fe8ce49a7b34f4122821f231236ea6a0c323268134f601587cf223252046a18dbb1a7a10e46a04d438f9e4e048de8d42a2334e046dd824326ca350e7bf84371ee91f3e9c086030f9e4e1c6dd4d3fa232005413f8d7305920b548954d3d9a7e34f41644d41816a09fca118d411a860b229c3c0b504ea508a9c0d1cb1b75462605a9188a6cb08ec88c8015236d46261e082750585433e84c90ce9b7746243c68dbaa33709641624dbb9b764d948cb91891b763e84a384dbba32e10041fd91891b7600ac8dd80830e461c7c3f087931f42375c6de855f2506179c22d86b50d7a466c6e75365a376369a8d6d1ad0e454d8e2bf85c49edf00547b74dbb848608ec8cb8dbb23113dbe00780749b771e347b783f9079e46ec6dd93f91b793dbe1fe840107f21e349fc8f6ea31346248dd8da7231246ec93ec43d1b3310ec6cc5189a32e10048c4927ca3d3442c8f4800b00a6015434481df273a0b4c18752f18d161a241f7527da32e100472852798c8a1b4a2b5c56b245549ce1ae8236a457162c91551c5843a4712930c6b5233548c63438614a32f46f48cb92311c913ec673784371f6148c6918878d285d48c67289197a0ba465a90bc61d0892110c2238fdb1ffa103488591e90b2e462a8edd2a509821a6c91b505d8f1a4172882c61d220946d630e910508863dba8cdc54d1e85379e21d8de6a32f10f46a2518d848a0b1a8c4c4491e0946062218ef2a2af090c724514d9ca2451e21d8e58a21f366c88792d70ab210dc8828e88a21f10ec74e5105881a48c2865d1bd08923dfa85bc2591381417622493569cd746f47355059a2ca193a81cc3c302453f862248fda9f6339a47d0c58d20b13e1e2bb856b0c9d3dce093814728d13d8635e919a9e63132c09c85049ac3511c6b04dc5847245948cb4db3844a44226bfc6b51e8500061048001245934c696d8f6e99db14cc273418b89a24632030c419069d00160308edb000a49ac0c580611a29062e002806127fa3c12002c0611de6001422080611e09)) (q (ReplayFast.packedGroup 6 0x143c2888a0c8aab15542068594a937065c1cd816c83fb0e640fe8118a933065ca4154978dee2d22a4acb2f16621bc4599549396821bc45a154918dfa2d020dfc1bf03c5523e20d84210a0152360d6806f0219522e05389d4a9130cac20c810c9a8307b46a047f5883e1fd2232c51308c9521e80c85c8a90b286450185131345520e1cd9480a8f71a1c1ce811899971bdc37e8cca84170c8ca3d820a83ff0e6434481ff0231520668481689e673ccc086547d8de22eaa65accc9198e1bcc65a4d099a12046a594c423003a08e2592c4e109be24b24fdc4e109be27ea555caab16522c942898b32965314442878b2895572a94551850d155551e6a3a898b09b6261aa3ac9951402137450b4acd959a2b4c26d8acaa8e31dd483f47578eea1d5a959c0ab081549ee083927aa3b74acc3e051598d7a4562835c48720d643040ad91daa8df167c26153b9a1724aea8edd22f23b546ce95280f081bb00bc055809280eb01148d9807500ee46f406e93b8a8d71dec95c427784ee4642a34c6ad0dcd518e0fa828ea8c319e40f340e1a12e0ea40b5817123420384090545d8ba208d202fc02500bd516e31a86430afd515606d94518a3605b2a25c30505ee08b2a1fc5cb2429471e2eb91c6a0af02ac82b54358ef646da915d22b020950ce01b939d085a4a12910c107244140562af9014a85b1074942541f8032048a03dc07b00ee012492e5285878e4a148f7539d883e4e72a0ac28d01511afe35086bf260a437a83ec1ed052641f296bc39b033e05c295cc39120fd4ad632c90c924e141c695a90712572320295ac6d525ad49d637c92b4a0af0b5c93a43d3842a0f4a01fc289007d0a0e1419056a5db09549764f578a7a3d5a8dbc393236d116626984589a4b00ac692440b9bbe102aa09c051202504de0058136a713175c9c44d3399f234caa04c6ad084d4fe638e922ca07b02f481e53cf893a14aa9d8c5791e654d669ac87230e3a116c3f087a325f115f620a857ca75b012c1a753ab883250529d4c0250412018a815c56720554e860578004a73b17548f75139a1fa002c89c53918c1e42e48d0538b89264cda8e4c24323914e261239412a0a309048285193849a464a9c0c3d113854d9e1b5936586aa08da9b1d48303c54d5630583a70dd14d26006801300ed3e1611e82411f09480e9018eeea6834ae483852d7a0e24b5c95cc6f925714b5e3788c7ea5731bfc66852b58de21bdc63c5203848609047ac4e178056480c1eb4e119dde385c11f8e10a5671c94954529f892212f2271c45b09c54a6600280c0a4df4a7c96c4245808a0912928d11300164992924c1630a4d48fe12093b724731c8c3f085e4a43f011405451ada35a021290dc0d526ea4d2290bc2e1025e1cdc3b551e985c64ac410747d78d0215443eb40dd81b6037405149eb8de227aa8ecc5cd0aad14262558508a3af0a248eb51c98d7a44028e3c3c708524ada8dec0a5074a028a8dbc6a30681145628a8426a36b04ac04040e388ae038c0684d5599f235528cbc05107e54636206858d0b8d462609d936ca0bf082482f42d785ae0b641e493a0a2fb172c21792b6a2eb0c5c9145157a4a6001289cc42b2271453e209857ca29b10ac2b8914588260f8a89cc57108120f8a88cc2d505b2053c099811aa21f0b5c16a9294a20b407c2e350ef885615c42fb4d2384aa344616b82d50f7d33e6688843d19f1347e18082ff05ea0c0c6914d118872347c21b8d10a11310048444d1f80a2442c68f50cb84fe172c95950c389a245f26efc0451bbd0bae1758340a16f001482ec26721e540ce2659430a05715bc90d501584864ad481585e29fc3100401045e1885211b42f0925e8ab710ec2ad45e18bc24cba2adc55b08823bcc02891131a293ec633b864e92eb3ffc2998ff88ab710ec9298da71bf625d477480230ab63b324bac4411de649ac12c821f04ea25d482d44598906033c22c4f898a4e124c2954f4782c602a27a2c77b28b53cc606792349b7f10bc6df45e18ab21782796c5d124293c6e00692349dab0d248a782309d3b178c747c55926d53a2e2158413247139be34e864e9cd7097ca194e5d82523d82721d21f0bb138c601984152185379e1248e309bc747247dd4ddf878e00cc8814ddd849650d26ebc8b1039e22ea692c0291d91348e6928d23061d375621d84391c8537060a1897a9b7f1b447984dbb8d924ea231fc6850d1218cc31f93629b3714f4a164d978a7e3fca6c9ceb9024e3a9a6c8c1cf05bd35160968efe9a7b091c1194d09a532048222cc46708b133a674b92db1d05338e0fc81fd061d27566748ce313a933a67288ce3887a10e421d8e55086e267c72c49d58886112422393571de64ffc780499fa7fe393a402c4391b2d1fd621285068fdb071411c47878fda0f52273d40909cd1d562a08de28e331d5413645d98da210bc2ff427d8d6a0dfa13cc48f0a4909ce3689366816709e413e40218042465c05985d900561e1c2af8ecd04e600848cb93cf0bb200ac8de808308761c743d187190fea40cc20884371fe11fd69e78f8884e700848cb80b304e51d9634486850b8d09160b180a28167087481980b3238a16b412245d98042494c2ec905d0f1a453213ec27d061d17661219157087a3b32122c2752319086e09c93aa82cb4064928411985a63d1208ac277228900fe8ba91b68043) (ReplayFast.packedGroup 6 0x273c4e1865507a201bc37889d11396127485089c5057a11344d6846106461ea49d142eb8f8a0d941b3835106d20bac55b89cd1392273c300c9c70dfa18049f242eb86ce0da44fd82ea8c034f1430044a19c2a3d7a175c02d04e600041b28351245e3f2c12182eb07ca3e147b391c509410bae1a88365000209cc016922f1f96090c12082eb0f8a0d9c1b4832b001a046c9958f2326da52d47e6532ba1d63ccc1e08f5e9f973f2c1f283df2653003c9c642eba45e1f14139800106a20da4195819707360bac7998fca85d7090c17585df144e280451186550c5e4efc19183c5057a26da317c7f70fe21f443d485650c5e1182175ca0f143627f44ee82eb143948be3e2802d06a20da499589f71b8e177c50d89fd13ba0bae37e86530d424fac40388010fe61dec17593289b8f09cc0008f0a99ef177c78549f18d420d0c98293ea8f8b00b4139800106ca0d9c1a8836906561a1433687c5096a128c67b89fb021a0ba41e08197077643ac08c8215245e483c08d8d811f0a27dc78582410bbe371c7cc83fd13e13e167e582411f1d36064e089c9137a25ec4e1899b07a204447914cf78f8a0cac4d0c1ad02191f16336802d06560ba401887c500da44223e2c66d06ca1c5e195834f05d100b625b802d083212861e094ba805b0caca46802c85cf0c141e2402d894212cc139836706d227ec016947b2912065c1dd85291342360408c402d86560c1401683c480df273c4e693e50cb6201c3f9868e805b0cac1b38365000209cc1fc84b3094201bc1b489fb060a065c0168173061638f438b850b0a52149435784cd0dd20b4c3e282e719ed1f161748e150ca2273c4e689c70dfa1f1238bc30506563e0c4d086eb25aa18d417482150b1e1c5c8c590749f073fcc5edc43d1d2100b6127906f012a0ba420e86350a4a1bac4d08fc9005a3e0a566cc1b09ba304a037cacd06d209cc0008367065601bc5d0c059021901be03784b3000a10646e380c513f501be25984131b863e3c03789fa959b12cc139836706d206b44fd8edc956f2b3455b941d17d52ade27084df17b528365d08a0d09be136c55b4ba197422ea426e8ac29c2b3e1471f823f1c2928365068ab8a83b13745f053e5939e26f44e6865327d54b5e210801e8dbb1b742e449f7940228741e889f69b072d5c3788b5484e70d9413981b1096612d41a8836906ce12a43fa8b191b064b5c2e24d83865608a46c141f9873207e296bc1ff0469408e1cd92d724a60f126c1c3c5073208d258cc273036252ea408c5c90b8a162431046dda04616fa139c36706d2140c2e9836706d20d440df85050427107c8c941bf884a464a07fc213037d00061b2836706d2509c0008273085e12a4282400186ce0d946c186dd000203fa36ec02f21e50006195836906a20d9c1b28001284e047c1cd81190c664d3c17440ffa9720b4c195836906a20d9c1b2800128f6360c07f9427283a2c64a3c8977290a26544c0898d12f6265c4c586a10722196c37993e510221b72a3cc36906ca0004a3d82d306a20d9c6c180ff06d20d942fc82c1065651e258cc2d306d20d94000947b06a20d9c6c180ff29722c62a0ec39b283a148c0b646bf8d7e268c1c889da963317e4195861f239e0f141cd8399163252fc20c9093069e174c4fd8b9ea97f030c03480a88d7f268c50b8a1513b6286408886530de21afaa5cc36906ca0b4c1a88367000251ec6c180ff284e52e41cd93ce81a3038c068845309710d3e112918b069d03fea1381b1035a065c1dd80ff023e2c646944d83800251ec1b48365284e0d9c1a894bb036206b40cb83bb023e2c6408c8d298d0a1a2c4d08d291b0652f6a5a936ca9770cac08654b986560da41b285f90c3e52caa3cd47907894f3e9e7854ea8f30e649c2400186d20d9400085f906a20abca2e4001860a0cac00081ad078935166a28eba93f727eca3c54b79e1e04ac70154b5a84a51d4088898b0dfa2652a3ac9e10dfa276aa12c9a30dfa26a29b6c99313be04444d3501393161bf44c94fab8836108c2ff400186560c141e28107000201542c89012807710ac1f3400186d20d942fc8305296a00ec0df861906ce4db41b285d304e60cac1e2819706d252cc07682e90c7218d433686e9163212440004e3d809e028a58cc9ab284a149a000c4b90a5226841fc8ed1163237847d580011c792c664fd9475130e2c644c5403b86a24d3c1958305078a0d9c9b685d3020e3a2c01d54b586ca07d40f98351046152ce0d883c486870e441a154b1900e1fcc34847c58d1e15163e28544a95f21c400f54ad8fe64f7aa55c9870cae264a050c045014152a6a1a880127d52c8632a86611641529e4ca89970de2264a565cad315962b545648ad1155a197437894350fde4f8aa52c6570cba2d12855d0ab041f0c8c0f6820ea9472d4c2888bfca9430c8c83e549f852635029f0c32326512c6626d8b191f271bf43798b46963352148054ac7958e2c645908b37168a2b9456883d10bbe0a4c7c94ac78d1e0c8c3fb87f10ea21df410781ed15be2b6457393e1158d527600c8238a90b262c4bb8511132d32de21985f6994b329426e84df1955329665284e1196d401e9d080c49c8301b42e2402d805a401a5cfce3d1c82389471989a10a6a128499549fb824a27eca3a4a0d973e13845d449ab883a149a4d0d485141a26ac28689a0941b)))) (q (q (q (ReplayFast.packedGroup 6 0x6c4850818d85822732034c73b03620d941a8832b00d22f045bd818d178e428416089bc831b1bc434f871680d31cec32e84e106ca0d4419586a1031a2e043e28b850de21b7496688010ef6203403447c58362428416089ac831b1a8432e818d0f570d0c39ec77f0fe61afe1918692831b0d9419586bf031a1cf235fc1b106ca0cac1ce86bf078a2d44160899a8e7b06c45fc8b5707360f1416089d08e2f1c5c966473b836212a4016836506a22df45ef8bbd06461a8439e8be30de21cec3d592cf02523b123d5d4ad0efd1cf6254835106ca2ef4166802d17be19f4195947b093a1afc0f58bd9169e0e441a180d928b11cee254835106ca2ef40168bdf0ca64fac38bd4ad100d1b765bd89f116951afe0d8851b20460432347cba1215918060ed80008ba7195c3298cac84e750d43f786530d1d084e1c7834083fb1fbc9ef408f8ca652c49f54069a59e4ed4087850b293500b6000836506ce0d44195909103ba00b41098096805b0cac01680012122076c25b84af096a128c086808f00d207f41b383690a0609cc8509091078a0e6c2b985790a5207e45558e271f9e3f4c7c88fc9247e3ce2139c001065642440ed84b7005a0434047806903fa15cc17541fd8d0a0ee415681190b3241d20fcc6dd1bed03fe84987ab1bf9023e0ee81db0d0a0d941a8807703fa4572016c4a3096a12bc000832b212216ac1a881ad032e15cc2bc802d21d2464a016c3c106ce0da401689a51426143c503402d8a063bb400289fb1f05000601684af005a174c1b2832b00020f041dc810d011e087425681190d121712000c02d0ba60724000836506ce0d441b4832b03f209cc07f810d0952125c0b981970c0111ee06c850f08f5180630086bf142e27844d48a0b0a1e04441c880d908f7052c39e873b0f6a1dd423d862b06851afe26f8a0f1346271c50189db142a19542ef811107221a0c06c82cd0d421afc86f947b0efe07ac3e487710ac60c8c2a889b303ee2842300c98d12f626544c9898b0bbe1bf478c40ff86ca00b40fc8679095a1c5a047c03101fd00d601a808e84e707e401685d304e600041b38edd1e16180412091d31bf918061b289cd13920da44e7802d06a212a4300462f8dfa271a0fcc02d0ba60cac0d6934d021a01ac88440959d6e04a4752406f883a0e6c1ce852a805b0d9c1b281f906560254086834f04e601bc6fe802d065602540fc810d06ce0d941a78f330c5e01bc1b487c513ee37da3e2c6bd1c051eae6f881291bdd02560fc836706d206c44fd83bb032e0f040d881f900de00b4139800106ca0d9c1a8832b05a602543e28e1d19ea3854875915d23264c5c21285db0dd2149c5cf4095832e07e4037802d04e60d941b38351012a1eac71283e507be003420e89bd12f6266c09081111c0d1eae4e093811391025683780948c5f07e40378273000218bc0d887aa812b023c04a800d083a04846c047ab86ca0d9c1a883690f561f16047932901291eae4fd8e3e8c5f07e4037800106ca0d9c195810d1bfe0d3e017808e83f30d3c19581ad021a01a4035934d00de00046ff836506ce025c20f841b06a2442411a823705d2006431981f8869f0cac0d6810d00d64d341a7866d22120ba21a7c32b035a043403580591e664d34037802d04e600041b2836706a20da42e285c903fe0b0485087c5069e270c3178ca5141a177c0e687ab0caa527c56647ab99821374657462f8c5e27743d58cb519523174664865d29511eae32987ab17462e2c665868f278a4faa3d5c65306461a4c3f8877d0f5630546028ccb27d527766558cc7175a307c32b87aa8c5f177c3178c9f176e3094657829307a23e3a317c6550c5e467c5c88bbb0d1e2716a1a87ee8c5f19540e68323293e1a4c6098c0f07a218ba4e1c9c31642177c5988b4516922b0c37b81cd158d270e55d8b3716722b7c32987ab83da0a4c856434f86ca0d9c1a88369156e37f41e2839b156e428404b89ab15960d3c3d58bd317be2fa4a5183d11f911eae32a87ab0d1e1a4c191919f0de22e123e2c2c1035a428403594b30736487c06193cf083a025a3d5c7f10efa19543d58be1177a2f8c37893ea8f5719543d58bd507a23baa3d5c7f10efa1fbc3bd87ab0de21adc1e28bc707360d0c6c147aba7d64b3434f8bc6869f2fc45ee8bbf17de2dfc5f9818d8cba138435083230de24f22037c02d04e600041b2836706a20da419587c500de06b40c6934d1e661724160834e8dbb3bac0968eb6869f4284565807f069e04b41758eb6869f01fc77582eb818e455c061418d805a1f1403781ad00020cac9a6810d00d6063499a91091da608f4770418d835a0cac086806b269a0904121818d22123b1a0c6c2d307720b0436e406f86560bac0d8810d06d20d9c1b2806f0f560bac0d8852d005a00041d580ed26f20d3c692818d025a3acc1218ec0831b26544c6932d0102177c390818d1e751eae4e7897b09c2270a3d4c39b07320282396c3fd004101be17581b10f8a09cc1b3835106d201bc4c68a1b13fa277450e86530d4212743968a05068a1dfc3d5933c80df0cac1b4835106ca00b43e282eb00de09cc00087a913ea27fc51383d10bbe3f2a3d4c65506560da41a88365005a1f14175806f00fe09cc0008dc70482090c2ef89f71402288c3d4862f057a1a4c19189b68f5312848758f8e80df06c44e689c11392) (ReplayFast.packedGroup 6 0x104403c440b8162102a4c6c6a106851fd62bc841321d5176e0679038873f09041cf8ec0876f176c1a59192873f0e7c11e85731d650e7e1cf823d1d650e7e11d823d1352174403f829120ee07049a7937f2126050c1cf81e103ce00c41db83570fea26324cac995161a2c4437b8b08932b26545a386fb165d265637c87031665263603f8291018e26423fac07f258a16e4063897f132e260c3fa8992876f17e41c1832f03190e7e03f823b048226a49bf8143269e0d2c2e89077073e424c148835d06a217e48ff80c7131a26544c1865b053225e430c85b90dd2264c4cb831f076d26a62e885d8934f46f40b6459380aa164c1f940dd8866095c06e49a58d8e193a315c4df0c55268e19286532791268618f865702f6434495f499d873a46824cdd4bf018d1f3632b844d0f9926661d291f8931f197c1714989899e148a4c3c0d701f52606336832d05d103a6074930c92fb03540be935081f3035c226847d213a03e2360c663039e47a2315c65d05c21dac38787ad1016118c31586c092ef10f421d8dec901b1ad490042d985aa0b64268934a900f4994005926c9003067c05147f58df2429a3e4c43d1a011eae37889168e7b008c39e80828f5307bc8f4473da35235f239dc5f10de2245239ad34f00091a5667c8d168c5f17743104601a4e2137c9e345d58112031a1ebc839068b1be441a4273827641ba127ccf9221e33fc22184471ab64ffc6b841bfa2ae377c6aa40078e4606fc3f0845b000e179a105c5210752039c3758645092107fe87e800b081247c420f85d507c20f8c22791c083bb0e5406a9094806b14ec29f8f3480030cac01a89a10001023e30886e8800300d41958001021901a650a8a170de22862016c41f0bb647ba000c001065600b41279090805b065c1398069005a00041959091011e125c0ed836706a20da40ee81ff297a0da41b2835106ce0f040ed81dd03fe082c4fd83450e6a381a1a2c9fb068a1cd4790434584820d1451389e1136e28044d48391067e0c8c32b8385a8061a4a1a2c38528ea1bf432986a1068a1cf44d9438593be27fc35083450cba4c14361420b939e18bc4e641ff93f652dc39a8f2883bb07748098994811f000419590910392076c0cb817304e601a4016836506ce0d441b4808f132a264c4c08979131225dc4bd86530cfa0c8c16680d907221a4ca4f87ef12fa42540ff81ef131d023e04789db13be27844ec899d28ea137c28794b71e52459c805408f8416268c4cc89a71352509419184df011d082e0888391070a11ec1058a16870b282c105c6a1041509ce01a8b18841704441a1877f0fe6082c50a8a1713660c8c329869284170e4423d89b11412282c19186fd0d2900d6083803483bb27ec4c38979132a52ac4c9898127d64f149f0403584e600d20dfc02b21ae0f5a01ac1bf06ca0d4439d832b070a0d9c1b281bf006a082c00081dd0c0201a41a8836905a61ea4684801300c11ea607f8503095a01ec035c06b19d5082e19581bf00020774300806906ca0d9c1a8836905a6082c24b84ad04e60e1403b93492932012408d947b0a521ea41dc8d2900f51ea61e2873b87324572139c32b04e606fa38bc3cb078e106c282847484e70d441b282728d1f2cb4a488b3e84170cac0df836506a209cc10541d583ba075433b82d3249e477c96b81fc841706fc00081dd0c0201a401682d304160e6420c84b90d1601ea105c1bf0392180402c8069005a0d941b3836904150e1692987a90789082e4be8979132a52ac4c9898b12f60a4c0f686fd041507f6359915e837f0cac848800080d300040ed806880d734140938d0680d307f41958351000242440df832b06ce0d940d8849d000242440ee810d00d601a407f8351096604849a4827388ca45720fec35106ce0cac000909109520da43fa919280df187c2bf406b869e02e49908097078a01bc2a7406980d201ac1b3802d065606c4232899280d70d9c19581b100d2063455f836906ce06c41958069031a2d041b48367005a06c4254832b07320f140c6835100d609c4a3d406b83fa524c9f18aff0fe22d0c1c9947080d30d9c0348aaf06d20d9c573835115b21a840168ae50ca606c419586bf0fde1dec0358291078a0e141a0406b83620d9c0168ae506d22b9c329832b00d61a3a08cc6f115d101ae1b4836715ce07ac0f7947b15c22ba434486f102320ee4772406980d212a4016836506ce0d441b4832b00d507f6a528653164501ae0358979132a52ac4c9873b130101ae0d881fd078a0e141ce806b05262b045618ab3158a1eac139406b8e2e3b943d58b4516022b0484081ed0f021d6c135826d0132180c06280c30c4201ac87947ab8f561f1656186f115891eae3d58b0316462d24a5289c50d7d1eae32986f1160a1cee35f940321011c5e59f8abf29260a4c77241fd858207f236ec7ef0d7d07f659f8b41157e174c35f87ef0ef6420457f4069805a0d941b3835106d20cac034897b03fa0b0456741fd83622ab45648ad315a20f141ce8ad50de250d40fe446587320ab41e2418d87320abc1e24069895200b41b2835106d20cac0348bf717062fec5f08bc5139e195c0d882c1078a42841cd8bff16aa1a8c3d54069805a0d9439d806917ea063424e8be4831b00b41b2832b06a22f0c35086dd036211941cd818d078911965fe8b5306861dfc3da84648dbb)) (q (ReplayFast.packedGroup 6 0x2b240cd83c505f605f410086eb0a42146c28f850b0666180487388ed10aa21dc4a682ef128118060be809b073a0b041a9819b078a182c34385458116031ca32832f05f21a54a0342018c161abc36f869082fb066c1ce82c1078a0ccc564836d06d644d4374932502fa147c29086350e2e12f207ec39d058203f40cd83c505f20804305809f051d080610080fd03360e7416083c5065e0c4417d8ac906da0dac1a983650a8a1abc30091350d2305b4090862b803244aa300c2c1073a03f40cd83c504020c441a983650dbe05f455b88da8a8b1bac374851f0a3614842a28a61108e28d453c8a4f14de439c37e85f305be18ac0e481cf14d629c48b2867507b615fa2a2c50b156e2bac6158c290302035c2a24201873a0b0407e819b078a0ccc564836b06a60d946188a7716020804375850b0a36148462c8c5705df06043134201873a0b0407e819b078a0c44199836506a630c41b68c690cbe2b241b582e10ec61f5447f832f171e0be417d86430d5e1ab456a8c6102fa180c36f90e70fd205c40b6808b18ba026c09080c70b5a003403c417d8d5a1abc1608ad281fb0db41b5835305820e741b2817d01fa0bbc6188b6f160231a4165831702ea03549e887630ed61c3407980590c02190c35786ad0c5e301c1788c610c0e4b0c56a82f904021884850874104ce0302317c2c10c1618a612a86208c034d543748c070c0e3184178c68115f90bbe07e836d06d60d4c1b286010b5616e42db862905e20bbc06a8b5f169a2d9c5b5862d80ba1b02314c3330b6e16e42d582c1214206cc0b9839d0c522e1c5758c331856309c616832109be017432d80fb0e4e1ca43ea877d0fd2180c374869d0c5e1b0a314c6910c5a18a4331865f18bd18b618b862d189d1a4618b8b8b0c5b1f9c9f44629862e07bc02e80fb23d21ca40e7909927a2317a300c5ab0b7216dc2cf8b8d18a230bc5b68c6318b601740e780d525c903f60be82c1073a2b241a98a7701fa167c53940fd86a60b041ce8ac902fa29dc19990a1036629bc1b28a61148e0dac51a836d14f2197c26f860114d218a42878a6d092a03f2314c35305820e74564836514c2291c0be8a7706d628d41b68a790cbe0ccc85081b314de137c3008a690c5a125456286288c5b29a453c8a6f14c203f653580fd0b72293a07ec65f062a0b843b585ab0f5a29c41e880fc8c5312542d585b914da29c452783ed26e6427c23f4601893e12ac5368a6b01b24c720bec2c1073a2b241b6836b06a60d940be86eb26aa1ba428586030c0e18040b981b30c5a298451a8a7914b229cc53783190dfa07c43148b028c5b0c943168aeb159a2a82316c3250a8a03545634545864a2b2c6198c2b0ca61bf426f85450d2118061ce82c1159205f4374860726aa1bac1b6836b06a60d941e28311065e2be4316860115b22acc440462d8cfa2adc5c38b5f15d630cc6008c2b01aa194c0f6839516061bf4316931295fb07c40ee4afb83da077257cc6070c0629844238a3514f229645398a4f03da2b645378b030dfa18a631492711a16160a56cc6050a2a022c89d80c2959306b481d417d86a60d940be8319064a29820bec6ad0d5e190c1b6836b06a60b041ce836502fa06cc1e282f9065e2b543008ac9156e2982564cab3158f2adc5af4ab382ea03545658ac88c032bac51a8afd15422acc0f78659059619f434982df0fde073c0ee8afb15b217b49ca417d8d3a0db41b5835305820e741b28601078a0cbc57c8b03146a2a840be8ac696072c0c523817916452c0e0c08b2e95f30d4c1b58af916d229bc0ba8b208c030d4c1b5836d06ca05cc3008c2b16322da2300c1730c022bac58186fd24e21fc484c93d08c031a745978a6114f2196437e8600965f268c5b88acd18652b1e34e868d06da0dac1a982c106ca2b1c5908b2315d62c0c51a8ab30cb21bf406a8ee50d22429c3fc820923c92c8e5918a6114f2196437e84df27912c8e06a8acb1866268e37e84df13452c861a9836518562c665668a6e959330cc3298ac90d252c2606a89b2960b07bc0f88aae95d303549ba4ad58c0e16541e48ad3884e17cc3104ad1a1621a4a566c0d515974b44564d0af01ed2b1e5af8ab716dd2b1606c8a6c95774f743b14ab78cb243249684aada50e4b42555c65f242d019e9338066943b0e240f6831b2481286e35e93609433172c30c860e8977130c25d86971b5527d60ec907693e327d44f840418d16010250ac9e1209528461318e428993132496e8506941f05640db4a0d997632f437f8c74941706bc03c4a09886e282421e8e5a8bcf157c94185e708b64982504c41925b6012c21e8e7e940f49ec0a99404940b186495e4a03a60e513c2338dba9403093489b49ff84aa174482689e10bb10fce21484c7099247041ef847307e510962a684c520d50fce21291af0b160fcc2ab49fd885e1b4485f93070b1647641f9c01507e527ee6618cc50dfe31ea4fbd1af08d645e496c4335866a0cdc26049f593ea2f343788bca93eb1be437a8bfa93e32ffc5e786ff17f92786263902a93bf4a24a1f49dda6ca025a4edc327065e07924ecc3990471273e4de85fc93930d6c11b49c5937a098c7d549c386324ad24e0c4750aee51824dec6c70d9a457a0e2c1c505024fba4dbc0ad231126ce1c890df02961cfe39f878293630e6c0b8420d83da0a5c10649a98096) (ReplayFast.packedGroup 6 0xf767558eb10a763aa20a5cb61187a044406a848e81e703cc0a5838f0c4e2dd455d829c8297189c5ad40f3862e0e4408880d502961ce4079418b873a016c3579355133a142c28e817d02e60b04564836b06ca062c56b877d1461062e1ce805b0d5e1ba4303817d0366026c07e82c115920db41b5836503162a9c5788b3d165628f418b86a10a8a18ba0c5c0fd071e0dac02d899d0a3a0e7435786e90c0e0f740be81b302e6026c16682c115920db41b281f10be618045218a3901b2062c160839d15920dac1b28a3300b6267428e817d03660c543ca8a2e8c031804576870506422ac43cac5bb21c51c16178862f8e4e4b7a300c0d5062e0bc491345f3954628b454f80d722e903ee0be83bf00b61abc04d935501f60b0412980c087bb1a043418b2684f348dc1fb418b8e0e1dd495c408b8d060bcc3dc847e80b718bc160817d06ca0d4c1b5836d01fa026c0c5808b077e016c06080fb873a1a1c34a86048117099c045862080b705f4343839d077e1a5407d805b05820d941a9836b06da03f404d818b03662b2413c87c70c0216e42db92fb07ba17cca3286208c0305cc30080590e0a04443ca84df131a1f7e3f387828f2b2a6466383170cc61e523e3c6950bda16bc2d6862128ca4bea3cac76127ae2a623b0c11109be485a382c1730c0201645bc87951495180618c8ab684f30e741b2835306da05cc1df86010d0e1a543ef836b023e10641ee85f30c425194301860722ca01e42dc85af0ffe09e434e87050f8e04441a187610f0613643f3c737025d1f1e52289a316c91d8608883430efe1fcc3b08a6718861e1619293be8ec3137c37e8f288e0b300c6238c4516c6310495c81f10f0a435213cc6870dd609e432746018d0e1a5431a86eb0dd251942448704891f1a844d9444f822226ca07dc05b05820e741b2835306d60db407e809b02fa062c1df81b3059a2b2434386950c02181c305808b01f6194431a86eb089e18143b08a43146228f41c7868103e20304a32848f14821c1418c86fd01a64c4a3b0c3170d2a1a1c30586050ca2022c3038173059a123c060805928ca1c140698ad116762b9455482f10e4e25f2382c7ff08324bea302d2470151123e30c808b0c1619ac2d585b70a06439c21a83e526f2002c3a080c0889f194430586070c062a7c5198af715ae2bc435081f10d02113c574848f0fb62bd486a85ab15dd113e192869715e903ee160839d06ca0d4c1b5836d01fa026c0be818b0c02022c30586070c062b24227906d0d3a03ec54f8a3315ae2bc4302832506422bd42dc8ab08c0b1a040f88ae90fb6160c86a862515de123c2d58af481f70b04836869d0c16181c04d80fd073a2b241b6836b0e0a03ec5538ae1147a0c5c2478b3b0b5616e42db8b35157a2c540f6862c891f0e44987869281f70dac1b68705058241b434e86050c16181c0be83bf02e6026c07e839d15920d4c3438695047245dc3f68015001e0304187805901a6501c2dc8761062e03ec393872f0ef61fec1a08693071e123a3b0c681059a290c5188a2d14824ae41c781f106325162247cae50b5616e42db8760889f0d4c04d817d0c02182c0d986870d2a1b7c292848f089e4162045c08b21cd123e04d817d0366180429286df0c0a182c1ce836506a60dac1b680fd03160efc34386950a061f1c873808b086a4c54327848f0fda0c3a3e3c5f321cd1df63138adc8ec30c5c56f8aaf15b62b840e7805d0f511c16331865f0cb22ce42d58b448c030e7437486ad05820d941a9836b06da03f404d817d03162b4a2a2c38f24fd016e160839d06ca0dac1b680fd013605f40d98ac900b628ec5528b3115da0a74a358762853b0c5c9e8405b82fa06cc07e836d06ca0a742a2860100b630dc65383170cbe2634348d3db05c1180607e854502220b041ce836506a60dac1b6809b02fa062c08f81b302e62b24547898d0f061cdc1ee85f31d6204bc35e8eac87bb0e741ecd4092581016e07e854502220b041ce836506a60dac1b6809b02fa062c08f83bf036605cc564868701aa180402d90e7226a1ba4285869d1365016e7588ea31d561a5404585f3086a37bc75683d907ba286c35e8c9100b600a46ce8ea1044a4bea300c1110a0a022c2f984291d523a9494c800514111516160839d06ca0db407e809b02fa06cc5648544853b08ec160839d06ca0d4c1b5836d01fa026c0be811f03662b2436a83ab08b6140c14e854594922d845bb831727a21d8c3bd90810c5e2d7214ec2cd02220a74547854389c23aaa14eceab1d463ac468184e1187a1c1418b866510260b843b08763053e2bec14e418b823e06cc160839d15920eac20d8505031644d437486350d3a1c5c2a1888910de253c0888b251d55150e285841b0a0a047c0b982010a8a137485a8891107a21fc18b93d11e1a1dac3e3843b0a851516442884d05df04445844201907645844318879062e25f484d93d08317106c8a1417d84a60b0404d80c30c52182c89d409b86d60d4c1ce82c103360f1417d817d013652044d8801b0a3e439c04580c2813705f4305860703360e7416083c506660cbc18882fb01fa2b241b6836b06a60d94343809b04021bac28f851b0a42062c65982ef0a8a182c30382cd21ce14141e3809510e621b441d8861160a218c06b838f1559025607f82672742025477542ef873a0b041b2835306d6))) (q (q (ReplayFast.packedGroup 6 0x25ac381894e90132adc4044ab38df22acc4614ab788460074518c37324e520261768205145e1fa41e3873b101228c455689bd1a920ecc6954aad9a960ecc6964a31840a2262404c3c7101226f46a58cdd041234da44cc011002e4232404cd4919b6082469a473b803a00442b981e485db1cec1768685078e34344de42ed85da1cec53c87e9079a0f244048899258a407c1d385bf2576142c4b2831f0e06252c8168517111a24fc06c9065094a24ca44cc80905da1cec53c85dd0fd20f341e488990d2a186480e8a311156257c2dd8925137a0f1c1e4868b1aa60fb44a04a31863e1be44ad89630caa154499948998846106c2fd8ab312c92026176873b0fd217ac518873b0bea15bc21183cd003a0f2c3e5d085046d0bb639d8a7910121fa4211841b0796226c556889905da1a1c96286a50bf6344486642ed9226177448b89110dee17ac2dd85a312162434482890f0caa15442b087cb0eee1f543f886550d260bb4192858510920fb424e8908955b202439d85f112212aa61f689088e7729e440485dd0fd22adc5548aad147a18642d785bb0b46292c5268abb12261cec4868915155e4f2c32d85510dfa220c285856112161f2c28b907b12120fb406c847e95771fa455b8aad15522aec5598abd92da1bd44b54abb956e1fa44048aad147a16bc34a868714d92ade53c88090bba1fa41e683c9113622b45308a730e02407c45488a3114e18642db85ab264a4f2c44e88a510fa142c28b865b0aa222842b083ed01b21f2c83d847e8e77244c48b873b12212ace37f86f912de17c44b44ab18fd22a2437f86f5264a25b2557c7e9122a244c37886fd122e4c944854aad8846106c2dc85b30bed20264048aa704aa2aa6211841b0bfa16bc7d54aa788460074552c35715470db411b48998846106c2dc85b30bf520261e3801d0022202445486950be217ac44a88a503c60da444b81d110bb34dc4de4809945e1fa445688a90c32202445586f10dfa22bc451839d0dd21bb4992869d0d62142c28b887d1132228406c885d064e225c98892d090bb42840b981ab089e2172404c8a9115a1774211841b0b3e16ac45385ff114a154432d85610fa220241b5835310ba226435086c309be138445184a7113d2a86454832f12212a7e0d4883495131bfc380894c950f215437f8848950b02940cd80a894f3108c00e8255046529de1cb823894e722b437a88ae94e306cc419408f83ea023a537c6870d4a457a4c7c313131d29b6211841b137a09542ff4a6b88461514197818d0c2d29a62a281a70701299e49289270de224a2463c503118d298652788ac94b316cc0ef4a4d949a2582527c89b0dfe22aa526c95f0dfe243a525c905124a1bfc4934a2f8fd2187c5178d230fe528be211841b04be17f43428687145e29264b489650df22442517c357145d291e15a8832948b22a40e788ea806b00d47df85411e6d2906210841b095e12d427f4a3d92ce259437f8910946b0f1c51a8dca946728cc4a54a39906e06a44a74a35878e0f247df83ff1f6928ce4b386fd12c928c64b486f912c928be211801d049608da516c9690dea259a504c05d10a527e602e8856939f0cbc15349b1803a004400b801b27751d3e210874e90e721cc1f6886c934707dc2ca499d86c608da4bec9c903bd236e92c89068efb108c3be488188360044049836b0121218620d80110036025c43a817502fe223448883530f8e520a423c41b00224e6a41ec43d1d11204e2b989c48fe7108c20d825f139d061695281848fd33c1c1e487df886e3bf23e3c2fb21b91e56214846d266111ae26283c708e611ac033477d803a08da3a7c01b023a0d7c09147398692095497747299e1e14d47844705a1a63baa317c6850971189e4ef842b07c51806a4e81208be70a1c2eb83470471158e20491f08a8b0cbc15e90a08a3b05d495f422183820934110450391ae1bfc46a4047808e51fa247c4d124910b761cd8399014d062e06a838b212903ee19093be81bf0ccc07d818b01be30441cc82a10789037e0c580fb01be2a14199851d173a0c8464e85ab0b3e0adc64a8c97078a0d4c1b2839b18aa30d45b982cd27d20bc43b1418b8a3a062a153c399054e0f120c5c33301f62f5c06f8a85173a0c8464e85ab031a167c64a8c11192e073483e818b0aa21d3c65187770cb6177c2b140fd8cbe072c07e82e283170c841b48c3503960b7407ed2b101f903ee06f8a8502e627e40d38b1d03362dcc07d80d506d20d5c61a8c55062e03dc39387290ef642640c540fb81be2a144fc819b16e603540d98c93034e2c740b98ca309be05e461a835118aa0e4408880fa82f30c5c32f90c481bf123c25a8c930a8a30d41b38001163a036c06f8b730a52322c2878179095e32241b484dd0a063d422a2c51d173a0c5425a8c93095e128c6448c8b0cca0b843b587ad27ce4cf458e84db06de328a28ec5b91939123e0d689f884f30224061418b85c2188c1a1414ba1324e8a07ec29327a503ee3ef93cc81e70fb46e7409b8d2a1a1c1ce817d077e016c4ce851d0d5e1ba4303827901364d54285836b06da107487284d1036605cc07e82c115920d9407d8059031603cc0a58a49149a137c23dceff07bb10dc77a414b82223aac0a58a8709be2a220a5c1110722036422786a108f62a3a079c0f302960f740888b5916ca0e3c07a93dd0e4d) (ReplayFast.packedGroup 6 0xf341e383cb05d927763f484210836141443c85070dfe129c43b49b392ca25a4378896690031bdc4b24761929621d44b488fd111a214c08880d50a2226ca38bc4210cd61c5a176cd0d1b7501de17680770ec220040d388329003108c00e88010126108400d89dd023a066c419476185da05cc03b842100360d941b5835306da23ac43a812111fa259c32f89dd1102066c0d681b3111a214c4a583170ec1277643a842108360f1c3828a710a090bb6211801d13ba08cc03b82ed055a20ca4eec2ed00ee291a4ecc1d105bd087e10f942090c30ad4517485f9dd61af477743ff8836004404882b5012d0bb603b83ab08420f1c00d82ed06d60d4c09083ff078a0cc443a8aa11d5e22041308ed7078e214c7648eb7041221840558da287ff108c00e89d885db004400e80770846106c4ee8423078e007411b835506922b2a03bc42308360074008807713ba094c03bc2ed00ee0f1c3f4842100360ffc1b5835306da0484757887910ee1bc443d809b15a90ffe03b83ff031a0bf401a82ed14f21a543f48ac5117e217c46086f1272a230a42fc3cd078e0f2c42f43ff80ee29e400b83ff014a02a41cd83c505fa0be41978a0290bf0dbc6dd81f910bd280e34a8011002e501c06348b986a608e21ffc07714f2108400d8adb06d60d4c09080c315a90bb603b8423003a0ccc0c682ed056e08ca176c07706660634211801d14ee0f1203bc2ed0b6e16e403b83ff04a622e203bc011002e01dc0d6807887ff22e401a82ed056e0d4c211801d0b5600442dc836503ca08e41b6859f0b6e18841ff82890182206a1ffc0350c420a2406083ff105d22e601a82ed0d0a16dc2dc80930d2a108420d83cd078e004400b801b07822b1444a88b5103a069c0cd81ad0366217c08e884100f201746c38d9d0256280c6e542ed806a1a54555809305da0f0456288b903662072562c3c7084600740088ac523260d449cf48b98776024c3f483cd078e0f2c00d88bf1172217c37b86fd1186230434392bb1b7605443824adb88465002049c41b0022024a555c2b702e600d41e38eef0fd20d941b5835306da188456d81b3033e20d440b88371046208440c86bd063204445554adb86a60db4211801d159a2b66305823895af21e443b86fd10dd2b561e38eaf102d2b4e28d909695a30f1c382854d1d5d2b169018e1094f30adc211801d055e08ca517c465046521763f48423003a08cc11b84650c160d5c1998acc8e0b1c146fb480186ae08da176c423003a4d9a01ac035145e0f2c42e86950c320bb44008a7907320a3c12a8ad106162b4c7d5480185da2b1434a8035145e1fa41e683cb15a20d4c1cb8fab0ade42145668801078a0bf4569c34b21992b46211801d04aa08da566cacd15a22544378894e95a31bdc37e896e959b25ac4b686f31299200600b81b310012ace1a8823685df222443788f905de213a4fcc3c7079227e2176c85d0c3200d41768205078e17c42f58ab306d220247b2843b1ed92b1634a8685137a2b121ffc8371042209c41881ef07fd2b16562885d8846106c42e82550bf92b2e757887490bb0bb41028acb15662172049c097034e024a42ec03506d20bb41e388bd11d6072c69a885c95970db401a47ab8ce211d21ffc3c707920c5432f81cf1ec63d941ff91e8806b09541e3803511660bb41028ab312221fa4211801d046e1eac48681cd1d911eae1e683cb0b5617ac2b78913122a42143d54ab3803a00448fe4a09879a0f24304901c93f33d8c21b8f649013375c0e581cd11cd15864828a6d0b6228f201ac2ed040a28bc3f483ab1012158401a89f9155a0f1c7c683c707923e2c1ff8a08955b29b451e85b1124529b62d685ab1495282644c8dc293f3202451785610846106c2fb83c70c323e541e484411f1500d61e38a2f0ac20f247c588090846106c01a85f70c3211047ca40358fd20f1c51785611a960f247c58d4910120bb41d582050796433401a85ad0b563e3452583ff1b860d2c5594035945e0f1c2b0880907560bb410287e90022005c51e85b1006a01e46e18a0912451db64fc8926806b1fa440483ab147a0f1c25a8a41006a252a2b0c80907560bb41028a2f0fd20f341e380110796005c1d982990ac22ab43b68a6d0ae615bc7959085041236c45598a3d12ce16c43808079096a252a559c56f0ae6004400b85ad0bda01e41bd832b05d129b61e38d2b14d91db61d983c71a5628b45598abd0b5629b22b0c2ed053220242ee87e90eda28b45598abd0b6e167c2d58561158f1c1c4b786fb129d1c1e38086f512a11586383819d0ac11c1e41b86f5107115861d783b3063608141e38011002e158441b896f124e258444881af0cfe07bc42b807900ba035466c92288ac30ebc18d8205078e004400b86f5107224a44b1895b112606bc34081ef0cb6154442c80790ac2017406a877719b21c1a3b6c2ed10120eac10287e90846108420d83cd078e00441e5801700361db42fb8a3d12ce20cc2b785b10e024214491894b11fa06a40ce81af10ea0474446885300f2044402e8dae8edb202417686190eda2b162d582551f551db63f483b3052e0eac1e683c9118e407c9aa93cb149a1a74358850b03de2aec3b68a890dfe2ac428b883511fe223c4a081a901b2113c43b476d92d620dc480894f035206740d7887911221db442b4abb8e021c0c4b54ab79512)) (q (ReplayFast.packedGroup 6 0x764281885f07d61e9e27b85810f3b1a1c388c3cd079629c22c0c58112a21be44a645818e061bec4b645038aba140a2bbc9690df6252a2aec68514060faa281c35b0a0623bc56f8aea8a070d6c0ec83eb10be1fa438085030aba15dc4fc88e48aef00d41e38eef06b6177c42f89f91162100c410455d8cb61c0426c88eb1296126c0e784f1127e263c499844d10061daa281c35b0cb607643f4870107d6136442f850311d6252c24d84f1127e24cc22684610f5e1c3c96484b510a5140e1ad865b03b21fa438083eb09b2217c01a83c71dde1adc2dc889711460b2c278849b113e2284341844d08c21e9c3d787110e1e15744c7435b83b20fac42f8077006a1fa41e383c90a060d6c2bb8ad512b222943808955128e168c258849b12a6247c577893c8aef28f453085af12b21bfc4ab4503879a0f1c27b85030742251c38189568a070f341e5868514e10d6e0ec83eb09b2217c01a87e906b6256447386ff0e02197c4aa8957128e13c424d892f127a1134417846108061ebc404870f131d0d6e0ec831b07d6217c03b80350fd2108420d83cd078e15fca2d8ad50cea28f427f835b12d62af447693550a0603f445f8835080706a455d435b8fd200d40ec8ad510be1bfc4778a39215223020ecc3eb00ee00d43f4842108360f341e381d906b615fc56a866f0cee19d42b08913122a28f446e84ff0de216bc2cb92d1122e226c48787ef0fee07bc2c087d50f3a161c21d840286b70fac42f80770fd20f341e5890d12fa1a541ad891509ee242c2bb889b0b72244c37b89170d0e36ea2bbc077121a0d6c48a8035078e3bbc34a81d907d6217c1e683cb06ee15dc6dd88091a6d0d6e01a83c712fa3bbc0ec885f00ee1fa42ef88b30fa2244c37886fd122e242c4fa835b113527d61f5885f006a108c00e82b3027e0d7c55d823915da229e1d3860b28c51f4603b803512fa076442f835b0b72226a1adc3c71dde29dc76441d992fa217c0ec8077121a00d41e38eef0aee2374331835b1392244a2bbc37506e224542ef88b286b724340e4801d002223740f293770b461da448787d1155507660e4885f00ee0d6c1bb837103b2245446e889b0cbe0c5417190990fe225f44e486bf12250d6e42f8077084615dc453835b2325229e48a87e90846007400881df0b66244c51e86f1122e2bc44fa457788460d8c8c943eb90be229c211807707d62be448a43eb878e1fa401a8577159601dc1f58ad5121a2a2444d81cf039a28d2544c5b912210fae1e387e9006a15dc56588e30d6a01dc51e8a890b4616ec48783eb12092a2603b87e912261bf448586f1122e00d41e386b5147a3bbc5278a77121a15842cb8581121d29de2ef81cf146b22cc1b888dc8b030fe403b8035078e0f2c1e4858107da1714484945b218d15de3f4803511c60f1c35a8077079a007400883cb079229dc4898a3d0cfa1bc432986fd1dde245c48586bd146a4d8c52785610aee165c1919085121e23cc0f783ed1212082c24e88832436212251ac5bb044a28d44824a7792fa272600e80110b5616e49b1497d80ee2442474c3711391229e42f8a7712fa0dc4474824d114d23a64be83c70fd200d437f86b500ee28f44749083057220d2474c7e9006a0f1c37f8a8907662a7c96348a7878e1fa401a8acb11c61c0456a88a712962554475849b127e073c47488a895973dac35e8f6691d312c42d3892307da2572471c3c707923ee435e8fb4914f00d456a87e90e020f1c1e48eef0d7a3ed47b385b91596167c2db88e3039e228c453889d07da126c45048e391ca23a446f83ed0936238a565c3c9078e3ed44a3859f0b6e254c48f8a4787da126c49e497d806a25f457b8acb0b722b5445e89550bbe291a565c03515aa1fa41e38eef0d7a3d9c57d8acb0bbe20244524afb878e3d9c01a8ad5112a2604404497d88460074008897d084600740088af70b6627240f34af78fd21bfc35a80770846007451e8af7157929de2118a7710be2be61bb899d803a267253bca7710be1fa44b586f912de01dc51e8423003a28e457bcaf104652bd61e683c70396073447789590cee15fa578c423003a4d54358823695db005c05180a50c164c9255dc423003a2aea51cc7e900ee28f401a8423003a28e441b8abb81120ae4061862106be486251ccabb14712b1615c883694ef217c53b8ac506e22b8456f8aec95df0fb47734aed91de00d456a895915d722b44fcc1cf13f12ba6335847495ab0f341e38ad495c32b7400e801106e22b7c0f24ac594ee00740088ac515ba078c56fc5b912cd2b762d58966958b217c01a83cd078e2b2c5628ad58cd215fa565c423003a2722562ca7712b22304211801d11de198c80d81d10ed21f444b3823314122584555c5510ac929de42f80350846007433386d30d560ddc11b4a47878e3bba4eec3cd078e15fc2d9942090cb199c969485f90be218c52388770d0a0b4c336915f076e260242fca4710ee277403b8867006a0f1c1e5831310be21e433384750da64b4c43586ab10f619941708865286a1d8a42fc9dd006a1fa41e3885e948f277403b8867006a1fa418f86ff0e061be443c886f10f64b4c81686710ce6216c4358863134220ec523854f0a16145c899886c948f21bc0d7881693bb01dc43387e9079a0f2c4ee8a4710ee1be443d868714e31a546dd4a4780ee219c4ee86851407) (q (ReplayFast.packedGroup 6 0x223c1c58a3d063a05ec06a81710ee205360a686070c1629340f888c6829b07ac3f48a3d079a0f242ca8a4d03e207bc4638a61074e4f2c155850b051e02640a6873f0681064e3f48a3d079a0f243408683149a250430385950a2e0c1437641718fd21bfc098888f07161dfc83f41318fd2159455b83ab147a1bfc1e483a903262ac4569851b04164b0c301860b11fe25045268cb3118e405c16686a103e204c43f483ab147a2adc2b2851b07524b0c52681f10226036c087817121be02645768781269a1d6c530829704dd04c642a831d01ae1dc43bf908082270ea40cc945481230ea4812407780ee044c09287e9156e15942ea86ff075600d41e48403026223b4048854d095212946c98855149605fc1fd8eba82631fa455b83ab03b20c4c9e8876b0e6e1fa437f8ab70806136409285650baa05fc09883c90a9a151c24981791b263afc23c89408807118424988ed0952250442a817f01ae05e2089c1250fd21bfc210841b0a0e24d4270847a80ef049400e8011080601dc2818577022616c42db85bd12aa079449988eb1152073c2708ece8227140c092840300ee1fa41d580350fa619ec2cf85b90b56204c35e86bb09c22384498889f125e0c4c9e88551039e044c3b44813a63637f233dc3c91266248c270867b1de91f4e09280770fd21c0400880170fa6248c48e85b90fc712d403c47d38fd21c0400880170e0e01e425a87d1806a1fa43d3892d0b561ea61e889468e0f00d42d985b90d6f25541e889328aef049403b83c90aee2c94270812b126624e42cf85b70baa126c49889191d4e0fb44954577824a100c23d4503824a100c03b86850fd2108c20d82d30cda26048af91690a0615dc23d467b87fa36a223dc3c908f515de34286bd09c204ac4998ead0b562712281c41b024a1ddc34282d313021fa46fe86bd102637fa230c3c707960bb633c8474812304943f48ab70aca17541d58a3d006a108420d83cd078e00441e583c90a0e19e484288ff0a9a151c25484a510aa292c0bf8e9f1c160444048888f264a05ac30c93a083b312a45434077894e1c5a01ac67b05da07640928403006a01dc1be834908c107e65638917122a1bcc48541518aee244201ac423003a28c40fc87e9006a054433d8a2d0b7229cc2cf85b7078e004400b83c912de249c4b086fb129e12d424d80790eda37244a141f98fd200d40a88423084219ec34282d30cda457c3598707069a1ada0a8c67b0d0a0b4c336915f006a076409280770fd2108c20d8917122a1bcc48591690d6d00d633d81d9024a01dc01a87e90842106c1e683c70796006c1e481f902a22454281866d210a048447986b71216141426f88e31e46244408885b70b3e220c482890f04162aa2281c07703f2054448a867b03b204941e683c70796100c1be90850cd6241c2708eea83f319ec1e386671a1a29ba0a8c67b03b2049401a842108360f1c0a884af0a0e07e40ec81250cf60544257841b0842141c1e389371dd613744a785d508c105460a881d9024a19ec2018035078e07e60fc8eee8807108420d8505094e141a0fcc7e90d7a0764201812500ee00d41e38503070607e479b825d0766420a0a8c1d9024a100c00d807708360f1c42b817f1d6e0df484b815121ca1182201c67b03b20494210841b079a0f1c1e5801b0cda421409086b70a0a100a3d3c9670e02252a3bbd39713011ade33d81d9024a106c4c0939715a116062c087e28cf7076409280770fd2108c00e82ed147a19ec48989150de21bf448b890b0baa1adc35893550466094c56846b783b2049403b867b0fd20bb448a89130dfa242c37889170baa00d41e38a3d1dde1af435b8423003a1ddc4418ad9155d1dde47981250842106c1e3811106863c8c3c185070e6e04bc0ba87058952212233dc1d9024a106c008939b03b204943f482ed156e15942ea8ad08cc7108c00e8ad88bab108400d812115a604722b2cabd0dfe1be44b7455d835e20921f5c6870d4a1a548af42ed85da0faa281c1d9024a108400d84610242054484b43eb83b2049420d83c700220fac0ec81250842006c9734461878e100e092841b00220fae9cd870485db0f341e383cb1a1e0bb2159c423003a0dcc11b41d98fd201dc42f83eb03b20acc23084030f4e072400e8011147a2adc278850314c20794a10831b14da165c52681ef0aba1bfc16f88ee8abb28f4476893512d619748f4805900ba2a1c41a81a505721752281ca3d0b5e168c52685030fa61ddc38787f10aba23b44c7896a8abb1bfc96888ee8a07140c37f893712b2154432b85648a07255c4b5865b1555118623081d90fd2217c2ae82b30806079c57081c907d601dc00e801126c6166452089c9155a214c47588a912ba017418e865f0f511186159885f139216cc0ec87e910be1574159840303ce2b8438081c907d61364475894b12aa198c4c784f109361dac499893f0f5a113423041e7803a004452c81e685670acc201c85f08460074474435b856208ca159c1d907d6217c03b80350fd20f341e383cb06b6156428187d1147a2adc77784f10cf6229c4b588ed157a177c84288bf08062bb41e383c90566293c0e78f630886399a159c423003a0aca453c50306b615643e8885f07d61fa40ec8ab709e219ec03b83cd07961bfc37c896f210a28e41bd42b38566229c11c480392961c0c4b247d18fd2) (ReplayFast.packedGroup 6 0x251c25a85ab0962247c0088017079221442cf85b912a601e4452805d148e3692106c5b70fd21bcc36a867f0842004400b83c9041a0aac189892d095e125442785b91276148c2cf88a300f2035c4a4805d06420fb40f7937319be37443ed86db0ef10c4e34a81f90daa0a9425a84a711c20c4c0e7831a8627129c24d892b0b560c4c18dc5b9113d0c4e426801d0022005c1e4820500ba079403c8dbd07da167c49842ab923a129c48c420d8fd21bcc34a81f90daa00d41e8891d0b3e16e4490889d054a237c106849b123508360e78315006a0f4432d869f089a083438782e2854b1a1421184210cda08468af83510d6508362a8867f0c620b2c16688df06a223d20fcc6d500ee00d43f481f9094e244448381998b5612c4486818b87a2241203bc0350fd20eac03b86d50dea07e42b28a2d0962129c2d58171924e022e49b83d112b101de03b896f0fd205c41d5896b063e022c4ac8655031633bc0bd418b80ee25bc3f48171156e0eac4b5831f011625640cc8a4b0932250c32a867d264a49a4448890107160b3406c876f0fd228f40c585bb14c106664b580350fd20f4449b93bf0fde1fec3ea907b02f64c944489269120206642498942833319f406c937503071fa41e683c903d6165452681f107da231c23f850b279505ee51e86030c16181c4638a4d03e24352045c1990fd20eac0b8807712de28f42cb8a4d156e25ac18f817b030629840c58a4b074e182c9aa86ed264a1ac42858517112224044a1838b059a0fb406c808a83331fa41d5817100ee25bc51e8597149a25ac18f817b030629840c58a4b006a231c14b820d11820a9410882ab0c060662155c7530ff61d343ea85830c4a1a4a152c3c908020ff441b82b91f2d083614b831f07920a94108820d08020ff40e48af50c3e3e5a152c31f0e9a1d4c3bd87fb0d260f341e586230ca240a4136d085120106662f68ac50c41062e51e81ef03da293450488c683071fa42d78a3c82f705c43f483ab0b5a28f20b8c07715ba01dc01a87e912b205c40bd87a682e301dc4ac803502e2253c0bdc4b1124e0f44253893682e301dc4b7859f12c2256401a83cd079616e42db88ad124e0f4449b84af0cd6215c8428183120207bc3408387059a12bc42b831d00ba12544a180d7206a261a098c66b031501de3f483cd07921c0403b813102e205ec4378ac70f4e407c9aa85ab129218d44a385b911460c6c0f785b7123a1f44257884f00ba1b04472818b865a2724174417b82e201dc0988035094e05ec0c584b11412084c24d83a70c164d5499286ed0d3a1ac428584b50b7206640d2838b051e227c498884d125609b447b428f87a222944a98851127a23ec136c31b03de035c1f682cd0115066644e8919123e212c48d88f512420c6c0f7865d01ae1a0c22682cd070e4cea0c5c17b006a1adc0cc417b8fd20eac1e683cb0b6619a42cc84b50b5628b449988a910a6257424d908506361a040f7893f11fa113406b82cd070e0bcc3dc847d07da2ab20b8c07702621fa401a81710316129c136817b145a12c42d5821282f700d4211849b15a64c94048869d096a12c40bd85990b5618420bdc60302f6248c44e8919123e246c47a86070cba113416682798fae24820bdc6b70c0e09bc1e888cf114a254c428893d02f623ea137c8cb113e24c4426892b11ee05ee14b868100ba035c0bd426d896216e43838922842724a44ad83d11271062e3f4870107922b1c3d388cd041624ec2dc87e90f4e228c18d81ed052e167c2d585b71292251c48e87d107da12bc2c2884f0fb61d4c9ea417180ee04c43f4870102e21e9c46688890b72228c14b87e90f4e2b1c1e683cb0b3e16dc4a4891d0d021f44257866b109e421406a805d11f205ee1668a1c82e301dc098817b0b7201dc09884a702f605c42d584b1006a167c0c5892f119e222c48f88a512a6126c14a831b03da24f406c844d07da11f425a87b710a21d449ea418b8cb6177c0c583d10425062e44e88c903162482109c8cb113e24c40c5c295063607b40e68551255905ee09887e9079a0f2c51688d3111a129c24d8389126624fc341821312aa16cc33488a9096a421418d81ed052e214c47e817b059a062c3c44213806a0f440ccc4b1124505c603b8131006a00740088017003612c40b888690b5652bc1e884a710d505c603b81310962005c0548171033216e41094199916a06644134213894e00d4109882907a216ac4174213896200d410982b904d716ac25388bb07a222da109c011002e1f8c06241a591160f4444241718352207c0d4881900ee04c425881a5035205cc413881501aa16e440d805d03da0a5c39541499242168c44e41318fd21bfc1d5801710ee28f455b85650262052447f86b126aa02a40b888bf153e20d40ccc2b904f105c6211801d27d9052609887e907561bfc211801d067a1a840b88a8702920c4c476819386e208da0a4c7e904da2adc19e83ab0aca064c51e8149033222fc15286288333108c00e823b046d05261368ab7034a0b34447838b075628f41e683c9118e20d40cc88bf052a084c3bf87810eea1d6c3c583b5029207ac0f88595149905263b8814904d509b655b81a5111e0e2c2b283ab147a180c303860b149a231c0f88835033222fc14a821303b31d5c1364199857202244cd41718d420b341d587e90dfe2adc2b281930262)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc07b8073027e03920a6c5ab121a00d4257890707a212dc48240e5922216ac48680350346241c1e885b71209024e03b8073029a01cc03b80f7094e241c32e849b121205cc01a84210836219c28384e10aba241c22683c910923bd423187af09621cbc48283fd01e901ce07b8421083601cc25381ab0366141c07280930c8e152c83640e580de20e2049c3bb0356006c2538011036206cc0cf83330d0a007400b849b01d60c3c0f580e51046024c1b28981042a4b8c41940e5884600741a992f724d1024e00d8421023a024c43f886311c204442a14093859a006c210811d01ca0774270884d110a024c49541dd9d56044440c40e5859a216c41d886d01270e4418b80d5053a1a0c81b407387761a54039809306d603dc38b83530b560f040378423003a08e412a85b7006a4e54109409381ee0f0404980e483470f1c1e58ae881cb16ac7d5806f0846108420d801d046e0d441aa81cb03ce141443d8951118623c44ad84df03a21282039c4230842106c00e8073046e0d542828423003a2acc211841b0bfa03dc0f38ad50e2e22f443a8955164a33da039c0f70842106c1a9836b0a0a1c5c0d1807300361084090894b11fa077443a40738d0a004400b8197033603942de807283bb24cc85a888c834703dc1b587170842106c282806f12d21a140d1869722be1b7c4a58875164a1ca477f41a3906603dc03789690dd21bb4285869d07820dac1b287170842106c282835302e601dc01a819b15920bbc2928201093e19ea07bc7e9034607e410680f70dfa01bc0ee89b0841b0b040d98a3283f3068c3f48077147a07e430e8aae83f301dc07b87e90dfa242c0fc806f00ee0dc448b41a38fd203dc37e806f00ee068c48b890b041a0dc62a59096841b1fa407b86fd00ee068c485820d033a2092106c07703461fa407b86fd121607e60b9812f029b06a4412412f80ee220c47986a10fd21bf44858867068604443bf87830e6e04bc27089070e0a0e44166806f00ee245c3f48a3d01aa053498f41a38fd203dc37e817300de007400880170036068c09281dd159a28cc9dd839d03362b24444884f039623e416686a107222634177877f0a164c7c89a92c30c1625240f888cc83bb1fa437e81a302e6067c0d981b11066206441c881503ba072c41141dd81aa0e7441982cd0d420e441a1844f0efe142c98f91352586182c41881f1103d068e0d181ab0366205a0d1c01d0022005c00d886f034e4eea07bc0770846007448980f706ca2aca07bc077122623b40ee80f703460a7442a41a38fd228cc4a68077122601bc4b684210836006c0cb81a3111e047443b850509be072c85988fe8397108c00e81ca81ef1fa403b891300de25b40ee8a33084600743b1877b01ee21540cb81a3111e21dc4c688ff03971ac41a98179a6aa08ca07bc06f12da0f2407b80d501ae223c105894081ef23b40b9817880df01dc3f486d503f22b344d9806f0de2244c07b81cb03bb06cc41a41cb8fd21bc40ea869f03ba0e5c476865f0836007400883c506a60d5419788bf012e21dc45581df041a072c3878ec71d6637cc405812d04821b0a0eec7e90de223b434f867f0846108400e801b11fe0e4c0ea877d06d621dc09081dd11560cbc0c6823883bb1f1c32f831506e223540f681dd078a0e6c44783418d220d0a0eec2cb05ee0cc442a93d10ec607741a0909486e30c541658399141206344af833103de21549e887630ef642541a1834181ae223c4a0851902d90836188832f05c6072c45540f783f201dc3f4806f0de2244c36a89b3159a108c00e832701ee06341a8823883ab0b0441a40f78fd21bc40b9819f036206ac447885510ee035407b835111fd03de34f83430222113c3c185130e6e250409784e1092624d2037c7e903f21b545668077122a25ac106806f0966215c19281d502e6067c0d5889110f2035407b83510e4e24043bd86a30685075603b8915041a0d9c0ea87e903f21b544d98077122a0834193818d159a01bc1a084210836005c00d85070a9e1264295839b078a0d4416080a5290107563f481f90daa26cc03b891506e21f1a037c341126e01dc48a820d064e1fa40fc86d513661a545668035079a0f1c00b801b14ce0f444ac867703fa0ed400094b3061a01bc1a881d4876b0c9c00880170036076c8488351115a01e40ea876d19ad0d060fc8077122a1fa436a89b306820dc6160883686831b543f481f90d2a01dc48a820d0cf207f4566832706820f120fec42308420c241cb81fc868306cc41b420d83f225ac3f486d5136623bc18c8659041a16bc4ac831ba1924efa106c8ad03f223bc10688ad12b2073c4b5865906324efc3f8909905c50836106893703f225ac477865906320b2c3f486d513662b342cb85ad12c2299c0f7867f0952124c349885712861fbc06b83ed0faa425436c8586841b23bc18d820d11590c6e3f481f90daa26cc01a85af0b7625641e88a66862706cc1e2420d83f225ac32c86bf0fe2426418c82e083f31b540fc820d054b0b4c152420d8fd2083418984a7126600d4475849b096212d449f892310a61adc18b85b30b3222a44ae80f980ba0fb407c431392ce1bcc4a5420d8b6e16ac10689590daa00d42108011002e0f2449383d1126e0c4c2cf85b9095e12544a78961115a01e43b689430a4614341f68dd0841b16ac3f486f3041a) (ReplayFast.packedGroup 6 0x206c417881d103e194c0e6949e817f024c039806f006a0ccc07284a7017e16ac258821321420b0409740bf81ca12c405f40df9012229444b81d1112902fe07284a7012601bc01a80bf054a037c109893911e216cc2cc849b096a22bc4b1894510b20c5407c40bf81ca129c04983330d0a01cc01a90a10d2a1fcc0b580bf07fe2204044836708ca079c56a817a817f01cc04980e50666428434280350d2a1fcc0b58183094e02fc0c082a1025e039404980730cd227741b385d501e6205a0c0c6850d2a1fcc163825915aa04ba05fc07301260ccc85080e5094e00d4210841b002e119405f82b501524c9428d93f50a9e1664283836702f705ec0c083d1116a232444e811311bd060e00880170fc5060646788a51176044c473417b913e232c45b811311c105ae25380350b660aec097c82f104e0f4441440e581260ccc039806f01ca25a4850812f057620ca097c09302d619ac257812f00e60ccc03780e512d2428434286950fe60f341e4817b11d61c5c1b588bd13ba170c80f88531152234c18b80fc82f70f2c1e6866b210a108c00e8365046d05ae072812f124601cc049833300de25a485086850d2a1fcc210841b09fe05ac56a825903ce19a421083cd0796006c842836702420ffc07f887482d71adc01a41318f5224b2097c4b7012612ac072801d002204bc47583650b7a16c40f18980825f03944a5865f1266214c26d829d0ed61eb424f933d127d0396049807300de1fa4210841b01ca04bc4a880df0956127c27f89390a46136c75e85391e1104be19990a1058216dc41340e581260ccc1fc80e5025e16ac34a8685012601bc01a84230842084c478866b042104be0498073031a108c00e8d3d214103961fc8093066601cc0c685ab00de00d4072845b07a2084c46790a10a8a0adc4528113117503961fc8093066601cc0c685ab00de00d407284af0426232c8508545056e227c45b8113862a03f2072c093066601cc0c6806f0b72039442c8843107e428418a80fd056e2102072c31701260ccc039818d0b5601bc2dc859f022603944ad88cf214203f415b88ba822722bc85080f78582206a072c31700ba1b04069c1ed03de2342049c0770126237406989110b56167c0a6890d121e212418b80e50b72226c0f7862c81cb01dc06980f70842106c48284ab09fe039207bc0d300ee24442538907033200d2069c0770126237432f82cb00de245c3f483cb079228f448986fd0632242c06980f71212082c248849d11060c1c42486ed25860b843058a4d0ec60bc446340f78fd201dc03789170126237432f8a3d12260c6437e890b01a6425c47986a1025e03dc55781130c16043c463838f070a437a07bc12f00ee244c3f480730126237432f8a3d06321bf448580d301ee292c01a88830952241c1e8890d0b2e29341f687eb0f621a4a097c7e900ee01cc03789170126237432f891306321bf448580d3212e03dc23b89070a9e13c41be40f78932153c48484d9094a241c170933d0f5a1daa069c0770fd2244c37e890b0126237432f806f122e142c28b851b1212220c06c80d3109203dc52581310fca04ba098c07712260c6438587b2825f129448340f780ee244c165831901ee23cc09787b90ff24b42097c0771226036433e87e9147a01bc48b847f07da243c90d8607030503de06c8077122619f43f48a3d00de245c1e683cb0d62421493493550c06181c4638a4d072a07c43b982f30fb21ee486a87e5121a19d448340d380ee01bc48b87e912261bf448585171212146c44180d90a16024c46e831909524194483409380de01dc48b86870fd20f341e582d30126244c32986fd121603dc433813122be421434e88f302f62424069850b0a36220c097834301b205d43bf88490f6a12a43f2890681a701dc1e583cd00de245c098908511e60b3403980931226194c3f486fd121603dc34382d322be1a742ea867d147a00d40c08883155e0ea4089816b0c06182c303816d109202644638a4d01a60c941c781f10ef2153c833880b09b20a4436185dd000906061e583cd00de01dc48b8131210a01cc04989130ca61fa437e890b01ee219c210841b028a04bc0ba88490952141c2a7417b87960f340378077122e04c484280931226194c3f486fd121603dc43383c904161274441812f02ea2122098c07700e6024c48986530fd21bf448580f710ce01bc48b80350842106c31a86790cee02444838507121a220c27083d1149612642a789090a16491207bc0770fd201bc48b8131120e03dc52584991212060431a86770122243444180d900ee244c3f48a3d00de245c2dd8a6106461a4c83287ef0a161f540bd86e68303244c5258499121219f451e82d30d0e0f341e5915f210a1a7447982cd0ac216ec2d0890d14c229342a883230f9a4e8a07bc077026203dc4834131878e0f2c27882ec81ef01dc0378917006a108c1e6801d07960f444868677210a064a049c0770126244401a85ab0b6e04c40c5890c812701dc48885b701262412079c4210836129c283877701fd024e1fc807710ce01cc01a84210836004400b85ab029a16e44868849113601e41e8805d120e129c485850509be06046da407380de01dc210841b079203dc03989170126242c488859f121e0534424819f10ce06dc28284df041624242dc85b71132226c482805d01e5062e0c58906833f)) (q (ReplayFast.packedGroup 6 0xf5c3f441c9894e0722106c92507a2255a097c45b006a0a2c0fe82b7096a083409742b7851607f415b849b057a083422d8211006a1fa4417821307a21be449242bd83fa024c1e583c90d4a431a106c2110fd20d14049866f04190ade145845b106607f40e484be851708440fe84b109660a2c18e831f10a90a2e049828b056e19bc41742b7842220cc3f482b70df216b44ab42b790661a540498a6f0b5a256a157c66f0ce6239a145c69501260abc41a82b7051629ba15bc7e904221be441c42af906a198418d42a787da3732152c2d30ce6193a150c7030fd107f60fe87e8841f0e341c3890284070f341e385eb0afd07f60fe820f104a080c416429d90062442107c0930cce083c416428b8ce62082108c1fd1049083e0fe882501261bec106c3eb1071080e3818834840324242868916836306c445741fd954e024a0fdc3c7079611d20fcc801129507ae3338a6e83cf0f1c1e584ef0f55072e33881ca83bb19c453741d587fa37620e5c3c7079613ec23a41c9806a16ac258812e836306c4288887c8363142c2868193114106ae80f823883470f341e582d31f61067e1e683c91345064e1e583c901ce12420c6c325063a244a0c5c3c707923d747ad83fb1eb101de03b8073122901be039806f12dd060e28789448303072457a417d8cd227720bdc5d10e7105d633282e082df0c5c17040f987564d02079c5792349038619990a081b707ec2aa40d988564a8a069c28b07a5032602a93ae80e71ad403940bf8456032204cc1730ab5024e41b807381a61fa405f809914662b3404980730846007406c885d24d208da06cc7e9017e026400e8011002e006c41a86fd2775034e04987e9017e02645668a3300e6108420d801b06d605f456b850511020d4c09080fe8133034c2598099012601cc037801d00220364070885901b603cc46180f9072e0d441aa83c511e221ec1978175115e077c0b740f980de01cc04980d901c221643be80f3828a0dac1a9874f10f605ac48140e181b2051404c809300e603841b5817d06a61d3c40a882302d6205a070c0730126026405f80d301c203cc56d40e18a8a0a4415b82c1055e20d440d881f103a16b43298d41039a20ba06cc099017e024c03980d901c215142ea836701f20adc160883510362074854882081f317540798355165103860698099017e024c039806f12da224c06d839b078a0cbc19388af11e216b416f81cf12b5036604c809300e601bc01a801101b2224c1cd80db0f8e05a40b6800501c2417443d854701fd03860498073078a0bf434a84230842106c1e5836b06aa1acc90540db858220e206cc099012601cc06c81cb01e62ca206cc2c110321874992409981a6024c039806f002e25a424c80f90cfa24fc06d829101b223ac1a8836711fa21d42ea82cd0966214c19280d702d62234992851b0c06038404c911704fe0aec46988a903da4a420b5c17502223a7a06cc0d301b212cc42940d981b203e207ec00501890396211801d01ed034e06980e501f302fc4b240f7856a08ca072c09300de02fc0698969079a0f2432980db01ca22a419186930fde1dec07b910511a503de41982b5117a03f484088eb06a223f2072c09300e601bc4b480770ca6248c06d829101ca108c00e82a71a7903961e683c906622a8442992e103da07bc469901f12b9036e049806f12d20e7403983c506620c9c42988eb01b303e496840d3817e024c039806f006a1a54069832f057a15142d182a7078a25b44b188d907360e5c0fe867d0ca607c444989030b5e084c33c88f10632486c0b540d3817e024c03980e501b2034c45580f70ca642841888331064e20fc0bd889681a7034c4928323104e0b0404d90a101e622d419388c901fa237a069c597073a1a1c34a8035003a005c0c08331093a0634850820305220b0418780db106a194c25480d3030641ec36e4183a15a0ff441588190fd620a20c0c5970302215419081d50846007485080f3064e235447680fd117222fa0c0c011002e01e43298323030209a40f6818321420c9c0c586930fe242640c9809b018e031499080a90333146c2a74193853a20820c5c327108a03f4420817d1029060e14882c125c220520c0c65303020a44157884311a207bc97041818646194c850832701e623140bd884281e7428417c8423003a4d5430586b1282e08dc0be8aec81b3039405f809300e601bc3f4896d14ce22bc329832301e623c406c88d9031a0cc442c817b8d2603e63f890990539036603780e50fd202fc53388af01e623c44b683230ca6024c039803503da03e419880d9078a0adc07e88c281b30c8c33e839b072e224c481849d128a1afc06c93750ff503e645781ed0022005c42c807925c20a4414988391186031c2f6900681e701bc05f896d0ca61a5404980730846108419383510cee063435981fd11b2457c1e281ed061a0a4400092e110b1039634a80bf012601cc03780350fd203944b6821312b6299c457865301e6063446c81ed01f223c433c84a903fa21641e2829125c103e60e780f902d712a442c40f98f0a017485540f392b625b44578331064e2164478878500ba073c3fb85c50ea2282410788d881cb03cc0088017012601cc05f80e5066201e401a80f90136031c7d5900681f303941938835103620bc6c8882081e729e404940e5831a428415b82c1106a) (ReplayFast.packedGroup 6 0xf2c04482eb056a1a5403b86670c9d07ee03584af00e605340a480930c8e18d40cf8a6f00ee022c0708367056a05f20cfc06b096a12bc0a6806f06ea01f40bac06f0fd2052410981310df60dbc46d414d8d2a09843f4806b033e199c0ba86850292024c21083cd00220f2c00b801b0c9e29bc35581210d9201f40fd82b306f216e415c80fd00f212bc25a814c80fb2b540be825900f90ace3f4806b03f60a560a8828b894e0aba0fdc06b0cce052420d801106da025c0fd828a84c301ac0cf821f8d0a1a544de419f80d61a14049819f00de01dc070869505821fca0fec423083645a407f419f82ea01ac0a48093079a0f2c039806f00ee038415a817d0702022c335908482eb01ac0498423003a0cb40ba806f00ee2184070417580d61a1416983cd079619b432786ab056505360a68131025f1bec10940d58bfe16ac2fe407d800a024c20d82eb018a4e5c1308225033d01ae09780d501260f341e380170fd201bc337806b149207e40d9869500fa0aec4e7832f06260c241cd89bd01520314112857e80fb03540358695025e1fa4524806f0eca19bc1e683c7003a00441b68369137a421a035c12f01aa01bc33787e90292024c211841b078e0f242f582030b5e01ac85e81750b0207f48b4939703ce087c07f81af00fa0af43e78d89080237ea10fc0930022005c1758a0b253107f61bb819f86ea5082035c0d500de067c09785eb0cde080c2cb85af00d5079e43d88770df2219a035c06f09ee1a543f4814901260f3400883cb002e006c1e48dbb26de468c03c81af05d60ae430e821f06ba151c9538d2100d61a2c1e4887310f61b5c6b4419f825e0354037866f0b5e080c3f480110b020da4126915a82eb0db41b49420825f035409781e705dd04be14a819f01aa024c211812f036607f42e48175139e184a097c295033e04bc06a80930596072c0d682ed812600443f481f90582031c85b80c4859704bc0cf8671078e0f2c23a80410e22067a0fcc1f912d10a56097819f05da19c41e383cb052a0b2c04942ef8b021fa2176c12f033e19c41e683cb0d2a0f1c6dd847483cf04bc0f3819e85c329243f442cb8d1239040204183859625440c1889285970b2c444850d110d0b2e288851312750b1e4ad893d0a26222a0eec3d11255067e06a806e825f0354037814901aa084c0978423003a067c55288da833f1be43f441758b92067c2df40d5859605d406a81dd0b92024c03b82c7073a0aec18942dba112350a165c0d503ba05e2163c077065e172215ec2bd07fa0fec6ed42bd9ba610047ec42b781260c4c03b42af8d6e0522152c29d0fd10a861e683cb054907760ba80d502921a540ee86b6851703fc145417582ea1a54155429589de11d2036c06d272507c680f8232834701cc04981b3073a0ad41b5835315921f1c43c85d51202215c0b59451112105e651987e882eb01cc4b380d58d0e024c34a8175073a0b0456487e900e607c4155885712d605e4477832706a2068c85089010d3a05cc0d9819b034e253c448887901aa04441a1844f0f0614c43f3417981261a54155809b0846007413c86b102f109e616d8093013601cc4608a69215222b20f8c17500e6024c160839d1592026c0f888c110ae25ac4ac87850fe2426413c88ef03a24dda13cc0930136108c00e8ab283e3024c0ba809b02ef108c00e92c5046505d634a8149012609e403b92c514de0774155902d0ca219cc0d2812f11b60c7c1c5817511c224bc46582a110d605dc14a88b7057217c431086030c0e24c40f88cef21a90a5614a90cf20350a861bb89d9116d05d60a4831f0ca20f4415786930fe242640ba428b90d60f4443842798d2a09e4155807684f309e40a48695121a0f44145890684f31a540a4827905421fa455b82ab8cde29ba150c695128e0f44496828b83ba01da13cc6950fd22adc3818a6f0ce219bc09741eb813e08ca0e4c69503d5052634a81c9029209e414581eb83d601da145c1490392241448e82a1124909e6482891d12521bec3f441c98292024c0e480e504f20e74564869514de19c433384c284f307240a4891d079a0f2c49486950fd21bdc49286850cce193c3558423003a2a8a108c09705d50396072809281ef0ab407b40e5855a039404941498292248a106c6a1070e437a0e4c073124d05260a4889d041a249419187e900e6249c0e4891f0caa1a4c3fb8751042209e42f886210b8a181c49486f906da241213cc925113a247c45a94a1119228242e2421181260ac415c88c920fa22d2106c89d01261a5429683cd00220f2c00b8685096a16ac24d82ab00e6212c03c891f12361984493832101ae1a0c226866714de193c494869d0d5623d4166839303fa241410682b1119207b4a2c9028841b01cc49386850d2a26f403989270d0a1a541e683cb0cce193c35588f5059a1a742d5891f0c42180c2cf827883fb024c20d8011058206cc063836f06da025a0a4c1490b7224920a4c5a301260afc34a8073124e072448f8149120a06cc1978a6b078a188418489bc8293195403989270fd208140a48093057e1a5418f86f90d2624a43f787f1258a29bc3ea9099119219cc0f888df21aa406c30188b50be218820e4c0930d2a106c33785eb04061fa453789290df2241416081b306de4e5c175412f841a24d2049c83303fa072409788290d2a024c3388a6f0422))) (q (q (ReplayFast.packedGroup 6 0x391a0a5c91311ba212432b8319029605ba0a4c1491226237447988490cae0d0c9ed816e829340440a486f911e2268442c414991da23fc33283408277223c44186f9112503162588a4881131a540628071002e024c04487e9149202f41bc85f10572211c94c4131927224d437c8906818b1fa416a808900e2005c0498423003a292406282b906b5031600b82d5011201c452481e7016601f420d8011018a025c09889bd0da23414675812b1a3904c620d8011012e01f40ba8092818b08bc2f8813a816701c400b807d0126108400d943102420474355819d011202cc11780c50262095c3f48a49027718842d093988263005c04982eb0be20b82062c08901260ae417040b38836004404b84212862006c09086ab0112024c08e819d00e2005c211801d0fd2292405980c503d6030a062c6330d12005c049842307920ac415f86172842080c06f8d47088234ea059c4212862006c049811d033a0f341e58dbb0a9e023e0b189d481131a14333915e80e3108400d807106ae0482038c41b0022024c0d9836d012e1a5403e83f9084601c44de86d105fa0c2418982c119d603fc9de85fa80e3024c0d9801700fa108c20d8011012e0bac16082bb055a5084309814901be12c409d8ecc802f024c20d8011002e023c0448071205a02cc0d9836f012e0bac156812e816701c404786a50262022434382a1083600440a686cf0166025c43a85d506f2425c2a580fe816701c4816842100360d8c09180b30189053634386a505420f341e5908527b24b4a062c093035213dc0a140b380e201f424c902d0262022404786870d4a0a84049841b0022005c00d8097035213dc2a792d308321a5c25980c50c7619bc075934301661b9409d8ecd1e06157c4aa413b879251dc4aa896511d6157c16f40b38d0e406437482c5067602ca038c07d029a16f404980710262022404780c505760a92062c093083600440029299018a04ec04b414d829a05aa0bac419253105ae04486870d4a0a840479421029204c421183cd003a0f240f885c082930f341e383a0826305dc044c08f0126022415c862106c2198a044c08f0d4a01f404486670da60ddc25584b1291d022604786a500fa024c21183cd003a0f24044807106c21e74369866f03561702044c08f0292001404980c101120db4049808f000a030407e87e90d0e1a94150841b053a152c2a692bb0da60c1417b866f272e08b44b288eb02620b7a0a4c7e90126005c15a82a3053a40b4097c0a913a9023e20d808f0c3e1a541559210811f01f40498423083604bc2d480710b6a16ec2de85fb02ea023c2598148811f1a1c3f486a522be194421182a106ee023c17b8311065e1ba495d829d0c22146c2ea854b045e21d40be885511fe05ac447417d8d261fe4386885311d61474446408f84a2108c116944b011d05d611d820507920bd41808cf91ab6339411682650e7a33c20a4c0930fd20a741ce8ac8825f108c1e6801d079604bc2b785f50f9504be09786870d4a0a8406f85f1026329144aa412f8d0e1a94150873b01ab3b341e49276817b106403ec17500d601f40a48093079202f406a854b096a129c0ce849b03aa04bc2d581a504260b1c28981dc825f0f240a4806b094e01f42a581d519c2108c15785990b66183c4b4885311521b5c02e8dac81ab01ac33386850d2a457c35583c9029202f406a8ce10d3a01f40b98093025e04c40a881ad03361d82098c1490792075467080d500fa01ac04985b90b56167c0be819b030612540d282130a2204c20bec17d036e128c0c1417d82e6024c0ca819302fa213c49d88f91292228c4a8805d06421a0c06b8987059a0e4c0f7903482fb0f2429a81b104021bec42c894512c60174153412f80d6052404984211312149c24a819b02a216ac09740bd80d6004400b817d00f216e42d980bd051601aa05ec06b0022005c0be80790b72108c2d3860f012601f405e80b10cce1a1434a915f0d5600741e582190fd20544a0b8dc482fb041c03e417580d6022c0a6c66707d50356035808b0cce01f40a480930022005c1e481a7034206a43f480d50b6616ac03c815105b629ba06ac7e900fa024c0d4818f0342069c035808b0cce05242108011002e0f2406a807905b629bc29381d503061254097c131025e236a06ac7e900d6199c0a484210b72054453782ff2576149424a86b6811701dc210801b00fa024c0d3819b023a06cc039806f1122253c43c84210836141403583cd07961c5c0458937210a42d4480407d80d6024c039807d00de01dc07082c112cd01f60a6806b0126108c00e837700fa0ccc517407d839201ac3f4807d02ea16e42cf80d482eb0a5403540d580fa00740a683770022078c0a4806b0cce03543428093079a0f2c2e186950c9e1aac0be88db02ea083c135849b09ee153c285828f125e227c13781cd05320ac40c5417d8396053203ec14d06ee01ac342837500fa34444de40d580d60524257817d01aa067c2fa85f10d6d067e049806f00ee0ad4070408b80d605243338669011503560cf817d00d60534211841b06de03520eac1d507f610046e841d583aa3f5a0cfc17d00d612bc3f4814d00ee199c25a8d1114de05d42d5815082fb01ac0a681fb04b205f40e4819e82fb01ac25780730d0a05241e683cb0d2a0d9c327817d0cce022a0e4c1c900d509663428093079a) (ReplayFast.packedGroup 6 0xb2a172c4371ca2452c6fd42e3886e4a2c6fd42e1a36a4aa474f42db886e37ea16ac3b30a7e31d2169c12d276e1c8c390875f0e8a0ecc8b741f18a7e0ecc390874503e20622168c3771ac90b3e84b934e859b004c08d42cb804e4a3c1ea42c7820e15340c2813f077606da0c2c22500621064083902725f601241df82e503090b062228e00857f10bca0542bb84c6176215bc54b0dbe4a6a159c133069a047a158c5d1055f09549b842ab8ada0f7a088c033022107ae1d4941483cb15c4215841307c6003c74584710b9607ac0f290ee854f16742fc4217842e089c06a42a588763bc2080c1090202428a049c28502ae024a151c033082e35cc21483e107c611cc2b489f685434c54082429d81624894115927a852b041400781ea851f003c03c428b885615c487784e307bd09e60828e8a84df041425d426d887639da135c0cf02450996372861284c310ec7d6425d88723eba12cc43b1dc5095e21e8e4c846b14f46fa42339b3e494c724422188723952008c0310382088497e8011233905a6186830902d2448a05ec5cb0c324bfc05e422f823a455a0bdc4cb02f5087e21c8dea842715642e882550bb105ee09c817a826f04dc9fd40f799f203da0b8c4310bae05c2108c0051cad03de2e5861925fe03da107c6f51449080e315812284030d249b88237013e507a09ac0b9026907f673392531eb107ee7b491571cd904d612e8135069d07e613f80de814302840be41e582ea07920f7c55903dd07c60a2946683df10cc2e8904883d716248ec41e7851208ca0f2d2ff208e054203ac02f015601d20f1c269283107769ac808483ab0d2c11b41cf844a073634486850b89072e0ba84d6808f46bc0be40118022011a0e4c01122d5071e00889fe8363004426440678022019a0d5c01107b1069600891f6834700444cc40e9802203a20cfc0112095064e0089044831b004428a418b802240aa0c1c01128990606008925a82fb004489f4179802248ca0bbc011220505d600892dc82e3004495b416b8022499a0a8c011084d007e008801e829b00cc2bc8db282970814a034149820a1b84359413b868e0a1411a41319eae3d4a090c26326bd02f600886190b9610bc82580bd13c218dc2c481c70aad0476008917c8223105431340a18512028207dd117002a1e4207bc0110b9610cc825861922fa02f44f08589196e03969dc8a1881bf1a2491840d79cbe14d473140d5a4ae1812062c6bd225902f600885cb085e285436540b3802200dc9ce842d04fe109c050c42d006e104c8f790210d5e48f204bc4411d71025609983492889024e05880a080130b3c168800881170e7c98c40898cea463a03ec25320c501de056827280e73e440028e7480e31bd437c8a2680df00441d38ce280d700448d094090dd5016e02d812721c1016e7048e9e806b132c300401d869204cca1482388037147c8d040178d1618ba008c035002201dc03980170022006c4b584ab0022022a00dc011002e1a34035801d0b7612b44568857003616b44ac80fb0fe242642308011115a256432a832311de073c171401b802e11bc34680110842006c20d850506ce23bc00e83cd07961fa4566908504f10076346806f0037005c25384a500d5005e1d580110126005c1ce805b0036039400e81a3062601cc4608327154225ac85488ee80df00440bc401d8036004402d81788037005c00880930846007407b8073126e0ccc1ce809308420f341e5801b01c20adc0d3819b1e86253c43c811d112213747558697022209b202dc0170022024c210805b058201cc03785ab0b6e05c2037c0730022108c20d806b12d616ec2d685ff0c42182c456893711ae23040c08657293d005e037801180fa005c038801101121fa2008c36f01660254038801700fa108420d80110fd207e40a886850cce0db434a915f0956025c28081fd10e902ce03e85b70166025403880170126106c00887e90b020db41608210816702cc03e809500e2005c3f4858108320bb2059c07d0b6e087c038801703f21fa204ac84700e2005c03e80930fd202540d684b70b0102563f48071002e01f4210801d0022025429381b7016607e42de85b1093e060c1b481e51da20db406f40b380fa02f40388017012a06dc049801d002216ec2d682c1253217c40f1836901be035204ac7e90126066c044c1510b6e1602038c07100fa12c41b9807d002e01c404a80b301120da41704089803600441b4841b012e19cc169809308420f3400e83cb096216b43f481e70b7602240f182e906ba0bf40908dbb01fe067409d80d70df223fc45f80c512ad035e48188c312b6031608881cd1d4102ce038809500fa12cc00884a506d2106c04b8017003a245c42489070fd212c40c68a490932242406b80b30b5a16ec0f140b386d2244c433867305a6024c21083cd0796006c174835d05fa04848328dbb0a2603fc0ce8882812b0dd40384089915e22ac37c889a80e301c41bb8423133901c603e84b3002e01c404484a510d6218c41d866502de42643f884b110ee079c93840898fd2025403e84a501121aac34e80b300e2005c04983c9018a12c40988149027606740a58ed91d6a3a8c22181291c963b7436280048297024c15c8378812b0f1c03e84a501121aac34e80b300e2005c04983c909621fa40988149027606740a583b31d721b241bc80950886)) (q (ReplayFast.packedGroup 6 0xd9a01dc03b01820d1c1a841e1a88e1e5a0e3c4d904bd03a600680e88373133c15b40898d1602220b7c4cd0919057e21b82ee82ab19940b74131881a27f2090c42908d503fe206842481cb348c0e340d988120fca060c03b23fe186401d8263038615cc06c835b06f20d342e592ff255e0aec9458131018203942408217024208540f480cd02aa057c0a180ff1321057e0af81ee82ab152c95281550371048630c81e081cb186401d80d906b64a2c09880c101ca048416782f0824320f47ee40e58c3200ec09080e50b4e0d72072c6190b9603921aec619007607862b98263024207841ae934e86f333e46ad43719bea3d021b3c48501d50d9634386af0c9e115422884be81d3115c074849086b70d449ff86190b96163407243518c32048401d43438096103c84540f781ee0d041a18d971e950c5665d831519790d3e63a8be705322e921a6c5cb25fe17e436689a4842f085c372852a868f0d5c9a74345a33e1bcc37e8bb881ef03dc4ba8f4e868714e42988f48868315047ab85351ea10cee2238f0086474da40a14321944228943788a22863732fc65e86f518e90c5e91b9281061d0c563788cbe85e3279c51086f914490ba65118a210dfe279a071c0e3003d0b8e5888b0f0de22c3216dcb0b157e0a5c57142d193060a5c4bc4071945601c44f589e8855f467ca3e8ba6854f0ea4035428fa34e00ea13ed4951f26525c5a2426793f649d466086f518ed092e345943a842f0ea41d28612833f32fc65d86f918e904c63c6803a81ef366c098403b807603dc18b403b807610cc91d93ff042d03de0cf80f70075067e67c803b04ce092c0cf425f8a7a36e2125c4330b960544266861925fe0b6a117c4391fbd067e117803b01b20bbc1338433140a1b1c90285670ade186467c85cb033e26dc97f93910786135c2a785990b36115422884b8845f00ec219923b042f172c30c858d2721079621e8e80817b02f45c9405b8a5e14ec21e8e988077016c01d8ecc83ab0ea495d403b80b60c5c02d803b19e218642e5858d21724bfc936840d002a48dc8f8869b090616fc0ea90cc8077475c02d803b1f42030410b823d03c9085e30c825513950796739844727fe3e920f1cac30e022ae205ecba90dea2eaa02dc05b19f202f208ec3ab04f9016e08e805b01b23b2a08ec05b0872475c9ff843d1cd9016e08e81e500b600ec21e93ff1009047621c81e303ca016c08e9139045e100421e8216845f10f41174217a7fe085c1718e74845f4ffc73d42179cea4ea401e926c83cf14841fb41e383c607968eb805a83c7016c21e843927fe37aa0c9c43d1b0904767d0805a822349b4029923720321a6c8c6405b81b23bd401d805b13aa0794088811d080210e40c98209047a45b401e81e3222a34ba0f1c0d91ded064e06c8ed8823b00ec4ea805b03ca33e406c8439032614ec08e4193807604440148cf901b2172c30c92ff03260824916823d0e461c843af905303c60fe41458fb71f7a0a2414f86110c260eac1d9858f0dca37d495280d50a96056434d8be705a228320f1d3472459064e30c85cb1f163e6c21581e303260bc20f2c02919f2172c30d81110872079420082e91bea14f4954812d0e421c24829824b063507962e5861b04fe184c06f90cb19f20364174858f1bea14f409681e31f6e1b9410b80d504be4d6a0f1c80d21dd04767de861903ca3bda088c0d91b4900ee96d831725b60364765831501ba4b6c01d40f1934e028a01dc31501b20cec6fa803b00b60444117811d245a08f4391875f03ce358467c80f103c63f920f3c05b01b20c5419d811d047a37d40228efd030f14f4169411da4a63b62088c315067637d402d8cf901b2044408e80bd1de9047691687210e8a01142e5853d025a1864144946722fe18440a283a9030e03b41538255257617e40f3859b051d0446191831480b703646fc403b862a0cec1578cf901b20c8408e803b1f6a3584088403b81b2494c6fa8341005200ec91687210e8a04b48e7828901b244ec0a282cb1f7900ee08e8df519f23e2c6a68f9900b600cc4ef853d05c200ec392845b21e90d068e78e208677488c18a42af862a172c14482ae864b10e47164323a4a651ca190c0d9239e0c7e21c8fb6863b111c7cd431b8ab2139a18cc43d1c910c5696d80d9062a3bca18bc0d91de50c5606c915285e710f473c42f182563c7a177c439087a3a0a0eac25503a9045637c8b4281b303642e5861b04be1a5408a92ff13aa09fc86592970b1e1b9410b935b01a9045606c824b04ee186c84b811485db132c0a842e9a5fe0b22172c0291d990a9e2e5828922fe0954308938525760a9a16dc16b219a481206cc0d9086e02f4326863b0c8e192c16d42e3a7f21c4a16dcd1b1a2e193a14ec15b22c5036621b80d91dfd03c6022946d083218642e58611252e02a42c7851b24ae148492e80f0852b0114112803101a6501a0f8c7ff280d07be268912902460d8c1af85f881b3110c0f786190b9610dc68d8d171db639440f88da70086008c14e8ee9085603642b890ef047605d4041871f0e2a453c76693a907f20f8c14a83de853b10dc76d920d234e3b320f8c4371a2e346c0f791ff1d9a0a746a28f071d763b6c0f8922c83df110c0f742cb876614fc0c441ef85c60b9416d8619086e3b6c6d381ef25263ba20f7c4371d9a082402183fd03de) (q (ReplayFast.packedGroup 6 0x14ec35e920083ff10f412c4111880e4bc430e858d03fe42e408842599cb2091621b8fa11c9d08ae01d8ef8844b3a1c01d8e84805b00b494241e780a2122c24380f0820f10ec77881070492073621e84371f4239e2083c43b020e38a421b8fa11c4106ee13f905b00a218742c681e70c2906162a590c0829349ac14741079b4610ec083843705e6041c7d0813d887a39f2083c107087610dc34a813d255604b438d8731029200ec7dd8e6b0ad6377479281451a71052621b818502924ff47dc4149886e3e847b182430291061621b8fbb24d64dea09ec437030a00ec09e4185830a3cac79d8243018a3cfa0c2c43707420b2421b80b51bc505260628fbc827b3eec8e58f3c820f10ec3c68ef081eb09142688200816f001c86d8093812603d418f80b681eb03d40498ef281eb02dc8979186816f001c20b91cf01ea1a5408380b7044a409c2bc924d039a462c9219173030a0dcc1ac841d083e18840e18148816f001c0498e3102be001c8e780f50c42001c05b8dfb1db6001c8e78093016e097409e8d311fb23f5419f8fdc827b001c7189186822f26041c14093800e00cc07a83430b464432003c007022e024c01d8258826304ac82a92ea81cf10f47254093800e3b6a015c43d04d9001e00380f5005647fc310402b800e00ac34a8a01050e041c2a6841900820612003c0070162024a05fc4391c4d001e073802b026202fc003941b051904c618c80be81cf001c11540bf80561064003822b020e1534020869502620ed2003c0070796001c77440938056153408380f50d2a04fc91081bb077649ec20c80bf01ce438a003d2db012610dc01d8ef90056153409f8093086e04f401d8df9086e4144003855f1d95024e015813d0076024c12ec38d078638da049c03b1e06153409f813d1bf63464003402b84ba00ac34a82b704e60e540494273805609cc049802b000a00ec897878e805700ac1d48e4c87974b6c1ca421988763a4a015c093043200ac21b8f0d1dea11148348f088433024c21b802b25b60792015c02b0126086401d8976843303d4310802b01264b6c1c9402b805600eca178092805703d410c83a9012610dc742802b1d110ea621e80928457188407a4219a5b61882049c0f50752024c0588695020e106493d85b904321a2c31986410f3108661158219016243c21d4c3cb076a41a401d8d1507510f2e07a862125b60ed21e4c5591c2d0f0e1c6823d1ef909ce34a82b681eb03d41399069051d0c7e8978319886e454a139c273086e03d4147912f00760c6421d8e86863310f4139c0f5051e44bc1da40f584e6045c18c80f508160c7a18cc27301ea1d0a139cf0301eb045c0a6811701ea02de05b827281eb045c1e1840b063203d4834843d087239d21e1c1171c620c6407a843726010c6676d80f58632045c71880f5078641a410fc43d043d0f0e18c81171c6203d41d7c437087a37a218cc1171c6203d41e1831921b638c40148a1b08720ebc8348e9108924b6c80443af886e436c71881e4870f43e43a4433f8d7a00a488040f5871a0f0c08b8173020e105486d838715062f4477f841500b21af464d837706da0d8458b8c6d18a60ebc07a8dfb0e4e04ac3bd833e870f045c1c390db1dfd0e1e1e1838d022e1af408383cf02e60164202879f0e5e1e6c3bd805901ea294c54a837706da0d8451f8a7d14ea0ebc6fd812b067d0cee8f98722822f045c12ec0b7005e4e0a08bc33b022e0e1c21b8f9d20d209721c3c117070e0cec0838031060635b21c3c1171dae0cec08b8387086e386496d8e1e870f455c19d8117087a40547324117822e0cec1c384371f7241a421c8fce870f045c8ab833b0e860c7e834843d04cb10e474a41178676099421e831f20d20b1c21c8116863f10dc73c912f063d0b1e21c8e7a84cb099419d82c725b641a46ea42c784ca0e4c19d4265867610e48ab8107058e012c83492db204e0e1c13242c787860cec21c824126321c7c3c987230fc210dc015915707923a047418cfb19fa179c73482c702b606121e4c43d067500ae0158a1a86770cec72880051dd10cee8c09069067502fe08380bf24f50f1e5a081a919790f0e783839120d21f7a1e0c3bf07760c3a1dad1871de5021e0148086856f511c05882b687533a342238ffc874b1a241fa4007800e4c621d0d4471aa50e7614b8c74860708944d4405786060c0402b8176873310ec7dd4395886e3b9a1c9c4371bf10e4678384391e29038e0289337038240bc07140e980464d7200cc01901d10e3611f82411c250e2e20893ac870f0e1c2248e6c870f405473d84491fa10e1622989c0870311a407984090b1a158c2c992f1092a463411682f522f607fc9c841178822001405892cb101e511c6ac82850502045a1bcc02f20ad0d9e203933686bb17342e7827886b71a2434285be86a3036493793f0869b129c2589344868f3dcc852933885e300ac9ae42efa88e35a2167d4690dce1abc0a842bb815e284a147c2631e020a3c131c4450872098a15bca07101d0a3e01d9352826304fc2a68130851b10e421d8265887a3a5a131c03b1e09097e37793cb28b9067e0cf825f0e061bec667425f833e320437b8c7c849710341258316842f120c1f7411f8266047a08acb3f022a2c2a10ac9b513ce0a5c4e941ef993232743788c9a819b0a34132403b851e00ea060c0cd254a) (ReplayFast.packedGroup 6 0x43ac00480470056090401180830e461d7c06c843702b61f7c50d8d61020a06e41b89419251a034c03f829104d244ec052930b02c6059c92b80150286424c0f489db05a1038e03f8009008e00ac09e80d90876038c21b83710826090401180830e461d7c3f085e101e648fc77e40f39fca3dc41d993a481c7104c8ea87230fc2038c2f081b902b2152c1118023086e03cc13487410016013c0ad91ef02ae107414e92a482b7357c50d8d6a82af00540058413273a09bc2b491d081e7008c21b905f1ee2286c7bb40e3882610dc7ba905f04d21d0400580e31fc610a48fa40e3804610dc06dca1b1fe103660158009008e04f406d80e3051a43f40059265087a008c06c8a1b02b5038e004804701b600ac09e843b23aa1c743d1872120a61c8c3f0824124a2444c9ff800b01c610f47498e61025a14f48ee92f881c71f2402a40db827a0024023829121fe06940ab803901e6107c07180c726d2036a0ddc05d12e1038e09e8157081200e407141578876069409e90ff0056002402391d50e461d7c01182911e22417c9d282692596031c82d83ab0812465c02890ff0bba0a449be81570c421bb41c8819f143610e42cc8795201106968c2813d801203f621b8ee70012069407e81bb27fe04f20ddc4491c990696004926b27fa4dea0b8c43707663ef207ec43d058d00ae01580fd0e8503fe05692a081fb00ac12b40d780120e5205accf9046900ae21e8009005600ec77790ff27fe0992015c02b087606ea01ec00926f500ae67c802b087649ac74d402b80563cb4204857127e2133c978922a805710ec004926b1cf9002621e80b5001200ac14880051b1900ae1228259001310f405a802b0522001421b800901fa0a2c7278005080210344f9862124da16348f8803d01fe035c0d285411d3103fe013840108961e1c4f787a50ab2126c38a92130b89002621d802b016a084400480ff0522001411040ff8a9a0a440028437004e100407f817127fe0a4400284371bd20904981910108b635fa07fc54d098a44847438d0101fd018e218817c801300ac05a8291000a0a2c06c802b016a0a4400284371c9e02d421d802b051609b41488005004e1004206858d24da40c48f892f1042e00f4155844b28561e1c3d087a508ba117c2ac871500c608142e2869509361a5c646917900121f5c2ab8e6e855714bc29d8e98851710ec05a802b0522001421b899f04db0a440028e58842302d401582910421071e6dc81c70ea9098621b803b1df5095e21b803b22810916015821900e6086421d93fd0056465210cd3ff285d02d601d942e80e710f4402402b816a00ac02383cf075a00ec039402b816a011c10c80050056001421b843d27fe39c210cc03b005610dc21d8fe880e710f421c8072839b17440a841a58a6e035a078c68700dd02d605a82490399036e028880f03ce03c41f883f701b606920e6c43d048a10f48a341bb88723c4a06cc4391d2102d6023942f007602d47f089d501b24ff421b812188723f9a06cd42f008e02d401d89d5086e3f840dd8ef8816b10dca178fa11bf102ce885828e808f011c6d080471dae02d4931804701b202cc0e6843721fe3e6206cc0b524c6011c0598260816b036402381cd21fe51cc06c91c7016903660238d6d016a503c05a81cd008e0864090843701b10486a2382190d2a04841a88f9e843310dc10c8e1904da3d6a0e6c047086e02d40e68257100e39c212bc807086e471c18e41cd851a02d40238437087a49447384111827e504206cd3f31f3902d602380b31db9011e05a80471b4502d602382590d2a044434a80b3008e36a421e80d91b31011e0238249008e02cc05a839524c60f7205ac04701661a5412b803724ca394c01b842d088e499468e802d1e1100960128ec8808f02d402381cd27fa0e52023c695016602d40e690ff07ba10a413f861d26d6037c02341cd816a0a2c0e642a5886e0bca145c0b50d2a044418c4287a6d6011e2b48575008d07fe214816f899605f205ac2a5016605bc0ff9439016a4fcc6fa843704e73bec04c8ef8816b11b4214841307c202d4005904083ff05bc05981ff04331a5406cd44701b24b6420493370f2a120c2ba918283ff4614a21416f816605bc1ee843d03fe10dc8fd8e8483ff10f41d7843704da07fa0b7c28d016610f49288218824310249788409085204840b583e1265e00340b791c084db090c747929c84bb1a2c1d240e7882647041ef40b3816635b407380b31dad039e05980e7230a10e476f41078856173c90e82aa81cf039c059c0b3020e096621b8da4820f041c0598695087604446d640b3887602ca11ac16b25e247ba115c13328ad056e21c8e9880ab102488984870a964bc402a825d02b646cc18b41ffa38639a2059c10703fe02cc11a828704e608ac7618023025a09648c28439201d08ae115824904d908ae76192ab0e42414c29e94470d2a461421c822b201908d605981ff086e379c059810703fe09cc6fa8437046a1a541458fed086e008c09682591fe10a2e21b82ef25561c84829822b8c3e104c1ae828a8167041c0ff90ff020e07fc1158695086e09fc30e80df016637e2115c10703fe09cc1158df5004604b412c87de845743fc21b822a84e734fc139428784923802123c275048e3b52139d1cb220d09b68fd8e4484bb152c88984872182002c874942c84b3))))) (q (q (q (ReplayFast.packedGroup 6 0x4707422f80023812114c0011c7508960008d7a844300047be421f80023f6210ec0011ff508660009002842f0004781421180023e9a103c0011f1907f60008fa883f700047d141e9800235420f2c0011c65077e0008ff483bb00046b741c780023fe20e1c0011fe506e60008e34834b00047ff41a380023d2a0c9c0011f85061e0008fb282e300047df416980023f020afc0011f8d056e0008f3482af0004774413d8002355a09ac0011e0104860008efe81fb00046d340f3800237ea071c0011e0d036e0008d1a81b3000475d40d780023b6a069c0011f8903260008ffc818700047fb40bf8002401205dc0011e9d02e60008f48816b000475440a580023c72050c0011e4d024e0008fda811300047eb408380023bca03dc0011c5501de0008fd480e700047cb406f80023572032c0011fb9018e0008f6480c300047bd405b80023d7202bc0011f0101560008f2e809700047bc404980023b32023c0011c2500f60008f7e805f0004711402b8002386a004ccf3000310e401580090876000401d90691e2500ae21d82610001001e05b8eb480030004004804725b63c5a000c02b0012000403f843d005e001c01e829105d610e4023838b20d240540fd4047805e10dc004915722a500f6000802f000e00248ab843d00fe011c673838b007a030a023c001005e10f402390150091011e000802f087a002402c90150465001e01580090f9e001a017c009087a011c022802b005e41a4936937a808f00ac726403d8096104412e8046800310f40008009007a10dc21d805522ae10e46744055886e10e401580091cf60de47db4049805600240fe91571cc900f60048001007a455c10f404780620c0c34a81c1281a497413880c8807b000401580be805f00ac1ca4001800200bc0049069086e00148a9402f801233e40159069086e38846a987fd00a90006023800924a61a5401e802f0172015c10e906104b6107402d93ab00c2040c0858013002a012409a81df02d2000416181a300de4f3c4d5405b805e02ea02bc03d001202e40178229083200ac31f869500f640fca06405580560a92023c4c5008e018c01e4047887600248349106807b002483483928057016c01e803b008e10dc0158120808f086421b803d005610f40048cf90076359c742804528da0a54004803d007610f402b8047086e00ac74280451f3a02dc02a8df520a2061c7f74047886e00f401580090076011c8348045229238ba02ac00920d20152023c02b087a00f4301805b044900ae02d800900ca015c05b8cf9007a01cc21b8df50056011c1518ef480cb01cc0048057016e37d40158047086e10f486d8e808057015c0398437001202dc6fa843d007a39c403286b90055019602b843700ca0022039c009007a0e4c8a5831880ab10dc02a8ef480cb436c7cc405780ae016e00492db0079015e21b800924a6454a02ad0db001100f600490db0079011e120802a807b10ec8838009239e0864023803d1f3d011e004804b207a024a01ec03d008d00ae29e802a807b00f4004925304320eb2023c219051900f610c828d0432002402592b3072210ec21c8dd528863d5412081868057002401993b7025a4d62004c00901fa00f421b8da50056201c02d402b807a00ac032807700aa01ca015c05b007a00ac02393fd00e5011e8c28054805710e4004804700ae00ac120803d010601cc6f08db700a20b4c1c84083887a015c01e9185222636546c7800b025a00240238057005609040ee4055807a335402a4077807a071a032d3fd00b700f402d843b087251048c28de480b700f493e405780ae00f412c405780ae016c01e807280b7015c01e8193085a05ac67c840920424d1497891ec80af43fc8c280651ba900f601e80570106087c21b808300ae00f402d813d21fe0c9202dc03d0106015c6ea403d80b600f402b843d00120b1a02dc03d00ae057c9318009008e00f420480770b1a158c2169345052240842ba805707024bc434a821722f64fdc2d79131092a15a404486a90d5e10e45ed805b0012011c7688209087a0abc74c407780ae0a3401ec07701ae4ff403b8057007901de02b843700ca1e3c67c843908264d1423490210aea10b46b191790141019620990210aea15a49a29263085a00dc028944700ee504c16b93370a1247bc2cb8497092605d42bd839106ca0d0418a40578106015c03293ff24d625da032c05727fe10ec03280091de1019601b8057081210b405a4057810610dc6fc8057001210dc1cc8037085a015c21b8cf902d647bc21d8d6880af015c26280650279015e0418393014a002421b82f3086e00dc02b9433087a33f2052c0a5086e020c6fc40a5840e0024023843700560dc467c80a51f6a46ac7b18171047e082414f875d0fba17947de40a59ae650ca041c07f01b202940af8009008e00ac120802301061c8c3f0813d0826178403f80a501b210dc0f28009008e00ac0118437143620f2052c02300fe04f406c80a50012011c015824101061c8c3f08e9d086e034c00480470056286c11740d3886e10e47f540a5887601fc06c813d01c6104c0048047237202940158023086e036c7f140a580fe04f40718039082615e41f1841d21d611c423491b901b2008c0048047086e0a4401581c3014a031ca2481b902b6193a052c0e3038601fc09e8039082615e41f1841f2372) (ReplayFast.packedGroup 6 0x2d614881710e6a012a059c0c3088201da053c05f26ae11042a581590a52121c041407380e611040fe40a58cce1b4a045c0f30256048202fc1590a96088c87d9177221e005402791990be60d4c1af92a5141d00a689287230e3e1d7c38a8209274a017c1d580ed005100ae01587010df62eea03ac6e902ce01d2043c57900724512008d293023a004203ac3a7014d018e1868a96808f2ed45d886f1176500464ea89b70866048400880d880572e6c3798b98803f19c413840078d7a14fc16a8b2d06de32f2001ca3f162e017455f400181fa275400080ab01ba455c03e8156800303f4001800113aa13440b19123008a3d1c16c8349050a0a04a2f8123001a07c2000c0f301fa000c0158121003e001c22d800125521c848299207026900ae4ea90db00c5000e0b980030242049c07980fd13aa436c023400381e60a3400f80fd000e116c015800300ea1392001c1730f761f043988725000501d626c817301ed00ae07e906900560c72037d1db240d007e00f80fd13aa455c0a68156803f03f42be801f01fa15f40ab80f3000e116c03780a500ea436470b83f90ab2073a03ac0fd00de0294003846f08ce15f40ab89d50306116c1e48a1080df275402282ef204d00ae07e89d50076455c0ab8087037e01d486d81e504ae1054015808b045e01bc0a28294811703f40b989d50076455c0ab8087037e01d420a802b21b607940bf9467000e116c4ea814502c606e492a87c10e8e0b2c1144075882a35cc03a402b93aa00ec0df925303d201d4015408781fa275492980d701fa275401d915702ae436c0908217247e038a037d46713a9018e0ab817b22ad0156819918305d9011e003845b02ae455c1098e168063511c037401f838200c44ea8045000e055c00f825122ad00464ea8157002201540594011808e00440ab806309b205fc07992e90e42414c0e6813524aa116c003814880c7001404c8216808f011c0ab401182ae0044023c9d526ae00ec8ab80b2802302d402380fd13aa055c8ab80dd0c06004422d80f3068204c2023c15700b202cc4ea401f870a007a014c13f141d001e00389d5002200ec8ab81568023011c152800701ca00440ab832513aa455c09c80b5030204d41a380e28023011c10889d524a602dc0a182a5008e0494108800701ca042c4ea9253016e04f400880630242022c1a480870e42414c391874b047a00a409e89d524a602dc0ad8d55008a174412a81c501ea04ec11b816924ba06f40078ced0d6a051c2ac814b03a5051e2e8834904aa08dc00789d5008a509c2fc82012765004600881428217275492981470216040c0238211016e050c4ea91571a460ac406d919c828f03944ea9253016e08440238143028e455c09083250ba209541a48189046e10647b7418993aa455c92980b70ba2095410080f5284e1ad407b82f0828f27548ab8255008e039415289d524a602dc8ab8211028e08f402485d10645051e072855913aa494c05b8047024a1c241fc9157042201140a1869501b60d242e88323038a04ec11b804924ba06f4007838681cb08440794047842203cc003804702ad022e0c9828b02bd011e4ea9253016e022c1348047054a27548ab85d104aa02d4158936925da027c4bd823d0091022e4ea9157008e0afc12e80e4808f0a9410889d524a602dc0878127008e455c18f808b0242047606d80e481170364045871b0e421cc43a29053026a0954a1b81470a6633b419e811d03110c7e18f9356868314fc071432593aa494c05b80d8863f41a4170c44101050a964ea925301ad08464ea804700ab03748ab404782ae001e9d891eb054a27540199253016e473c20b83e50ab2001c02a805b0442011c0968241010a1c8c3f082e0800f03cc2ac91cf13aa494c014831f000e084495482430e461f844ea9253239e178c108431fa45a08f439187e10ab2178c10b42e18bc608820bfc26901e5049e06c80f3014b049c05a406182fe0362001c2e1000600a4052924b00c10b1e9298173029302cc0ab80fd0166052406c91fb01ae453401b80f3009208f4063820904aa0b1a0a4d14f02ad02ce0a480b3064a001218ec31f01050b1e0e289ad045a0ca41978337137626fc16389cc829302cc0a4800481670c741a080510166085a1a0c31d067f085c192c08300760c7e2209356863b092407e80d901e60264010935707fa3e840414319834602640644317802a4a52094c12902410c3654a86f115250c0e3808c9282a3133c356815080a70bec183805304950bce2338f3085df36fc25482be85d7104c20f91ef07c21ab47c442e588d23cc200ec3490e66007216bd1bb016d087e1308441043d0b4e11982570132096204bc097047d02260648441011104ae09580b485a30d7c86181428593483403b42c78766270a161c99106ee288a15bc6df05671a54209861d262a47041f49486852b0a5411442ab8d5e47ba152d0db024104a609480b481174bcc04541cb839605f2151c63924f10a760e58150852b04a472e87bd05950a36094812d045d030618680c0851700a48e4401183060042012c027004909c60ba86d284df383437386af09fd09b626a82b2839b13440e6400180020b92134c0011a8909960008d7884c30004800425d8002349a12dc0011ae909660008e3884af000471b4245800235c211fc0011e9908d60008d768467)) (q (ReplayFast.packedGroup 6 0x14610b80e3026a4564090403f93aa12949c5403d80520a3a01ac9d5239a00d49ab82e113aa00d405c803d0d2a1164a09840d0b22032402980ed259602bc028803f0c3e062c088405193aa1a54a09859100a20324125869b24d600d43768053081a162c01e84590172019408883bd00bd01964ea80ed259602bc01a861f01c9017e838819f09e6023201fc9d50176030c05f403593aa4ff44ea861d04fe00f4265803f006a017c8bf40618cde15fc2ce919a80bf425c0ea8202806b275401f869504fe187406f8159007a132c02f803500c2107c30991bf212e163c2cc85a504060584088406182de00f202fc9d5007a04dc01d806503fe055a01ac03d099605f44ea803f00be09fc30e80df007a132c20f8613212e41b4101810d04160cc4030803509f212f2030c9d5083e09fc26584f50c01017e4ea82910d2a09fc30e80df02b2180c01e84cb021e01bc83890970406058404882a720321a7408684f509da0c4402f8061181a31cc6418b99189a195c0444061862201842e98c671766308c044c693071e07b438c87ee80c32d140308a9906560df202fc05f0dfe405c6108bb118ca07b40ec820c80bf017c3298693189230247a287ee80bf302c6258b97071e07b40ec90de807f275413f861d01be00f409b803b09961a540b180dd0a8e44f4179805f1e8e458c36f815d02ae004c302869900ca41cc0bc803f09fa0ad4037ca0d00de1c0437e8c7c80df31fc3818ccc807b2754037816309a200f401d911b01e2017e4ea816304fe02a4005869509a2448c0ac861d05ca0bac30980cd056d00f64ea806f24d602cc044824913aa49ac10f809724a603f402f82d30132057c95580bf02ae1c8435e853f0826414c275845b0fea00f412191ad0ab209d41f2800b1e8d02264ea806f24d604c2037c073011201bc131814680df275404480b900e601bc34a83b9077a0534049814501d21644a0940e993aa059404b8099029102e609589d481270ab4084408993aa01bc30e808922fd0196032821902b608a2044d09701120ad413b408981f62752037c9d50492024c30e861f02ca01bc222823e80df2754049861d0c3e02e40b282d30112153c92980fd01d201bca09840d08b651ba05cc0b903bd03a60b2817502cd024e4ea80f70a9e494c07e80930386068c0d280e903724aac096872120a6051c01d8f610439051e147816481d30aec4ea409393aa00c4044854f0d2a494c07e809327fa504c20693370916164406486ed061e1a6c261845b00e6067c11481c7017601be011806e8193275434a82f704f60782049c09300ca11040b840938062022407b854f0d2a098c049819f141a383415192bb0d4a05741838671253d024e4ea826300621a5434b80c9212e024c37386eb02ba058432485da8127275443290970d3600c407b854f0c8a13543568147211e124408680b3043e024c35e80af142d024e4ea821f012e0a440748099012504364ea86ad0d2a46fc370858f028903a64ea84130b4a055c8df809702be0b4a064c9d50d2e153c13180f70192323c2098a13015e10d4138831a819327542a780f701122a2c92980fd00ba2e9450985a7015e0aa430a80c88113275413a80888187026410c408993aa03dc92980fd021a187430f808902d202fc061823f04c21af40a492cb015e03a41694169821a187430f844501132754044938f02c904364ea925302e605a408640c9819205d62208148821b03dc2a78a0d033e4aec18382f7021905ce78a844502e34e2405f40c9812e098c0b3409393aa4cdc07b854f018608fc130823504ca032405f86bd183631e46588c9101260ec41c483ed08f21d6465c81ed0b4e2ea20b4c9d524a60ce4018869502b204320b3c27313a905964ea83190439057e4ea821f0132056c049415d93aa193c8bc8589237d056e4ea92530e5a03f20acc9d505f60c1c0ae8604829b09840a5c4450439052621f8092828f27540ae945e828b27548d8860482630b1c04b40b993aa02e404c80c280632754018844103f20892095c03108820892091d30909564082088c35b02c9042e4c281bb12f1042612389d481ff2a4454786f514f503d64ea8349218503c621a817c81db09d44ea40e593aa036410b809926ad03764ea816323c1034e120929c818b46641b09294816f0bec14d8334816b058c13540a78cde0f9a046c175209d01ce12489d480bf1364014817e804f009c27491e68087284c3798a248053275434a805f02b2029c934854b005202b407f928d284601d4009800b002a03c40a886ad046e042404681b4805303cc02f8029225e03f49c38043016a01cc0539269016e07f404980d3241a4d3c01e40b78882020c039c05f014e056403940b5800a064c0af8207005e0904062404380be4e1c2a580a70d0e1a540ac91850086190c26781510d5a1b8c90a84890c42040485182f90b2a4442021c05f014e49a43438695016900a60148043085211b408840438052017c02140b58dd244741d3800b002a4bd48f74043a30a02ca014c029008605c40f2938700220012021c159224e00bc9c380428053029c02f8159005201ce028911d0dd2133c0c240298052017c9c38072805344bc01480fc808706040024029816a00a41648170805308f41488549030200140c38043005102d602f80a724d202d4148805f030200140c3844101a5) (ReplayFast.packedGroup 6 0x244008906f00b5024604880f280fb027c1a482cd00f90246041825502fa08ec8929239042d01d62dc899280870954021835f029e0392021c17d00b6049405c836b00ea010a041c009024101f604f80a080eb01d435a82c280eb01f4174808300ea2642041c0090176153c25884a7096a020c10a809101624f2c10782c281070cdc2d983e521d6002c05580b301a901d600480290299010e4f382c30e02284a00bc009008600a41c8841d002e02540458b410dea1c0437f8b43165a2cfc84b84b1096a0dfc1be800303ae260200bc009008600a400b841d010601d4067c095011501d61c880bb083e2b3c14c813b01922afc95d811500ea0cdc05540838012010c0148391017610741b08373023e022c57f8af3049a020c9e18b43022a1bec8db8b2d0efe12d42538767147e055458f4083883e058c014823905b60054055812f01aa0cdc0ea819e80eb2d0c08a86fb165a12c4253924c80ab00240f286bd04ad010e0048029083a02540458b0b008602c406680d1212e053a021c029002e10ac1c880bb083e010c5e4813b0dda320402a824104c21b5c10e40558372514c12c40438012107404a808b161600a41c8837706be279c014841f031e06a409f93cb22e204ba00bc009051e10d2004c11d001210a402d4009823a016c9318043023a005c2a6805b08da060c05c817d00b2264409384cb0a0e02ec10d86cf001a033c1f380550ab2096c06980088087010c08e80170a9a016c236818301c602e40be84f7028201645128a2306421bd434284b113ce0f841b58333025605d40078355010608c2021c07503060b3a00bc0750306047400b826f08da016a00bc13d0086005a0c3c41300b5005e00b91510d2a131c0c3413d823a016a00bc11d000a04f42368413002d062617e8309015d04fe09f831b0e021bec668418788da06c4073413f863632043798c7e808704740c180e3017205f40a0813f00b2010c5128a1314461bec1b789e6830b1bcc6354075830a151c26280290306038c0be811d0172016402d8a13085211b48a8807524be0dbc51286fb13cd061608e926300b5060e08e800502ae10a41278031050d0606153817fa12e031a0bec0c102f7000406c4179834e0182086c10d015d0576086815c82eb0bd417f80ae82e70ca40eb80aa82e32e543808bb281fb0a644dc40c380b20004119405980b2030a055c059015501e603c80fc8273105407e4103820603f2060c2d701f900ce01980fc815302a407e4093812603f2022c04501f900d6343803480ab04e402a4099813203020b7c4d902fd01d603a82ce82d31364134415382a602ea00ec09f0039047e04f811e82cf013c14140eb809a03aa05ac4d10169059604f826c82c702cc3f64161816246420afc0ad270901e6022807882bb0cbc057407582a201d20adc5d104aa17ea0acd3232796522a02bc0570441054e1cf8232817f0b5c89680fc80b700140ab405780b6012c02b91d504820cea05ec0bf2086012a015c02b017901d603a89d4829f0c5c4ea40b5816a2752062c0c513a9053616889d48043008485d414ba1ee27520a4c1eb13a9051e54289d4820304044ea41459a26275209dc13b13a9025604a89d480db0084036413780420c4a098c48f13a904b685189d4825700843e34111838a2752087c60513a9043616e89d481c3008407041099c7a2752083c021102103fe8cb89d481f744644ea40f193aa008489d40eda05e2752002c9d500420012074d3fd13a903963e189d481bf416c4ea40dda23a275206bd3a713a903569be89d481a348244ea40cda2fe2752064d11f13a9031e8bb89d481870084063409d813a2752027c04f13a9013602689d4817f00840fd40bb8042035a05cc0210c4102ce14089d481630a244ea40af80420f12056c28513a902ae010822c808b01144ea405b8042016a054c0b113a9028e05689d48143028c4ea409f829e275204cc15313a9025e04f89d4812702ac4ea409192e6278c02e89ae811b353c4ea408981fe022454e87011501022637986fb14fd020e8ce89d480e7008417c82e680cb46644ea406184ce018437e86f70e06321a030c0610df61c04669406199061bcc642405397fa2ffc37e8bec8043275401091cb010610fc01080290269008601080d8806b0aac0be4021804200ec01a935680432754029802127fa10fc0414021804204d201ac60300e6018403289d5080e00d41b381e70906461405c86950856041c90a85710f2a0a742fb82b9284d0196301805380a601fc072406193aa014c03f809900ca01840a5407393aa014c03f8099067d01964ea926b02ae008404b805300fe057c030c2c713a9008630e8020806335cc4ea402193aa00c434a827f0042175c06691bf0b1e0352010c0310d2a0bec17b869b044e008403084130b8e521c2c4806480c32754010845b044e09fc1de82c50476014c0ab93c100c1008601886950076014c039815700c20fe4010821680c32754113827f077a0b1411d805302ae4c6439090530e3e1e4c34d82f705f649ac34a80310076494c07e8023006a171ca4385890ab20f5415e8ce107fa02841b88e5d00ee151c030806e80e71a6c17b82fb0826521c2ba807323c64e7478d917880e72754209869b05ee0bec13f80350dbe0acc91a801301a2146c0544065820a0f6c0e4405fa9262cfa029c07301e5))) (q (q (ReplayFast.packedGroup 6 0x1c00086950172059c018805d09860684952819504fa0e8c063405d8bae02c40148043033a0354063800b212e48f41f240538012104c02180a30116059407d80cb003a134c05880b900a5015e209846900a602e406d82a080a71d948e085c8808f006c2158043000e02a405d8047006a08240438048808f001c01d801b005200049e593230dda1b9c06f83050c86165420985710b8900d60038043000201a40d487c5158100ce00481250296022a016c0070002010c17181b304f9006e00380290139001e021801b0002001c0168043006601bc34a80590022016c05c8037085a00d2019c001000e00b4004868700860164008854f00b600dc2168151015e0bfc8f7402d8012010c03090710d2a0164008854f00b602e401894328057015c02e802b153a1bf454d402b8de61bdc54c40078012001c01081750312000402180f500b2004402d90ed006e10b41aa80c7017200b42a780f7226a0c52010c01b0085001e02180070037024c0334007801205d40c48043000e006c02c80110066153a00dc001000e006c023800700360004021802100ba01e40f74021803600841988062803700240cc400780420cc419380010086001c015805d0036014c03a807980b200440c3407599361bf464c405780ae1bcc37e8ca080af327c37b8ca280a700240ba81890086016400880f70067016ca1980b88037010c04b801b1836016412980bb05262faa00dc021064e010c04b801b1876306408980f517d1006e01083270086025c378801b183a30fc08980f500a5006e01083270736010c04b801b006630e460b811301ea2f9a019c04303560164008842d00b500ae021809700562a3c52d8a63151a044c3788a511522026c545402b8086025c0158a9914be1bdc54a8a9d0136295c14980ba8057010c37986fd1526297454d8a650136044c52a400787360004034801b00420cc409581750312001c008915500b605b4a1e842d0af5001e02c80428003010c019800103360392000c009008600cc04b80bb000202a40ca80a3033a063c04f808b05b616dc003802b00ba078c55a402b948628dc3808a3a800f2c6c583870116250006015805b0002019c21680c10122033a000c05b008600040bd8059085a00dc03c8006800300cc0478000805700ec0668033008600a40548195033a4c8c0154033811200cc02b803b02be1bb202bc0890066425c0638009008601d4051803300b602a404480bb0dda1b9c9e580b9226a0c14209864301be16542e185590af202540d081a900fa028402a820900ad01d600480890066425c05d854f01ee038406680c7279602e460b839d0141019e0218059013100ce021802901660224342805b006600dc091842d0cd201e49348075000202d417f84d100cd01e61278034806700a402d8685008601640228033027203740bb807902060ce40964089811200a4075805b015a000400380b101e1001e091859901190006004802900b61a1402180b901b200040948059006e10b40b58007001207748f740078176085c1a6800681d700a4066c0430167004402c817a815b1344098849b0a550276147805a8133010c054817a81130224048c0cd0b3e0232044c04302fa01c40678095034206a4015c13f005602242db8090812b010c05180fd0176025404c82db017241e412a811681331a1402180ad013a02cc077810113020cb40db83b701a6093424d809901d63e1c90740fd8012049404580ed003a260407740cf801205f402180590a9e004405c813e8197002405180ce80e300241998685008603f403880a3034e042c04580fb069204b4065811a82170ccc0388043034e04dc147810981722cb45a086f3168502560048043014607741228d23012a347a07ec685060e0bfc18280ad072e04bc00a8231078203d6021825300b1039619980208123017404840d38382093406b40c183020b3a057c0750bae0632050c171174902460488c6f030a31c2048c09119221bec65140918dea0c0a03eca95193601745d9407580d605443744071866602ba034c345055d019600486330c7a1b4a021c04300e2019401d8069005201d405f89d080eb00ec0ac407180d20194008807d00d200a4032803b002202ec0388091132e028411e8075132201a41dd80c10d2a034c34285b90b6e042c0cb81092549034e4c994a705be0da44bf407580e202444cb80bb1306264414c86f900ea25e2048c0690052019401d804325a901c603480650122034c1df8065007601a401482f70dda02ec4f6807101fa28942d78329143e07444eb40d38052034a038c0bb13da289407e85b900e228a41ba82df13ad0246034809100ca00ec0608029008602ec088825f01a627b451280fd0b7202ac0388363269d034e01d80bf826a1b5c9ab40a183721b5c12c409180d201940c8804306aa028400a87be80d3002404180650076004405d809102a614fc1d9816f017e153c4c589e506de44d40348333021902fe00480f50286260c086815d064e0ccc4bc897f2152264a048c0650022010c004809101ea022c6e040918012153c07b89c680cb002405f81df017602440f282410086272c03280b8817f085c04880bb0d7a03cc120923f017e036204ac09522b10196032801501c9025604a80c080fb0024092807d0115025605d87c10e4a475416040918086418c02d40438086) (ReplayFast.packedGroup 5 0xc2c000804300b2004412982a300b60324118834b238200dc8a24003865e000c03980ab0041000e000835706da0cbc02180a9015607cc0fa82308003010c0008005065e001c054819b000602ac02781f5025d000e00480070086028c00281a70366002c001827d01da022a001c009000e00141dd8043034e06cc0cd80a3005200041978687226a41b400186470116043c305868e8017001c014800b00b615e40008039000a16f42dc85a707c6107c00681452269003600380050086066c05480290c1e01c2005c03d000f00140c4807300020cbc09581750042034c0554005800a00440338029051e001600d80bb00260ecc00080050172168c06c808d0012010c0548023005201fc0154005803601fc02d80bb00260ecc0008043000a0cdc2d985bd0b4e036401480a9005a43ac1f283df01560034005841d083e07d406880330c22001c06a8108805b002400d80430152008c014807f094e04fc015c00301160204390905300a1001605d80130766001407c802b01b201bc0008043005202a40d4909706fe0df4194817303ae42440fb85be8057104c0ab401b830e004c000802b0b66076c2d780f900de14b400d80090d0e02ec00983b30086028c129805b0a9e34cc1bd943324d1006e004804300aa030c1e380030115004e0218001040a004c10b801b0105004e00080130b7616bc015c0f32042016a00dc0bb04820a7c3ae871d010a44940548168802731fc10b80090d7a0482003c30503ea18443764003813e00a40998165002500060048043000e028c000801b00061a54209802b0116059401681b3035a130c0208469020a47042e281070aa610ac2ff402d8012001c01580430146022c001822a8057006c02180070056104c0148001008e02e4074802d034e06840d4806109861304305846909220134068402d8006010c00380bb000200c401a827d005a06cc14c89f0806300ac00380470172000c014909702c100ae001801b0086001c05d8029000200ac02e81a90366104c02f82db0b8e183496a402b8012006c02180070152028c0148001024a022c04f8165002641c40d981ad00d20c54209802a8027425c37386eb0236004c0a4400384aa006c00380290002104c029800300621a5405c8057007e018c30386e10b8a0f6c0354063800e0004021817904f900fe0218007017202ec0148001035206740bf8035005a0a5c01f85c50c122b9408c8ae6807f165c04640318036104c0218007017600042e385c900ba15a40d481b3007e017c80f82da80070004003801b04aa014c2098043015200c402e81a9035e000a02ec0070002010c03781a70d1d00c600d84130086)) (q (ReplayFast.packedGroup 4 0x28c004821701e604841458048800b0014003809c800b001c000842b0ae2104c1f1800f001617a42f88049017e02ec0028003000208245c28baf03a228c45c44007801200a4000804300b2004402d842d006e09c400f80a6800b010c34380011c1a00a46c5830705fe0c1417b80dd002a016412980d6800700040018e0d1b16037418282f701560112001c0090002001400186c7001a1a5485e85e90b76168c2f885ef0222002402180a9002603fc01480010d8e001c055806d05f6005c32485570922003c25f91ef0f55005e0048043015202ac03680130052028c00086c7000e1b3435a864f04f2009400b8157098612fc296801908aa00cc079808124021c7c03b87150179005e0048043014602a401480010d6a116c22980b708a214b4019801703ca01ec013802e802f002402180a9004a02ec00086b52402055c03b920d0095004e17e830b01550036002802900060274005c42b0ae2056a003c685066e16cc2d380ab013a0c040f98e8b23b20412001c009008600140548003000202e400380a5066e1a9c35581630155001e00480430146016c0008065054602a40cf81a9022a005c045816501f64c9c07340058012000c0218021000a0bf417a833700b2004402d80b9085a00dc0cf91ef02d6153a002c021015607cc0fa80090602) (q (ReplayFast.packedGroup 2 0x240028003000219bc003c3b70da500161478029000e05ea001c0030132001c0048043000a028c00080c5016200540a3801d025e0354068808b03aa02444ca40058012000401d82a300ce016c8aa842d0395000e0be80090006000400380bb000a02e400580f70a9e019c02d825321da0dbc1a7400b8086) (ReplayFast.packedGroup 1 0xe3000609340048005000600040058673000d002e001800b000a016c01c933e8017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31116 : (runProg 6 (evenMask 217) (s31116,get4 s31116 0) p31116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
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
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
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
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h39 h56 h74 h85 h94 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u33 := (R u39 (R u37 Z1878 37) 39)
  have u45 := (R u39 (R u37 Z1879 37) 39)
  have u53 := (R u39 (R u37 Z1880 37) 39)
  have u5 := (R u39 (R u37 Z1881 37) 39)
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s31116 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R Z7815 u104 104),(R u1 Z3 1)⟩,⟨(R u91 Z982 91),(R Z4874 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1831,Z5509,Z1831,Z1831⟩,⟨Z2805,(R (R Z6915 u10 10) u74 74),Z2805,Z2805⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4208,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u85 Z1186 85),Z5011,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2197 108),(R Z5749 u56 56),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7139,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4508,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1384 91),Z5135,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2377,Z6162,Z2377,Z2377⟩,⟨Z3280,(R (R (R Z7267 u10 10) u74 74) u104 104),Z3280,Z3280⟩⟩,⟨⟨Z790,(R Z4756 u8 8),Z790,Z790⟩,⟨(R u94 Z1551 94),(R Z5323 u56 56),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2594,Z6656,Z2594,Z2594⟩,⟨Z3594,(R (R Z7545 u104 104) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,(R Z4000 u8 8),Z35,Z35⟩,⟨Z1029,(R (R Z4898 u8 8) u56 56),Z1029,Z1029⟩,⟨(R u101 Z1898 101),(R Z5581 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2909 u104 104) u128 128),Z6992,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R Z347 u69 69),Z4284,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1229,Z5061,Z1229,Z1229⟩,⟨(R u108 Z2258 108),Z5787,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3112 57),(R (R Z7174 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4572,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1402 27),Z5162,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2427,(R (R Z6216 u10 10) u74 74),Z2427,Z2427⟩,⟨Z3376,Z7337,Z3376,Z3376⟩⟩,⟨⟨Z814,(R Z4776 u8 8),Z814,Z814⟩,⟨(R u91 Z1591 91),Z5388,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2679 116),(R (R Z6752 u10 10) u74 74),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3689,(R Z7659 u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4064,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1111,Z4918,Z1111,Z1111⟩,⟨(R u39 (R u37 Z1970 37) 39),Z5640,(R u39 (R u37 Z1970 37) 39),(R u39 (R u37 Z1970 37) 39)⟩,⟨(R u121 Z2937 121),(R Z7026 u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z402 u104 104),Z4364,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1247,Z5085,Z1247,Z1247⟩,⟨(R u108 Z2274 108),Z5850,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3181 u30 30),(R (R Z7199 u10 10) u74 74),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u94 Z717 94),Z4640,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5188 u56 56),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2455,Z6382,Z2455,Z2455⟩,⟨Z3469,(R Z7453 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4803 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u94 Z1646 94),(R Z5450 u56 56),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u116 Z2695 116),(R Z6805 u128 128),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3749,(R Z7743 u104 104),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4136,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u94 Z1138 94),Z4979,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R Z2138 u44 44),Z5699,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2954 57),Z7080,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4436,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1330 u10 10) u30 30),Z5110,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨Z2348,Z5994,Z2348,Z2348⟩,⟨Z3252,(R (R Z7235 u10 10) u74 74),Z3252,Z3252⟩⟩,⟨⟨Z764,Z4704,Z764,Z764⟩,⟨(R u94 Z1535 94),Z5240,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R Z2562 u52 52),Z6580,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3551,Z7510,Z3551,Z3551⟩⟩,⟨⟨Z931,(R Z4847 u8 8),Z931,Z931⟩,⟨Z1760,Z5479,Z1760,Z1760⟩,⟨(R (R (R Z2774 u38 38) u53 53) u56 56),Z6869,(R (R (R Z2774 u38 38) u53 53) u56 56),(R (R (R Z2774 u38 38) u53 53) u56 56)⟩,⟨Z3816,Z7784,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3877,Z7835,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1001,(R Z4880 u8 8),Z1001,Z1001⟩,⟨(R u116 Z1847 116),(R Z5538 u56 56),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2839,Z6934,Z2839,Z2839⟩⟩,⟨⟨Z287,Z4228,Z287,Z287⟩,⟨(R u85 Z1190 85),Z5034,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2203 108),Z5760,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7144 u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4524,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1389 91),Z5141,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2381,(R (R Z6186 u10 10) u74 74),Z2381,Z2381⟩,⟨Z3322,(R (R Z7278 u10 10) u74 74),Z3322,Z3322⟩⟩,⟨⟨(R Z801 u8 8),(R Z4760 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1558 27),Z5351,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2621 116),Z6722,(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3614,(R Z7566 u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4016 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1034 116),(R Z4902 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1936 101),Z5590,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2923 57),Z6999,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z4300 u56 56),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1233,Z5070,Z1233,Z1233⟩,⟨(R u108 Z2262 108),Z5804,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3137 121),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z675,Z4588,Z675,Z675⟩,⟨(R u91 Z1422 91),Z5171,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2433 u103 103),Z6276,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3433,(R Z7387 u128 128),Z3433,Z3433⟩⟩,⟨⟨Z818,(R Z4782 u8 8),Z818,Z818⟩,⟨(R u91 Z1598 91),Z5401,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2683 116),(R (R Z6758 u10 10) u74 74),(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3708,(R Z7665 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4080,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1124 85),Z4930,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u39 (R u37 Z1974 37) 39),(R Z5659 u56 56),(R u39 (R u37 Z1974 37) 39),(R u39 (R u37 Z1974 37) 39)⟩,⟨(R u121 Z2942 121),(R (R Z7039 u10 10) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z424 1),Z4384,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1252,Z5090,Z1252,Z1252⟩,⟨(R u101 Z2310 101),Z5861,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u94 Z3194 94),(R (R Z7205 u10 10) u74 74),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z729,Z4656,Z729,Z729⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5192,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2465,Z6454,Z2465,Z2465⟩,⟨Z3491,(R Z7462 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z883,(R Z4807 u8 8),Z883,Z883⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5460 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2699 116),Z6839,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3763,Z7754,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z172,Z4152,Z172,Z172⟩,⟨Z1148,Z4992,Z1148,Z1148⟩,⟨(R u108 Z2145 108),Z5705,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2974 121),Z7086,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4452,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1357 u74 74),Z5114,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R (R Z2354 u38 38) u45 45),Z6010,(R (R Z2354 u38 38) u45 45),(R (R Z2354 u38 38) u45 45)⟩,⟨(R Z3259 u128 128),(R (R (R Z7249 u10 10) u74 74) u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z771,(R Z4720 u56 56),Z771,Z771⟩,⟨(R u94 Z1539 94),Z5251,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u116 Z2570 116),Z6596,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3568,Z7526,Z3568,Z3568⟩⟩,⟨⟨Z935,(R Z4856 u8 8),Z935,Z935⟩,⟨Z1765,Z5491,Z1765,Z1765⟩,⟨Z2781,Z6892,Z2781,Z2781⟩,⟨Z3835,Z7789,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1014 u52 52),(R Z4884 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1854 116),Z5550,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2855 u103 103),Z6949,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R Z295 u69 69),Z4248,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1201,Z5041,Z1201,Z1201⟩,⟨Z2222,Z5772,Z2222,Z2222⟩,⟨(R Z3074 u52 52),Z7158,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z621,(R Z4540 u56 56),Z621,Z621⟩,⟨Z1394,Z5147,Z1394,Z1394⟩,⟨Z2392,(R (R Z6198 u10 10) u74 74),Z2392,Z2392⟩,⟨Z3341,(R (R Z7284 u10 10) u74 74),Z3341,Z3341⟩⟩,⟨⟨Z806,(R (R Z4764 u8 8) u56 56),Z806,Z806⟩,⟨(R u27 Z1565 27),Z5361,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2630 116),Z6734,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3633,Z7647,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4032 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4907,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1940 101),Z5595,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2929 57),Z7007,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z384,Z4320,Z384,Z384⟩,⟨Z1237,Z5075,Z1237,Z1237⟩,⟨(R u108 Z2266 108),Z5821,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3144 121),(R (R (R Z7187 u10 10) u74 74) u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z697 u10 10) u30 30),Z4604,(R (R Z697 u10 10) u30 30),(R (R Z697 u10 10) u30 30)⟩,⟨(R u91 Z1426 91),Z5176,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2438,Z6316,Z2438,Z2438⟩,⟨Z3441,Z7425,Z3441,Z3441⟩⟩,⟨⟨Z822,(R Z4791 u8 8),Z822,Z822⟩,⟨Z1625,(R Z5412 u56 56),Z1625,Z1625⟩,⟨(R u116 Z2687 116),Z6783,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3716,Z7680,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4100,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1128 85),Z4959,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2096 121),Z5667,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2946,(R (R (R Z7045 u10 10) u74 74) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z455 u74 74),Z4404,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5099,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2317 101),(R Z5871 u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u94 Z3204 94),(R (R Z7210 u10 10) u74 74),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z754,Z4672,Z754,Z754⟩,⟨(R u94 Z1527 94),(R Z5218 u56 56),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u57 Z2490 57),(R Z6464 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3512,Z7474,Z3512,Z3512⟩⟩,⟨⟨Z901,(R Z4812 u8 8),Z901,Z901⟩,⟨Z1726,(R Z5469 u56 56),Z1726,Z1726⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6851,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3780,Z7761,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z186,Z4168,Z186,Z186⟩,⟨(R u85 Z1175 85),Z4996,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2157 108),Z5716,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2978 121),Z7109,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z582,Z4468,Z582,Z582⟩,⟨(R u27 Z1374 27),Z5122,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2368,(R Z6070 u104 104),Z2368,Z2368⟩,⟨Z3265,(R (R Z7255 u10 10) u74 74),Z3265,Z3265⟩⟩,⟨⟨Z775,(R Z4733 u8 8),Z775,Z775⟩,⟨(R u94 Z1543 94),Z5256,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u116 Z2579 116),(R Z6610 u104 104),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3574,Z7533,Z3574,Z3574⟩⟩,⟨⟨(R u27 Z954 27),(R Z4862 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1813 u103 103),Z5497,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2794,(R (R Z6902 u10 10) u74 74),Z2794,Z2794⟩,⟨Z3859,(R Z7796 u128 128),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3984 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1025 116),(R Z4888 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5569,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2886 116),Z6973,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z300,Z4268,Z300,Z300⟩,⟨Z1212,Z5054,Z1212,Z1212⟩,⟨(R u108 Z2254 108),(R Z5783 u56 56),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u108 Z3094 108),(R Z7166 u128 128),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z656,Z4556,Z656,Z656⟩,⟨(R u27 Z1398 27),Z5154,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2415,(R (R (R Z6203 u10 10) u74 74) u104 104),Z2415,Z2415⟩,⟨Z3359,(R (R (R Z7291 u10 10) u74 74) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z810,(R Z4768 u8 8),Z810,Z810⟩,⟨(R u91 Z1584 91),Z5371,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2675 116),Z6746,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3641,Z7654,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4048 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4913,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u39 (R u37 Z1960 37) 39),(R Z5634 u56 56),(R u39 (R u37 Z1960 37) 39),(R u39 (R u37 Z1960 37) 39)⟩,⟨(R u121 Z2933 121),(R Z7014 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z391,Z4344,Z391,Z391⟩,⟨Z1243,Z5081,Z1243,Z1243⟩,⟨(R u108 Z2270 108),Z5845,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3166,(R (R Z7193 u10 10) u74 74),Z3166,Z3166⟩⟩,⟨⟨(R u94 Z707 94),Z4620,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u91 Z1430 91),Z5181,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2445,Z6366,Z2445,Z2445⟩,⟨Z3460,Z7448,Z3460,Z3460⟩⟩,⟨⟨Z828,(R Z4798 u8 8),Z828,Z828⟩,⟨(R u94 Z1634 94),Z5416,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u116 Z2691 116),(R Z6792 u128 128),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3722,Z7738,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,Z4120,Z141,Z141⟩,⟨(R u94 Z1132 94),Z4967,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2112,Z5690,Z2112,Z2112⟩,⟨(R u57 Z2950 57),(R (R Z7051 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4420,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5103,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2329,Z5989,Z2329,Z2329⟩,⟨Z3220,(R (R Z7229 u10 10) u74 74),Z3220,Z3220⟩⟩,⟨⟨Z759,Z4688,Z759,Z759⟩,⟨(R u94 Z1531 94),Z5222,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2541,Z6550,Z2541,Z2541⟩,⟨Z3539,Z7502,Z3539,Z3539⟩⟩,⟨⟨Z922,(R Z4841 u8 8),Z922,Z922⟩,⟨Z1749,Z5473,Z1749,Z1749⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6858 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3789,(R Z7773 u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z191,Z4184,Z191,Z191⟩,⟨Z1181,Z5000,Z1181,Z1181⟩,⟨Z2188,Z5736,Z2188,Z2188⟩,⟨(R u121 Z2982 121),Z7128,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4488,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1380 91),Z5131,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2373,(R (R Z6102 u10 10) u74 74),Z2373,Z2373⟩,⟨Z3271,(R (R Z7262 u10 10) u74 74),Z3271,Z3271⟩⟩,⟨⟨Z781,(R Z4752 u8 8),Z781,Z781⟩,⟨(R u94 Z1547 94),Z5310,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u116 Z2583 116),(R Z6623 u104 104),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3579,(R Z7540 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u91 Z973 91),(R Z4867 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1818,(R Z5505 u56 56),Z1818,Z1818⟩,⟨Z2801,(R (R Z6908 u10 10) u74 74),Z2801,Z2801⟩,⟨Z3863,(R (R Z7807 u104 104) u128 128),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R (R Z7816 u104 104) u128 128),(R u1 Z5 1)⟩,⟨Z985,(R Z4876 u8 8),Z985,Z985⟩,⟨(R (R Z1839 u44 44) u52 52),Z5518,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2806,(R (R (R Z6916 u10 10) u74 74) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4212,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u85 Z1187 85),(R Z5017 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2198 108),Z5750,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7140,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4512,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1385 91),Z5136,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2378,(R (R Z6171 u10 10) u74 74),Z2378,Z2378⟩,⟨Z3283,(R (R (R Z7269 u10 10) u74 74) u104 104),Z3283,Z3283⟩⟩,⟨⟨Z796,(R Z4757 u8 8),Z796,Z796⟩,⟨(R u94 Z1552 94),Z5325,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R Z2616 u52 52),(R Z6688 u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3595,Z7552,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4004 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1030 116),(R (R Z4899 u8 8) u56 56),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1899 101),(R Z5582 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2915 57),(R Z6993 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z4288,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1230,Z5065,Z1230,Z1230⟩,⟨(R u108 Z2259 108),Z5788,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3118 57),(R (R Z7176 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4576 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1403 27),Z5163,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2429 u103 103),(R (R Z6222 u10 10) u74 74),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3378,Z7356,Z3378,Z3378⟩⟩,⟨⟨Z815,(R Z4777 u8 8),Z815,Z815⟩,⟨(R u91 Z1592 91),Z5397,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2680 116),(R (R Z6754 u10 10) u74 74),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3690,(R Z7661 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4068,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,Z4919,Z1114,Z1114⟩,⟨(R u39 (R u37 Z1971 37) 39),Z5641,(R u39 (R u37 Z1971 37) 39),(R u39 (R u37 Z1971 37) 39)⟩,⟨(R u121 Z2939 121),Z7029,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z403 u104 104),Z4368,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1248,Z5086,Z1248,Z1248⟩,⟨(R u108 Z2275 108),Z5851,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3183 u30 30),(R (R Z7200 u10 10) u74 74),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z719 u74 74),Z4644,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1470 u30 30),(R Z5189 u56 56),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2457 u44 44),Z6384,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3470,Z7455,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z866 65),(R Z4804 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1649,Z5451,Z1649,Z1649⟩,⟨(R u116 Z2696 116),Z6819,(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3756,(R Z7745 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4140,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u94 Z1139 94),Z4984,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R (R Z2140 u10 10) u44 44),Z5700,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2955 57),(R Z7081 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4440,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1331 u10 10),(R Z5111 u56 56),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R (R Z2350 u38 38) u45 45),Z5996,(R (R Z2350 u38 38) u45 45),(R (R Z2350 u38 38) u45 45)⟩,⟨Z3253,(R (R Z7236 u10 10) u74 74),Z3253,Z3253⟩⟩,⟨⟨Z765,Z4708,Z765,Z765⟩,⟨(R u94 Z1536 94),Z5244,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2563 u52 52),Z6584,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3563,Z7522,Z3563,Z3563⟩⟩,⟨⟨Z932,(R Z4849 u8 8),Z932,Z932⟩,⟨Z1761,Z5480,Z1761,Z1761⟩,⟨(R (R (R Z2776 u38 38) u53 53) u56 56),(R Z6873 u128 128),(R (R (R Z2776 u38 38) u53 53) u56 56),(R (R (R Z2776 u38 38) u53 53) u56 56)⟩,⟨Z3823,Z7785,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R Z7836 u128 128),(R u65 Z19 65)⟩,⟨Z1010,(R Z4881 u8 8),Z1010,Z1010⟩,⟨Z1848,Z5539,Z1848,Z1848⟩,⟨Z2841,Z6936,Z2841,Z2841⟩⟩,⟨⟨Z289,Z4232,Z289,Z289⟩,⟨Z1193,(R Z5038 u56 56),Z1193,Z1193⟩,⟨(R u108 Z2205 108),Z5767,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7147 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4528,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1391 91),(R Z5144 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2382,(R (R Z6188 u10 10) u74 74),Z2382,Z2382⟩,⟨Z3331,(R (R Z7280 u10 10) u74 74),Z3331,Z3331⟩⟩,⟨⟨(R Z802 u8 8),(R Z4761 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1559 27),Z5357,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2623 116),(R Z6723 u104 104),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3615,Z7643,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4020 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 Z1035 116),(R Z4903 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1937 101),Z5591,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2924 57),(R Z7001 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z380,Z4304,Z380,Z380⟩,⟨Z1234,Z5072,Z1234,Z1234⟩,⟨(R u108 Z2263 108),Z5805,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3138 121),(R (R Z7182 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z680,Z4592,Z680,Z680⟩,⟨(R u91 Z1423 91),Z5173,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2434 u103 103),Z6310,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3436,Z7401,Z3436,Z3436⟩⟩,⟨⟨Z819,(R Z4783 u8 8),Z819,Z819⟩,⟨Z1606,Z5402,Z1606,Z1606⟩,⟨(R u116 Z2684 116),(R (R Z6761 u10 10) u74 74),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3710,Z7673,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4084,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1125 85),Z4934,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5660,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2943 121),(R (R Z7041 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4388,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5093,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2311 101),Z5862,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3201,(R (R Z7206 u10 10) u74 74),Z3201,Z3201⟩⟩,⟨⟨Z747,(R Z4660 u56 56),Z747,Z747⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5193,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R u108 Z2468 108),Z6456,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3495,(R Z7463 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z894,(R (R Z4809 u8 8) u56 56),Z894,Z894⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5461,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2729 101),Z6842,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3775,Z7756,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z178,Z4156,Z178,Z178⟩,⟨(R Z1169 u21 21),Z4993,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2148,Z5710,Z2148,Z2148⟩,⟨(R u121 Z2975 121),(R Z7087 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z560,(R Z4456 u56 56),Z560,Z560⟩,⟨(R u27 Z1363 27),Z5115,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2355 u38 38),(R (R Z6036 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3260 u128 128),(R (R Z7251 u10 10) u74 74),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z772,Z4724,Z772,Z772⟩,⟨(R u94 Z1540 94),Z5252,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u116 Z2571 116),(R Z6598 u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3569,Z7528,Z3569,Z3569⟩⟩,⟨⟨Z936,(R Z4857 u8 8),Z936,Z936⟩,⟨(R u39 Z1771 39),Z5492,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨Z2790,Z6896,Z2790,Z2790⟩,⟨Z3841,(R Z7790 u128 128),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3892,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,(R (R Z4885 u8 8) u56 56),Z1018,Z1018⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5557,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R Z2856 u103 103),(R Z6951 u104 104),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R Z296 u69 69),Z4252,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1202,(R Z5051 u56 56),Z1202,Z1202⟩,⟨(R u108 Z2250 108),Z5773,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7161,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4544,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u27 Z1395 27),Z5150,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2401,(R (R Z6200 u10 10) u74 74),Z2401,Z2401⟩,⟨Z3352,(R (R Z7285 u10 10) u74 74),Z3352,Z3352⟩⟩,⟨⟨Z807,(R Z4765 u8 8),Z807,Z807⟩,⟨(R u27 Z1566 27),Z5366,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2639,(R Z6740 u104 104),Z2639,Z2639⟩,⟨Z3635,Z7649,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4036 u8 8) u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4908,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1941 101),Z5596,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2930 121),(R Z7010 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z385,Z4328,Z385,Z385⟩,⟨Z1240,Z5076,Z1240,Z1240⟩,⟨(R u108 Z2267 108),Z5829,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3155,(R (R Z7188 u10 10) u74 74),Z3155,Z3155⟩⟩,⟨⟨(R u94 Z700 94),(R Z4608 u56 56),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1427 91),Z5177,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2439,(R Z6318 u104 104),Z2439,Z2439⟩,⟨Z3443,Z7428,Z3443,Z3443⟩⟩,⟨⟨Z823,(R Z4792 u8 8),Z823,Z823⟩,⟨Z1626,(R Z5413 u56 56),Z1626,Z1626⟩,⟨(R u116 Z2688 116),Z6784,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3718,(R Z7733 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4108 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 (R u85 Z1129 85) 94),(R Z4962 u56 56),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u121 Z2100 121),(R Z5668 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2947 57),(R (R Z7047 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z512,(R Z4408 u56 56),Z512,Z512⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5100,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2320 101),Z5872,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3205 u128 128),(R (R Z7212 u10 10) u74 74),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z755,Z4676,Z755,Z755⟩,⟨(R u94 Z1528 94),Z5219,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u121 Z2525 121),Z6536,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3515,(R Z7478 u128 128),Z3515,Z3515⟩⟩,⟨⟨Z906,(R (R Z4822 u8 8) u56 56),Z906,Z906⟩,⟨(R (R Z1734 u33 33) u38 38),Z5470,(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨(R u101 Z2738 101),Z6853,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3783,(R Z7762 u128 128),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z188,Z4172,Z188,Z188⟩,⟨(R u85 Z1176 85),Z4997,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2160,Z5723,Z2160,Z2160⟩,⟨(R u121 Z2979 121),(R Z7110 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z586 u10 10),Z4472,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u27 Z1377 27),(R Z5123 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2369,(R Z6072 u104 104),Z2369,Z2369⟩,⟨Z3267,(R (R (R Z7257 u10 10) u74 74) u104 104),Z3267,Z3267⟩⟩,⟨⟨Z777,(R Z4740 u8 8),Z777,Z777⟩,⟨(R u94 Z1544 94),Z5276,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u116 Z2580 116),(R Z6618 u104 104),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3575,Z7536,Z3575,Z3575⟩⟩,⟨⟨(R u91 Z964 91),(R (R Z4864 u8 8) u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1814 u103 103),Z5498,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2795,(R (R Z6903 u10 10) u74 74),Z2795,Z2795⟩,⟨Z3860,(R Z7803 u104 104),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3988 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1026,(R Z4891 u8 8),Z1026,Z1026⟩,⟨(R u101 Z1890 101),Z5570,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2889,(R Z6974 u104 104),Z2889,Z2889⟩⟩,⟨⟨Z331,Z4272,Z331,Z331⟩,⟨(R (R Z1224 u8 8) u56 56),Z5055,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2255 108),(R Z5784 u56 56),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7170,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R Z665 u69 69),Z4560,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1399 27),Z5155,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2418,(R (R (R Z6204 u10 10) u74 74) u104 104),Z2418,Z2418⟩,⟨Z3372,Z7311,Z3372,Z3372⟩⟩,⟨⟨Z811,(R Z4769 u8 8),Z811,Z811⟩,⟨(R u91 Z1585 91),Z5372,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2676 116),(R Z6747 u128 128),(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3652,Z7655,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4052,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1095,Z4914,Z1095,Z1095⟩,⟨(R u39 (R u37 Z1961 37) 39),Z5635,(R u39 (R u37 Z1961 37) 39),(R u39 (R u37 Z1961 37) 39)⟩,⟨(R u121 Z2934 121),(R (R Z7015 u104 104) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z393,Z4348,Z393,Z393⟩,⟨Z1244,Z5082,Z1244,Z1244⟩,⟨(R u108 Z2271 108),(R Z5847 u56 56),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3170,(R (R (R Z7194 u10 10) u74 74) u104 104),Z3170,Z3170⟩⟩,⟨⟨(R u94 Z711 94),Z4624,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1446,Z5184,Z1446,Z1446⟩,⟨Z2449,Z6368,Z2449,Z2449⟩,⟨Z3462,Z7450,Z3462,Z3462⟩⟩,⟨⟨Z829,(R Z4800 u8 8),Z829,Z829⟩,⟨(R u94 Z1635 94),Z5417,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u116 Z2692 116),Z6796,(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3742,Z7739,Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z156,Z4124,Z156,Z156⟩,⟨Z1133,Z4972,Z1133,Z1133⟩,⟨Z2117,Z5693,Z2117,Z2117⟩,⟨(R u57 Z2951 57),Z7059,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4424,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1307,Z5105,Z1307,Z1307⟩,⟨Z2341,Z5990,Z2341,Z2341⟩,⟨Z3221,(R (R (R Z7230 u10 10) u74 74) u104 104),Z3221,Z3221⟩⟩,⟨⟨Z760,Z4692,Z760,Z760⟩,⟨(R u94 Z1532 94),Z5227,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2547,(R Z6570 u104 104),Z2547,Z2547⟩,⟨Z3540,Z7503,Z3540,Z3540⟩⟩,⟨⟨Z924,(R Z4842 u8 8),Z924,Z924⟩,⟨Z1755,Z5474,Z1755,Z1755⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6860 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3792,(R Z7774 u104 104),Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z192,Z4188,Z192,Z192⟩,⟨Z1182,Z5005,Z1182,Z1182⟩,⟨(R Z2193 u44 44),Z5737,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2998,Z7132,Z2998,Z2998⟩⟩,⟨⟨(R Z590 u44 44),Z4492,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1381 91),Z5132,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2374,Z6134,Z2374,Z2374⟩,⟨Z3274,(R (R Z7263 u10 10) u74 74),Z3274,Z3274⟩⟩,⟨⟨Z783,(R Z4753 u8 8),Z783,Z783⟩,⟨(R u94 Z1548 94),Z5315,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2584,(R Z6624 u104 104),Z2584,Z2584⟩,⟨Z3589,(R Z7541 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u91 Z977 91),(R Z4869 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1819,Z5506,Z1819,Z1819⟩,⟨Z2802,(R (R (R Z6909 u10 10) u74 74) u104 104),Z2802,Z2802⟩,⟨Z3864,(R Z7809 u104 104),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R (R Z7817 u104 104) u128 128),(R u1 Z9 1)⟩,⟨Z989,(R Z4877 u8 8),Z989,Z989⟩,⟨(R (R Z1844 u44 44) u52 52),Z5526,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2834,(R Z6924 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4220,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u85 Z1188 85),Z5020,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2200 108),Z5751,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7142,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z608,Z4516,Z608,Z608⟩,⟨(R u91 Z1387 91),Z5137,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2379,(R (R Z6172 u10 10) u74 74),Z2379,Z2379⟩,⟨(R Z3288 u56 56),(R (R (R Z7270 u10 10) u74 74) u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4758 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1553,Z5326,Z1553,Z1553⟩,⟨(R Z2618 u52 52),Z6713,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3596,Z7554,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4008 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1031 116),(R (R Z4900 u8 8) u56 56),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1901 101),Z5584,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2916 57),Z6995,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z4292,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1231,Z5066,Z1231,Z1231⟩,⟨(R u108 Z2260 108),Z5796,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3132 121),(R (R Z7178 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z671,Z4580,Z671,Z671⟩,⟨(R u27 Z1404 27),Z5165,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2430 u103 103),(R (R Z6224 u10 10) u74 74),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3380,Z7360,Z3380,Z3380⟩⟩,⟨⟨Z816,(R (R Z4780 u8 8) u56 56),Z816,Z816⟩,⟨(R u91 Z1596 91),(R Z5399 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2681 116),(R (R Z6755 u10 10) u74 74),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3691,(R Z7662 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4072,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1122 85),Z4924,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u39 (R u37 Z1972 37) 39),Z5644,(R u39 (R u37 Z1972 37) 39),(R u39 (R u37 Z1972 37) 39)⟩,⟨(R u121 Z2940 121),Z7034,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z404 u104 104),Z4372,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1249,Z5087,Z1249,Z1249⟩,⟨(R u101 Z2304 101),Z5852,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3192,(R (R (R Z7201 u10 10) u74 74) u128 128),Z3192,Z3192⟩⟩,⟨⟨Z724,Z4648,Z724,Z724⟩,⟨(R (R Z1472 u21 21) u30 30),Z5190,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R Z2458 u44 44),Z6390,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3472,Z7456,Z3472,Z3472⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4805 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1657 u128 128),Z5452,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2697 116),Z6820,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3760,(R Z7746 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4144,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1140,Z4988,Z1140,Z1140⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z5702 u56 56),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u57 Z2956 57),Z7083,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4444,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1344 94),Z5112,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R (R Z2351 u38 38) u45 45),(R Z5998 u104 104),(R (R Z2351 u38 38) u45 45),(R (R Z2351 u38 38) u45 45)⟩,⟨Z3257,(R (R (R Z7237 u10 10) u74 74) u128 128),Z3257,Z3257⟩⟩,⟨⟨Z768,(R Z4712 u56 56),Z768,Z768⟩,⟨(R u94 Z1537 94),Z5245,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R Z2565 u52 52),Z6590,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3564,(R Z7523 u104 104),Z3564,Z3564⟩⟩,⟨⟨Z933,(R Z4852 u8 8),Z933,Z933⟩,⟨Z1762,Z5485,Z1762,Z1762⟩,⟨(R (R (R Z2777 u38 38) u53 53) u56 56),Z6876,(R (R (R Z2777 u38 38) u53 53) u56 56),(R (R (R Z2777 u38 38) u53 53) u56 56)⟩,⟨Z3830,(R Z7786 u128 128),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,Z7846,(R u65 Z21 65)⟩,⟨(R Z1011 u52 52),(R Z4882 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5540,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2850,Z6937,Z2850,Z2850⟩⟩,⟨⟨Z293,(R Z4240 u56 56),Z293,Z293⟩,⟨Z1194,Z5039,Z1194,Z1194⟩,⟨Z2207,Z5769,Z2207,Z2207⟩,⟨Z3052,(R Z7150 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R Z612 u74 74),Z4532,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1392 91),Z5145,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2388,(R (R Z6194 u10 10) u74 74),Z2388,Z2388⟩,⟨Z3337,(R (R Z7281 u10 10) u74 74),Z3337,Z3337⟩⟩,⟨⟨(R Z803 u8 8),(R Z4762 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1560 27),Z5358,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2626 116),(R (R Z6731 u10 10) u74 74),(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3619,(R Z7644 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4024 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1036,Z4904,Z1036,Z1036⟩,⟨(R u101 Z1938 101),Z5592,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2925 57),Z7004,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z381,Z4308,Z381,Z381⟩,⟨Z1235,Z5073,Z1235,Z1235⟩,⟨(R u108 Z2264 108),(R Z5812 u56 56),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3142 121),(R (R Z7185 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z686,Z4596,Z686,Z686⟩,⟨(R u91 Z1424 91),(R Z5174 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2435,Z6312,Z2435,Z2435⟩,⟨Z3437,Z7402,Z3437,Z3437⟩⟩,⟨⟨Z820,(R Z4784 u8 8),Z820,Z820⟩,⟨Z1614,Z5406,Z1614,Z1614⟩,⟨(R u116 Z2685 116),(R (R Z6762 u10 10) u74 74),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3713,Z7676,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4088,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u94 (R u85 Z1126 85) 94),Z4935,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u57 Z2067 57),Z5661,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2944 121),(R (R Z7043 u10 10) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4396,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5095,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2313 101),(R Z5869 u56 56),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u94 Z3202 94),(R (R (R Z7207 u10 10) u74 74) u104 104),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z749,Z4664,Z749,Z749⟩,⟨(R u94 Z1483 94),Z5196,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u108 Z2474 108),Z6460,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3508,(R Z7466 u104 104),Z3508,Z3508⟩⟩,⟨⟨Z896,(R Z4810 u8 8),Z896,Z896⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5462,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2732 101),(R Z6848 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3776,(R Z7758 u128 128),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z184,Z4160,Z184,Z184⟩,⟨(R Z1170 u21 21),Z4994,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2154 108),(R Z5713 u56 56),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2976 121),Z7090,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z565,Z4460,Z565,Z565⟩,⟨(R u27 Z1364 27),Z5120,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2366,Z6066,Z2366,Z2366⟩,⟨(R Z3262 u128 128),(R (R Z7252 u10 10) u74 74),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z773,Z4728,Z773,Z773⟩,⟨(R u94 Z1541 94),Z5253,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2573,(R Z6600 u128 128),Z2573,Z2573⟩,⟨Z3570,Z7529,Z3570,Z3570⟩⟩,⟨⟨(R u27 Z941 27),(R Z4858 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1773,Z5493,Z1773,Z1773⟩,⟨Z2792,Z6899,Z2792,Z2792⟩,⟨Z3854,Z7794,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3976 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1019 116),(R Z4886 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u108 Z1859 108),Z5566,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2857 u103 103),Z6953,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z297 u69 69),Z4256,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1203,(R Z5052 u56 56),Z1203,Z1203⟩,⟨(R u108 Z2252 108),Z5778,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7164,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4548,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u27 Z1396 27),Z5152,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2411,(R (R (R Z6201 u10 10) u74 74) u104 104),Z2411,Z2411⟩,⟨Z3353,(R (R (R Z7286 u10 10) u74 74) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z808,(R Z4766 u8 8),Z808,Z808⟩,⟨(R u27 Z1570 27),(R Z5369 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2646,Z6742,Z2646,Z2646⟩,⟨Z3637,Z7650,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4040 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4909,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1957 u104 104),Z5616,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u121 Z2931 121),(R Z7011 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z387,Z4332,Z387,Z387⟩,⟨Z1241,Z5077,Z1241,Z1241⟩,⟨(R u108 Z2268 108),Z5840,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3158,(R (R Z7190 u10 10) u74 74),Z3158,Z3158⟩⟩,⟨⟨(R u94 Z705 94),Z4612,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u91 Z1428 91),Z5178,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2443,Z6362,Z2443,Z2443⟩,⟨Z3445,(R Z7445 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z825,(R (R Z4795 u8 8) u56 56),Z825,Z825⟩,⟨(R Z1627 u30 30),(R Z5414 u56 56),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u116 Z2689 116),Z6787,(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3719,Z7735,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4112,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 (R u85 Z1130 85) 94),Z4963,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u121 Z2102 121),Z5671,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2948 57),(R (R Z7048 u10 10) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4412,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5101,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2322 101),Z5958,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3211,(R (R Z7213 u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z757,(R Z4680 u56 56),Z757,Z757⟩,⟨(R u94 Z1529 94),Z5220,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u121 Z2529 121),(R Z6538 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3536,Z7481,Z3536,Z3536⟩⟩,⟨⟨Z918,(R Z4828 u8 8),Z918,Z918⟩,⟨(R (R Z1735 u33 33) u38 38),Z5471,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u101 Z2740 101),Z6854,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3784,(R Z7770 u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z189,(R Z4176 u56 56),Z189,Z189⟩,⟨(R u85 Z1177 85),(R Z4998 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2168 u74 74),(R Z5734 u56 56),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2980 121),Z7113,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4476,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u91 Z1378 91),Z5124,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2370,Z6080,Z2370,Z2370⟩,⟨Z3268,(R (R Z7259 u10 10) u74 74),Z3268,Z3268⟩⟩,⟨⟨Z778,(R Z4741 u8 8),Z778,Z778⟩,⟨(R u94 Z1545 94),Z5290,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u116 Z2581 116),(R Z6620 u104 104),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3577,Z7537,Z3577,Z3577⟩⟩,⟨⟨(R u91 Z967 91),(R Z4865 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1815,(R Z5503 u56 56),Z1815,Z1815⟩,⟨Z2797,(R (R Z6905 u10 10) u74 74),Z2797,Z2797⟩,⟨Z3861,(R Z7805 u104 104),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3992 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1027,(R Z4892 u8 8),Z1027,Z1027⟩,⟨(R u101 Z1891 101),Z5571,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u116 Z2892 116),Z6976,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z332,Z4276,Z332,Z332⟩,⟨(R (R Z1225 u8 8) u56 56),Z5056,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2256 108),(R Z5785 u56 56),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3105,(R Z7172 u128 128),Z3105,Z3105⟩⟩,⟨⟨(R Z666 u69 69),Z4564,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1400 27),Z5156,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2420,(R (R Z6212 u10 10) u74 74),Z2420,Z2420⟩,⟨Z3373,(R Z7312 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z812,(R Z4772 u8 8),Z812,Z812⟩,⟨(R u91 Z1586 91),Z5381,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2677 116),(R (R Z6748 u10 10) u74 74),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3656,Z7657,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z88,Z4056,Z88,Z88⟩,⟨Z1107,Z4916,Z1107,Z1107⟩,⟨(R u39 (R u37 Z1962 37) 39),Z5636,(R u39 (R u37 Z1962 37) 39),(R u39 (R u37 Z1962 37) 39)⟩,⟨(R u121 Z2935 121),Z7022,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z396,(R Z4356 u56 56),Z396,Z396⟩,⟨Z1245,Z5083,Z1245,Z1245⟩,⟨(R u108 Z2272 108),(R Z5848 u56 56),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3172,(R (R Z7196 u10 10) u74 74),Z3172,Z3172⟩⟩,⟨⟨Z712,Z4628,Z712,Z712⟩,⟨Z1447,Z5185,Z1447,Z1447⟩,⟨Z2450,(R Z6370 u104 104),Z2450,Z2450⟩,⟨Z3463,Z7451,Z3463,Z3463⟩⟩,⟨⟨Z830,(R Z4801 u8 8),Z830,Z830⟩,⟨(R u94 Z1643 94),Z5445,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u116 Z2693 116),Z6797,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3743,(R Z7740 u128 128),Z3743,Z3743⟩⟩⟩,⟨⟨⟨Z161,Z4128,Z161,Z161⟩,⟨(R u94 Z1135 94),Z4976,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2122,Z5695,Z2122,Z2122⟩,⟨(R u57 Z2952 57),Z7073,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4428,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1328 u10 10) u30 30),Z5107,(R (R Z1328 u10 10) u30 30),(R (R Z1328 u10 10) u30 30)⟩,⟨Z2342,Z5992,Z2342,Z2342⟩,⟨Z3234,(R (R Z7232 u10 10) u74 74),Z3234,Z3234⟩⟩,⟨⟨Z761,(R Z4696 u56 56),Z761,Z761⟩,⟨(R u94 Z1533 94),Z5228,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2548,(R Z6572 u104 104),Z2548,Z2548⟩,⟨Z3546,(R Z7504 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z929,(R Z4843 u8 8),Z929,Z929⟩,⟨Z1756,Z5475,Z1756,Z1756⟩,⟨Z2753,(R Z6861 u104 104),Z2753,Z2753⟩,⟨Z3811,(R (R Z7775 u104 104) u128 128),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z193,Z4192,Z193,Z193⟩,⟨Z1183,(R Z5008 u56 56),Z1183,Z1183⟩,⟨(R Z2194 u44 44),(R Z5747 u56 56),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7135,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z4500 u56 56),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u91 Z1382 91),Z5133,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2375,Z6136,Z2375,Z2375⟩,⟨Z3276,(R (R (R Z7264 u10 10) u74 74) u128 128),Z3276,Z3276⟩⟩,⟨⟨Z784,(R Z4754 u8 8),Z784,Z784⟩,⟨(R u94 Z1549 94),Z5318,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2586,(R (R Z6626 u104 104) u128 128),Z2586,Z2586⟩,⟨Z3591,(R Z7543 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u91 Z979 91),(R Z4870 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1822,Z5507,Z1822,Z1822⟩,⟨Z2803,(R (R Z6911 u10 10) u74 74),Z2803,Z2803⟩,⟨Z3866,(R Z7810 u104 104),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3876,Z7834,(R u1 Z10 1)⟩,⟨Z995,(R (R Z4879 u8 8) u56 56),Z995,Z995⟩,⟨(R u108 Z1846 108),Z5529,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2837,Z6926,Z2837,Z2837⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4224,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u85 Z1189 85),Z5029,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2201 108),Z5752,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7143,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4520,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1388 91),Z5138,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2380,(R (R Z6176 u10 10) u74 74),Z2380,Z2380⟩,⟨Z3317,(R (R (R (R Z7271 u10 10) u74 74) u104 104) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R Z799 u8 8),(R Z4759 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1554 27),Z5340,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2619 u52 52),Z6721,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3613,Z7559,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4012 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1033 116),(R Z4901 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),Z5588,(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨(R u57 Z2917 57),Z6996,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z4296,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1232,Z5068,Z1232,Z1232⟩,⟨(R u108 Z2261 108),Z5800,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3136 121),(R (R Z7179 u10 10) u74 74),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z673,Z4584,Z673,Z673⟩,⟨(R u91 Z1421 91),Z5167,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2432 u103 103),(R Z6264 u104 104),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3432,(R Z7362 u104 104),Z3432,Z3432⟩⟩,⟨⟨Z817,(R Z4781 u8 8),Z817,Z817⟩,⟨(R u91 Z1597 91),Z5400,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2682 116),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3707,(R Z7664 u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4076,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u94 (R u85 Z1123 85) 94),Z4925,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u39 (R u37 Z1973 37) 39),Z5650,(R u39 (R u37 Z1973 37) 39),(R u39 (R u37 Z1973 37) 39)⟩,⟨(R u121 Z2941 121),(R (R Z7038 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z405 u104 104),Z4380,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1250,Z5088,Z1250,Z1250⟩,⟨(R u101 Z2307 101),Z5860,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u94 Z3193 94),(R (R Z7203 u10 10) u74 74),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z728,Z4652,Z728,Z728⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5191,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R u108 Z2462 108),Z6396,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3475,Z7459,Z3475,Z3475⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4806 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5453,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2698 116),Z6823,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3762,(R (R Z7747 u104 104) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4148,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u94 Z1141 94),Z4989,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u108 Z2144 108),(R Z5703 u56 56),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2973 121),Z7085,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4448,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1351 94),Z5113,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R (R Z2353 u38 38) u45 45),(R Z6000 u104 104),(R (R Z2353 u38 38) u45 45),(R (R Z2353 u38 38) u45 45)⟩,⟨(R Z3258 u128 128),(R (R Z7248 u10 10) u74 74),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z770,(R Z4716 u56 56),Z770,Z770⟩,⟨(R u94 Z1538 94),Z5248,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u116 Z2568 116),Z6592,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3566,Z7525,Z3566,Z3566⟩⟩,⟨⟨Z934,(R (R Z4855 u8 8) u56 56),Z934,Z934⟩,⟨Z1763,(R Z5490 u56 56),Z1763,Z1763⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6883 u128 128),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3833,Z7788,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R Z7848 u128 128),(R u65 Z22 65)⟩,⟨(R Z1013 u52 52),(R Z4883 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u108 Z1853 108),Z5549,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2853 u103 103),(R Z6938 u104 104),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R Z294 u69 69),Z4244,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1199,Z5040,Z1199,Z1199⟩,⟨Z2209,(R Z5770 u56 56),Z2209,Z2209⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7151 u104 104) u128 128),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z618,Z4536,Z618,Z618⟩,⟨(R u91 Z1393 91),Z5146,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2389,(R (R Z6196 u10 10) u74 74),Z2389,Z2389⟩,⟨Z3339,(R (R (R Z7282 u10 10) u74 74) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z805,(R Z4763 u8 8),Z805,Z805⟩,⟨(R u27 Z1564 27),Z5360,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2627 116),Z6733,(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3620,Z7646,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4028 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1070 85),Z4905,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1939 101),Z5593,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2926 57),Z7006,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z382,Z4312,Z382,Z382⟩,⟨Z1236,Z5074,Z1236,Z1236⟩,⟨(R u108 Z2265 108),Z5814,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3143 121),(R (R Z7186 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z4600,(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R u91 Z1425 91),Z5175,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2437,Z6314,Z2437,Z2437⟩,⟨Z3439,(R Z7403 u104 104),Z3439,Z3439⟩⟩,⟨⟨Z821,(R Z4788 u8 8),Z821,Z821⟩,⟨Z1615,Z5407,Z1615,Z1615⟩,⟨(R u116 Z2686 116),Z6769,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3715,Z7679,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4096,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1127 85),Z4940,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u121 Z2093 121),Z5666,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2945 121),(R (R Z7044 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4400,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5098 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2316 101),(R Z5870 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u94 Z3203 94),(R (R Z7209 u10 10) u74 74),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z752,Z4668,Z752,Z752⟩,⟨(R u85 Z1493 85),Z5213,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z6462 u104 104),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3509,(R (R Z7467 u104 104) u128 128),Z3509,Z3509⟩⟩,⟨⟨Z898,(R Z4811 u8 8),Z898,Z898⟩,⟨Z1712,Z5463,Z1712,Z1712⟩,⟨(R u101 Z2734 101),Z6850,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3778,Z7760,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z185,Z4164,Z185,Z185⟩,⟨Z1173,Z4995,Z1173,Z1173⟩,⟨(R u108 Z2155 108),Z5715,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2977 121),Z7093,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z570,Z4464,Z570,Z570⟩,⟨(R u27 Z1365 27),Z5121,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2367,Z6068,Z2367,Z2367⟩,⟨Z3263,(R (R Z7254 u10 10) u74 74),Z3263,Z3263⟩⟩,⟨⟨Z774,Z4732,Z774,Z774⟩,⟨(R u94 Z1542 94),Z5255,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u116 Z2578 116),(R Z6606 u104 104),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3572,(R Z7531 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u27 Z945 27),(R Z4861 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1812 u103 103),Z5496,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2793,(R (R Z6901 u10 10) u74 74),Z2793,Z2793⟩,⟨Z3858,(R Z7795 u128 128),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3980 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1022 116),(R Z4887 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1860 116),(R Z5568 u56 56),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2858 u103 103),Z6972,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z298 u69 69),Z4264,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1206,(R Z5053 u56 56),Z1206,Z1206⟩,⟨(R u108 Z2253 108),Z5782,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7165,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z645,Z4552,Z645,Z645⟩,⟨(R u27 Z1397 27),(R Z5153 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2414,(R (R (R Z6202 u10 10) u74 74) u104 104),Z2414,Z2414⟩,⟨Z3355,(R (R Z7290 u10 10) u74 74),Z3355,Z3355⟩⟩,⟨⟨Z809,(R Z4767 u8 8),Z809,Z809⟩,⟨(R u91 Z1580 91),Z5370,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2674 116),Z6743,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3639,(R Z7652 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4044 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4910,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u39 (R u37 Z1959 37) 39),Z5618,(R u39 (R u37 Z1959 37) 39),(R u39 (R u37 Z1959 37) 39)⟩,⟨(R u121 Z2932 121),(R Z7013 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z390,Z4336,Z390,Z390⟩,⟨Z1242,Z5079,Z1242,Z1242⟩,⟨(R u108 Z2269 108),Z5841,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3160,(R (R Z7192 u10 10) u74 74),Z3160,Z3160⟩⟩,⟨⟨Z706,Z4616,Z706,Z706⟩,⟨(R u91 Z1429 91),Z5180,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2444,Z6364,Z2444,Z2444⟩,⟨Z3456,Z7447,Z3456,Z3456⟩⟩,⟨⟨Z826,(R Z4797 u8 8),Z826,Z826⟩,⟨(R Z1629 u30 30),Z5415,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u116 Z2690 116),Z6788,(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3721,Z7736,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z139,Z4116,Z139,Z139⟩,⟨(R u85 Z1131 85),Z4964,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u121 Z2106 121),Z5684,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2949 57),(R (R Z7050 u10 10) u74 74),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4416,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5102,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2325,(R (R Z5964 u10 10) u74 74),Z2325,Z2325⟩,⟨Z3219,(R (R Z7228 u10 10) u74 74),Z3219,Z3219⟩⟩,⟨⟨Z758,Z4684,Z758,Z758⟩,⟨(R u94 Z1530 94),Z5221,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2537,(R Z6540 u104 104),Z2537,Z2537⟩,⟨Z3538,(R Z7482 u128 128),Z3538,Z3538⟩⟩,⟨⟨Z920,(R Z4837 u8 8),Z920,Z920⟩,⟨(R (R Z1737 u33 33) u38 38),Z5472,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6855 u128 128),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3786,(R Z7771 u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z190,Z4180,Z190,Z190⟩,⟨(R u85 Z1178 85),Z4999,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2170,Z5735,Z2170,Z2170⟩,⟨(R u121 Z2981 121),Z7116,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4480,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1379 91),Z5125,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2371,Z6082,Z2371,Z2371⟩,⟨Z3270,(R (R Z7260 u10 10) u74 74),Z3270,Z3270⟩⟩,⟨⟨Z780,(R Z4751 u8 8),Z780,Z780⟩,⟨(R u94 Z1546 94),Z5296,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u116 Z2582 116),(R Z6621 u104 104),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3578,(R Z7538 u128 128),Z3578,Z3578⟩⟩,⟨⟨(R u91 Z971 91),(R Z4866 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1817 u103 103),(R Z5504 u56 56),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2800,(R (R Z6907 u10 10) u74 74),Z2800,Z2800⟩,⟨Z3862,(R Z7806 u104 104),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3996 u8 8),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u116 Z1028 116),(R Z4893 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1892 101),Z5575,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u116 Z2898 116),Z6980,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z334,Z4280,Z334,Z334⟩,⟨(R (R Z1227 u8 8) u56 56),Z5060,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2257 108),Z5786,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3106 57),(R (R Z7173 u10 10) u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4568,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1401 27),(R Z5161 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2424,(R (R Z6214 u10 10) u74 74),Z2424,Z2424⟩,⟨Z3375,Z7334,Z3375,Z3375⟩⟩,⟨⟨Z813,(R Z4774 u8 8),Z813,Z813⟩,⟨(R u91 Z1590 91),Z5383,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2678 116),(R (R Z6750 u10 10) u74 74),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3660,Z7658,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4060,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,(R Z4917 u56 56),Z1108,Z1108⟩,⟨(R u39 (R u37 Z1969 37) 39),Z5637,(R u39 (R u37 Z1969 37) 39),(R u39 (R u37 Z1969 37) 39)⟩,⟨(R u121 Z2936 121),Z7024,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z401 u104 104),Z4360,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1246,(R Z5084 u56 56),Z1246,Z1246⟩,⟨(R u108 Z2273 108),(R Z5849 u56 56),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3180 u30 30),(R (R Z7197 u10 10) u74 74),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4636 u56 56),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R Z1468 u21 21) u30 30),(R Z5187 u56 56),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2451,(R Z6372 u104 104),Z2451,Z2451⟩,⟨Z3465,(R Z7452 u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z859 65),(R Z4802 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1644 94),Z5448,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u116 Z2694 116),(R Z6798 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3746,(R Z7742 u104 104),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4132,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u94 Z1136 94),Z4977,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2134,Z5696,Z2134,Z2134⟩,⟨(R u57 Z2953 57),Z7077,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4432,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1329 u30 30),Z5109,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2345,Z5993,Z2345,Z2345⟩,⟨Z3251,(R (R Z7233 u10 10) u74 74),Z3251,Z3251⟩⟩,⟨⟨Z763,Z4700,Z763,Z763⟩,⟨(R u94 Z1534 94),Z5235,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2560,Z6578,Z2560,Z2560⟩,⟨Z3550,Z7506,Z3550,Z3550⟩⟩,⟨⟨Z930,(R Z4846 u8 8),Z930,Z930⟩,⟨Z1759,Z5478,Z1759,Z1759⟩,⟨Z2771,(R (R Z6862 u104 104) u128 128),Z2771,Z2771⟩,⟨Z3813,Z7782,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z247,Z4204,Z247,Z247⟩,⟨Z1184,Z5010,Z1184,Z1184⟩,⟨(R Z2195 u44 44),(R Z5748 u56 56),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7137 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z596,Z4504,Z596,Z596⟩,⟨(R u91 Z1383 91),(R Z5134 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2376,(R Z6138 u104 104),Z2376,Z2376⟩,⟨Z3277,(R (R (R Z7266 u10 10) u74 74) u104 104),Z3277,Z3277⟩⟩,⟨⟨Z789,(R Z4755 u8 8),Z789,Z789⟩,⟨(R u94 Z1550 94),Z5321,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2592,(R (R Z6628 u104 104) u128 128),Z2592,Z2592⟩,⟨Z3593,(R Z7544 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u91 Z980 91),(R Z4873 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1825,Z5508,Z1825,Z1825⟩,⟨Z2804,(R (R Z6914 u10 10) u74 74),Z2804,Z2804⟩,⟨Z3868,(R (R Z7811 u104 104) u128 128),Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31116 ok31116)
