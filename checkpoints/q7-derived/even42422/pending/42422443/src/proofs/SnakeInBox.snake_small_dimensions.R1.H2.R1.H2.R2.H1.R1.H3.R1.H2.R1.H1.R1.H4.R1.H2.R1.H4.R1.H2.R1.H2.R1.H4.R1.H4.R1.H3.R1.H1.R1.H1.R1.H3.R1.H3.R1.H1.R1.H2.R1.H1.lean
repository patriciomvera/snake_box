import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s24926 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391845) (lf 57349) (lf 57349)) (node (lf 125905424130181) (lf 7822176178857304195102) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197744817) (lf 130855037943876) (lf 141300197744817) (lf 141300197744817)) (lf 128108608659625)) (node (node (lf 221195) (lf 1035935126880305176) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 8560181037701221892104) (lf 1417261) (lf 1417261)) (lf 1925315) (lf 16980582645)) (node (node (lf 87971199107208) (lf 1135014320561684532) (lf 87971199107208) (lf 87971199107208)) (node (lf 11363716799950966136868) (lf 8559982882616152113166) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1549304248956272724) (lf 140204578824415)) (node (node (lf 122608365592719) (lf 109962438246440) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221977645) (lf 130856648556636) (lf 35738221977645) (lf 35738221977645)) (lf 6510321697) (lf 3211553))) (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (node (lf 15503532199) (lf 9150539916047970631720) (lf 15503532199) (lf 15503532199)) (node (lf 565315) (lf 130856782774366) (lf 565315) (lf 565315)) (lf 1958123)) (node (node (lf 9961593105864873598986) (lf 1135014318951071772) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1433647) (lf 87970325725196) (lf 1433647) (lf 1433647)) (lf 14966972615) (lf 141303956185273)) (node (node (lf 981886983818403986) (lf 1026927930309902400) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515671) (lf 140747018862606) (lf 1515671) (lf 1515671)) (lf 68725987057749) (lf 8658034785)) (node (node (lf 10625756967207516225564) (lf 1135009370343440442) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100906021045) (lf 122056126218266) (lf 139100906021045) (lf 139100906021045)) (lf 15504007331) (lf 3473717))) (node (node (node (lf 4764852231) (lf 3441023) (lf 4764852231) (lf 4764852231)) (node (lf 89464347826477860678582280) (lf 8265096213702441074752) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 8412670172895966150788) (lf 1144045712696787118)) (node (node (lf 97317584773261) (lf 954870334661230632) (lf 97317584773261) (lf 97317584773261)) (node (lf 16040583343) (lf 6051252709085342334988) (lf 16040583343) (lf 16040583343)) (lf 6241820741) (lf 16846250171)) (node (node (lf 121506840682651) (lf 1117009268907638868) (lf 121506840682651) (lf 121506840682651)) (node (lf 94300641436780481642561560) (lf 127554087092256) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 139103053717661) (lf 1157564759124213952)) (node (node (lf 106113677861009) (lf 900815593186639896) (lf 106113677861009) (lf 106113677861009)) (node (lf 9298010295745849426076) (lf 140748226822176) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 9003056068993060733092) (lf 3522881))) (node (node (node (lf 110511187370119) (lf 125357412974692) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104984289417) (lf 8559928836122088685576) (lf 128104984289417) (lf 128104984289417)) (lf 127556839325892) (lf 2007251)) (node (node (lf 14429659287) (lf 1135014320024813612) (lf 14429659287) (lf 14429659287)) (node (lf 97318524526737) (lf 8560289126291302236172) (lf 97318524526737) (lf 97318524526737)) (lf 122609976533143) (lf 139104664395965)) (node (node (lf 52228882915351) (lf 1144039662764933220) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685107355) (lf 107764756545596) (lf 12685107355) (lf 12685107355)) (lf 123710025162911) (lf 3244301)) (node (node (lf 24741763391523) (lf 8412471988117571960860) (lf 24741763391523) (lf 24741763391523)) (node (lf 12819325087) (lf 120958090969136) (lf 12819325087) (lf 12819325087)) (lf 1071984270166999206) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 1117002669354844190) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197728433) (lf 8781650087062056714310) (lf 141300197728433) (lf 141300197728433)) (lf 136904835899593)) (node (node (lf 1206988891270258698) (lf 878288799225069596) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 33538124849165) (lf 120955406614536) (lf 33538124849165) (lf 33538124849165)) (lf 13758931085) (lf 16980549861)) (node (node (lf 101165808427144) (lf 954870335869190202) (lf 101165808427144) (lf 101165808427144)) (node (lf 134702859460773) (lf 90169483231246) (lf 134702859460773) (lf 134702859460773)) (lf 6376104027) (lf 2105473)) (node (node (lf 8191210140627843104910) (lf 810742500590780460) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723839311917) (lf 1900648) (lf 68723839311917) (lf 68723839311917)) (lf 141302345490653) (lf 3309861))) (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 15503581351) (lf 6862999537914772619308) (lf 15503581351) (lf 15503581351)) (node (lf 1728707) (lf 140753461313646) (lf 1728707) (lf 1728707)) (lf 8523735147)) (node (node (lf 927828394321764486) (lf 878300893987373086) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879702695) (lf 107761535320076) (lf 11879702695) (lf 11879702695)) (lf 14966972559) (lf 140754200363192)) (node (node (lf 33537319477275) (lf 1144021520621748288) (lf 33537319477275) (lf 33537319477275)) (node (lf 104465954029718) (lf 103364428267546) (lf 104465954029718) (lf 104465954029718)) (lf 12839366271999406669852) (lf 141304359002337)) (node (node (lf 106113677910173) (lf 117661167124566) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557138589) (lf 90170691190816) (lf 106115557138589) (lf 106115557138589)) (lf 13134604255219359170596) (lf 3424567))) (node (node (node (lf 13355786375) (lf 107212853870620) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402149) (lf 1117015866312949856) (lf 128104447402149) (lf 128104447402149)) (lf 127008023060679) (lf 1056879)) (node (node (lf 792721505079378060) (lf 1116999921246863400) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 8781505959783715618958) (lf 7305649320498383061004) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 134705007206597) (lf 70926889361469)) (node (node (lf 103914654638221) (lf 1026938375871692886) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622837) (lf 103365099356196) (lf 16711622837) (lf 16711622837)) (lf 9298167940976811278492) (lf 3252619)) (node (node (lf 8264866511433774596240) (lf 900822190256504856) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4362592287) (lf 107763145932836) (lf 4362592287) (lf 4362592287)) (lf 61029942616135) (lf 3227973))) (node (node (node (lf 92919001391241) (lf 139651064135806) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560081976655523119240) (lf 96766150443016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127556839325832) (lf 137455329886418)) (node (node (lf 14429708439) (lf 1026927929101942830) (lf 14429708439) (lf 14429708439)) (node (lf 106114751766697) (lf 140746884644876) (lf 106114751766697) (lf 106114751766697)) (lf 122060220711062) (lf 1139548161054572732)) (node (node (lf 88521357615255) (lf 1135043458626453624) (lf 88521357615255) (lf 88521357615255)) (node (lf 16845856923) (lf 127555966140476) (lf 16845856923) (lf 16845856923)) (lf 8265145767599913156766) (lf 3162383)) (node (node (lf 55528357437477) (lf 6862963500321660567580) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325151) (lf 127555160834096) (lf 17114325151) (lf 17114325151)) (lf 7047274597) (lf 3277145)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 7822257249148155150376) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197695649) (lf 8560289170271767347292) (lf 141300197695649) (lf 141300197695649)) (lf 1117020816129425608)) (node (node (lf 774704907479523460) (lf 878304192388087836) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12684992677) (lf 127552476479496) (lf 12684992677) (lf 12684992677)) (lf 778319) (lf 16443547829)) (node (node (lf 85232590831888008332066826) (lf 1116999922454822970) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 134152768102564) (lf 108861181181966) (lf 134152768102564) (lf 134152768102564)) (lf 14832853203) (lf 70927023808609)) (node (node (lf 18144022470681) (lf 1135001673762045996) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570810909) (lf 8117288053041151606810) (lf 68723570810909) (lf 68723570810909)) (lf 123709958095008) (lf 3457321))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 954873083842953262) (lf 22542605918217) (lf 22542605918217)) (lf 1459212463387459588) (lf 8523735087)) (node (node (lf 79724190736521) (lf 1116999920575774750) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524477583) (lf 127552744914956) (lf 97318524477583) (lf 97318524477583)) (lf 5839167571) (lf 8523833403)) (node (node (lf 51131384569883) (lf 125357748936804) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825639449) (lf 127553684439066) (lf 3825639449) (lf 3825639449)) (lf 123709890977949) (lf 141304358772929)) (node (node (lf 106113677910161) (lf 136352864796792) (lf 106113677910161) (lf 106113677910161)) (node (lf 139101174472861) (lf 103364830920736) (lf 139101174472861) (lf 139101174472861)) (lf 125909316706469) (lf 3359035))) (node (node (node (lf 13355901063) (lf 107214061830190) (lf 13355901063) (lf 13355901063)) (node (lf 101716705222821) (lf 8265105231896812109908) (lf 101716705222821) (lf 101716705222821)) (lf 7896134315035445444742) (lf 860209)) (node (node (lf 14161240211) (lf 878300894926897196) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622121) (lf 8117414146134136815628) (lf 35737416622121) (lf 35737416622121)) (lf 134154714497220) (lf 14020102025499227422780)) (node (node (lf 990879889489084556) (lf 1144031966183538774) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12416524441) (lf 127554355527716) (lf 12416524441) (lf 12416524441)) (lf 69825498701911) (lf 3178761)) (node (node (lf 8265006124671490523280) (lf 1135017067461705752) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 4228243487) (lf 8781650068370359042084) (lf 4228243487) (lf 4228243487)) (lf 131407277777123) (lf 3211591))) (node (node (node (lf 6198790635083801870468) (lf 878307490654584856) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745468579) (lf 1114120) (lf 11745468579) (lf 11745468579)) (lf 1695949) (lf 8121131093)) (node (node (lf 1677910025) (lf 878307492533633076) (lf 1677910025) (lf 1677910025)) (node (lf 7084346957107568115856) (lf 96766553096206) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5839167513) (lf 14093889002893577273406)) (node (node (lf 88521357582479) (lf 1008889889079164952) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026797) (lf 122058944790596) (lf 35738222026797) (lf 35738222026797)) (lf 6510338141) (lf 3326223)) (node (node (lf 99517145063587) (lf 900818891990007836) (lf 99517145063587) (lf 99517145063587)) (node (lf 96718788228421268288241712) (lf 8560181066288524214332) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7047274537) (lf 3342685)))) (node (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 1035937876733116456) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595545760) (lf 8781695135152958406748) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1117020815994978472)) (node (node (lf 918828892453707908) (lf 963877533110681628) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318390243469) (lf 6051171644292049518604) (lf 97318390243469) (lf 97318390243469)) (lf 7449731143) (lf 13872528070710125199416)) (node (node (lf 120409073901723) (lf 109964250579008) (lf 120409073901723) (lf 120409073901723)) (node (lf 516135) (lf 122055320911886) (lf 516135) (lf 516135)) (lf 16846151899) (lf 70926889590881)) (node (node (lf 53330676293663) (lf 864793392700719162) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557187741) (lf 8191237158922709663770) (lf 106115557187741) (lf 106115557187741)) (lf 6913040483) (lf 3506479))) (node (node (node (lf 882795696314450053) (lf 3539325) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 57727112224777) (lf 1008916280176803898) (lf 57727112224777) (lf 57727112224777)) (lf 8412670172896167502018) (lf 140203773255855)) (node (node (lf 97316511015049) (lf 878300894658461736) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403519221903) (lf 6051225687487578062860) (lf 131403519221903) (lf 131403519221903)) (lf 14430134419) (lf 16980598971)) (node (node (lf 51131384569869) (lf 139651400097918) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120705081) (lf 103364830920736) (lf 8120705081) (lf 8120705081)) (lf 123709890928845) (lf 141303956119745)) (node (node (lf 123705863938201) (lf 1135030261064368224) (lf 123705863938201) (lf 123705863938201)) (node (lf 7084401006900703232156) (lf 120957017227296) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 134705543946405) (lf 3350935))) (node (node (node (lf 1188972292462395396) (lf 13423370384) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 128105521160357) (lf 76974940848136) (lf 128105521160357) (lf 128105521160357)) (lf 128106595147973) (lf 1007715)) (node (node (lf 5838725143) (lf 954870334929666092) (lf 5838725143) (lf 5838725143)) (node (lf 4362477613) (lf 8560181039900245147660) (lf 4362477613) (lf 4362477613)) (lf 6376054855) (lf 139105067049149)) (node (node (lf 1302559) (lf 1144037463741677664) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 107763951239216) (lf 1531963) (lf 1531963)) (lf 105785658228184424664186958) (lf 3293449)) (node (node (lf 15235063971) (lf 9150539907251877609496) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 103365904662576) (lf 12953575599) (lf 12953575599)) (lf 131407143526599) (lf 3162443))) (node (node (node (lf 7379454317793767399558) (lf 1008889885857349643) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128654538801314) (lf 90169080578056) (lf 128654538801314) (lf 128654538801314)) (lf 1695939) (lf 8389566517)) (node (node (lf 10330428900450345598984) (lf 1008913530995081268) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 864788446912512144) (lf 120955809267726) (lf 864788446912512144) (lf 864788446912512144)) (lf 8120967253) (lf 141304358985919)) (node (node (lf 87421577519247) (lf 1116978479159509020) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064504349) (lf 1622086) (lf 33539064504349) (lf 33539064504349)) (lf 6510338081) (lf 3490077)) (node (node (lf 95119098552453) (lf 1135017067730141212) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788228420168508112928) (lf 120959433146436) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 66527500738601) (lf 3277151))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 8264898036627138740254) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744801) (lf 140750642741316) (lf 141300197744801) (lf 141300197744801)) (lf 136904835915977)) (node (node (lf 1155085) (lf 1116999920173121560) (lf 1155085) (lf 1155085)) (node (lf 33538393350181) (lf 108860778528776) (lf 33538393350181) (lf 33538393350181)) (lf 1925339) (lf 16712114405)) (node (node (lf 101165808427158) (lf 1144021519816441908) (lf 101165808427158) (lf 101165808427158)) (node (lf 1387172460931514421) (lf 84671925010446) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 1549291054145634328) (lf 1153061709118554302)) (node (node (lf 7010483411371519295630) (lf 954855489643642920) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738221977629) (lf 127558247841886) (lf 35738221977629) (lf 35738221977629)) (lf 70925010313249) (lf 3244321))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 11745419427) (lf 8265105207707556298792) (lf 11745419427) (lf 11745419427)) (node (lf 581699) (lf 140752387571806) (lf 581699) (lf 581699)) (lf 1925347)) (node (node (lf 87420906365063) (lf 1144021518205829148) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026184060943) (lf 90169349013516) (lf 61026184060943) (lf 61026184060943)) (lf 16040714439) (lf 1153058410180968632)) (node (node (lf 981886983952621714) (lf 1035935129564659776) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564839) (lf 87971265249306) (lf 1564839) (lf 1564839)) (lf 53332555767837) (lf 8658034753)) (node (node (lf 10625756967207516209176) (lf 109964048859200) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100906021037) (lf 127553684439066) (lf 139100906021037) (lf 139100906021037)) (lf 8634112179769926238370) (lf 3506485))) (node (node (node (lf 9597689991) (lf 3473791) (lf 9597689991) (lf 9597689991)) (node (lf 89464347826477860678565896) (lf 1008923977697722454) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1630279) (lf 1144045712428351662)) (node (node (lf 97317584773257) (lf 963877533915988008) (lf 97317584773257) (lf 97317584773257)) (node (lf 16040452239) (lf 6936696424625011425292) (lf 16040452239) (lf 16040452239)) (lf 7852433477) (lf 16846119099)) (node (node (lf 103914386186381) (lf 1135023667417153620) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526453) (lf 1310752) (lf 12953526453) (lf 12953526453)) (lf 9298167940976811344076) (lf 1157564758855778496)) (node (node (lf 123705863905425) (lf 8264925054926368129048) (lf 123705863905425) (lf 123705863905425)) (node (lf 9298023808193998979228) (lf 7305703376888051138596) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1099004218327990436) (lf 3547567))) (node (node (node (lf 92918464454789) (lf 126456924602470) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521160329) (lf 78074452492296) (lf 128105521160329) (lf 128105521160329)) (lf 110514207752328) (lf 2056419)) (node (node (lf 10671546515) (lf 878300895061114926) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783081) (lf 122055186694156) (lf 106114751783081) (lf 106114751783081)) (lf 122060220809414) (lf 1153060609606975708)) (node (node (lf 52228882915343) (lf 1117019164512288870) (lf 52228882915343) (lf 52228882915343)) (node (lf 16845873339) (lf 108864268189756) (lf 16845873339) (lf 16845873339)) (lf 140202833862815) (lf 3260685)) (node (node (lf 29140078338083) (lf 8486258964412544385052) (lf 29140078338083) (lf 29140078338083)) (node (lf 17114325179) (lf 8781641067768174051376) (lf 17114325179) (lf 17114325179)) (lf 1044962122311188646) (lf 3342673)))) (node (node (node (node (lf 1106053) (lf 3424615) (lf 1106053) (lf 1106053)) (node (lf 6641602578041397330052) (lf 9150539910550412492830) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197728417) (lf 127556637229126) (lf 141300197728417) (lf 141300197728417)) (lf 136904835899561)) (node (node (lf 9887652997285959254020) (lf 878294296783290396) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879686309) (lf 8781641045777941495816) (lf 11879686309) (lf 11879686309)) (lf 14832738445) (lf 16980549845)) (node (node (lf 17044376608787) (lf 963877535123947578) (lf 17044376608787) (lf 17044376608787)) (node (lf 103366442524836) (lf 96766553096206) (lf 103366442524836) (lf 103366442524836)) (lf 6241869851) (lf 70927023841401)) (node (node (lf 8191210140627843072142) (lf 954857688666898476) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723839311901) (lf 1949806) (lf 68723839311901) (lf 68723839311901)) (lf 123710025212065) (lf 3375401))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 15503515783) (lf 7084360466799689891884) (lf 15503515783) (lf 15503515783)) (lf 1859779) (lf 7449960495)) (node (node (lf 927837190414786694) (lf 878307491057238046) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12819243183) (lf 108861046964236) (lf 12819243183) (lf 12819243183)) (lf 16040714383) (lf 2056315)) (node (node (lf 51129505521691) (lf 116561655914580) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515577) (lf 107762474844186) (lf 1515577) (lf 1515577)) (lf 12839492374438441861148) (lf 141304359002305)) (node (node (lf 123705863954589) (lf 123158725263456) (lf 123705863954589) (lf 123705863954589)) (node (lf 139101174472885) (lf 7305703374689027883040) (lf 139101174472885) (lf 139101174472885)) (lf 107598678058756990325784612) (lf 3473719))) (node (node (node (lf 10134610055) (lf 107212988088350) (lf 10134610055) (lf 10134610055)) (node (lf 97318121824393) (lf 1035953272043389028) (lf 97318121824393) (lf 97318121824393)) (lf 127007083520135) (lf 8657952817)) (node (node (lf 792721505079378056) (lf 1135014319756378152) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1450033) (lf 90169349013516) (lf 1450033) (lf 1450033)) (lf 1098999269653364932) (lf 14020102025499227619420)) (node (node (lf 121506840682637) (lf 1035945575126450262) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526441) (lf 107763145932836) (lf 12953526441) (lf 12953526441)) (lf 9298154428528259072156) (lf 3326211)) (node (node (lf 8265006124671624773784) (lf 963880281621315608) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523358271) (lf 108862657576996) (lf 8523358271) (lf 8523358271)) (lf 57731273252903) (lf 3260741))) (node (node (node (lf 110511187435657) (lf 878287699444989976) (lf 110511187435657) (lf 110511187435657)) (node (lf 8560118005452542083208) (lf 107761266884616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127556839309448) (lf 2007157)) (node (node (lf 14429642887) (lf 1116999921649516590) (lf 14429642887) (lf 14429642887)) (node (lf 97318390276241) (lf 84671925010446) (lf 97318390276241) (lf 97318390276241)) (lf 999917328870719638) (lf 1153060609204125884)) (node (node (lf 88521357615247) (lf 1144050657881211000) (lf 88521357615247) (lf 88521357615247)) (node (lf 1126004373065261210) (lf 1540156) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 9371954918371161129118) (lf 3211535)) (node (node (lf 55528894308389) (lf 7084324429206577840156) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581121) (lf 8781695110963702595632) (lf 1581121) (lf 1581121)) (lf 66527500755045) (lf 3178845)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 900825489865179176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197630113) (lf 122060555403356) (lf 141300197630113) (lf 141300197630113)) (lf 1117020816129425576)) (node (node (lf 918820095555379332) (lf 878307490923020316) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11611185293) (lf 130851011411976) (lf 11611185293) (lf 11611185293)) (lf 909391) (lf 16443416757)) (node (node (lf 85232590957989897477251082) (lf 1135014320964337722) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 134153036538020) (lf 8560280120191559106574) (lf 134153036538020) (lf 134153036538020)) (lf 16846135515) (lf 8658083937)) (node (node (lf 35736342749213) (lf 837768496401563700) (lf 35736342749213) (lf 35736342749213)) (node (lf 95507501207548606221221916) (lf 90170288537626) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1153045214564941984) (lf 3359023))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 963880283097710638) (lf 26940786663433) (lf 26940786663433)) (lf 1459221259480481796) (lf 69826438291503)) (node (node (lf 88520417992845) (lf 1135014319085289502) (lf 88520417992845) (lf 88520417992845)) (node (lf 131403519221927) (lf 1146892) (lf 131403519221927) (lf 131403519221927)) (lf 14430150867) (lf 17114833147)) (node (node (lf 33537319477261) (lf 126457260564582) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120639541) (lf 1261594) (lf 8120639541) (lf 8120639541)) (lf 139103053766869) (lf 141304224751841)) (node (node (lf 123705863954577) (lf 138551888052348) (lf 123705863954577) (lf 123705863954577)) (node (lf 139100905971885) (lf 107762877497376) (lf 139100905971885) (lf 139100905971885)) (lf 134705812644037) (lf 3506491))) (node (node (node (lf 13356032135) (lf 107214464483380) (lf 13356032135) (lf 13356032135)) (node (lf 97318121808009) (lf 9150548947436481200212) (lf 97318121808009) (lf 97318121808009)) (lf 8486430125394151096454) (lf 1056817)) (node (node (lf 115459056910483) (lf 878304193461829676) (lf 115459056910483) (lf 115459056910483)) (node (lf 3288719401) (lf 103363488743436) (lf 3288719401) (lf 3288719401)) (lf 1098999269653364932) (lf 14020102025498824769596)) (node (node (lf 990895282853224602) (lf 1026943873429831776) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16711622825) (lf 1343524) (lf 16711622825) (lf 16711622825)) (lf 53332690001951) (lf 3211529)) (node (node (lf 6644080675) (lf 1144024266716463128) (lf 6644080675) (lf 6644080675)) (node (lf 8523341871) (lf 127554355527716) (lf 8523341871) (lf 8523341871)) (lf 128108608643271) (lf 3227975))) (node (node (node (lf 7379382255801213173892) (lf 109964250251288) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12550791341) (lf 130851011411976) (lf 12550791341) (lf 12550791341)) (lf 1679555) (lf 8121131061)) (node (node (lf 31338296188937) (lf 109964250480692) (lf 31338296188937) (lf 31338296188937)) (node (lf 864788446912544936) (lf 103363622961166) (lf 864788446912544936) (lf 864788446912544936)) (lf 8120967255) (lf 14093889002892771967038)) (node (node (lf 105014166282383) (lf 774704907478728732) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738222026781) (lf 1605700) (lf 35738222026781) (lf 35738222026781)) (lf 6510338141) (lf 3490073)) (node (node (lf 125905424130211) (lf 7084387479601361141788) (lf 125905424130211) (lf 125905424130211)) (node (lf 96718788228421268288241696) (lf 8560280145480326545468) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 66527500754985) (lf 3162463)))) (node (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 6912548903) (lf 1117002670025932840) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595480224) (lf 130856648556636) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1925227)) (node (node (lf 1171471) (lf 1008913529384468508) (lf 1171471) (lf 1171471)) (node (lf 103915728511117) (lf 78074720927756) (lf 103915728511117) (lf 103915728511117)) (lf 5302181903) (lf 141303956283625)) (node (node (lf 837756402579759250) (lf 954870336271843392) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1396149973103722518) (lf 8781650056275731136526) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 14967070875) (lf 70926889590849)) (node (node (lf 53328528777241) (lf 954865385248292922) (lf 53328528777241) (lf 53328528777241)) (node (lf 139101174472891) (lf 107762474844186) (lf 139101174472891) (lf 139101174472891)) (lf 7181492323) (lf 3375413))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 89464347826477860678582308) (lf 9150539925943575281722) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7822338331541218279556) (lf 1144045712696983758)) (node (node (lf 97317584773263) (lf 878304193193394216) (lf 97317584773263) (lf 97317584773263)) (node (lf 11745419407) (lf 6936669403027247153164) (lf 11745419407) (lf 11745419407)) (lf 8043744303020015894674) (lf 17114816747)) (node (node (lf 10478164998020239958042) (lf 963886881576763476) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 3825541145) (lf 107762877497376) (lf 3825541145) (lf 3825541145)) (lf 139103322218709) (lf 1157564759124410592)) (node (node (lf 106113677893777) (lf 1135043455203901560) (lf 106113677893777) (lf 106113677893777)) (node (lf 9298023808194401697964) (lf 122056528871456) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1099005867797004484) (lf 3375425))) (node (node (node (lf 1188972293469052934) (lf 116561319952468) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 128104447385737) (lf 5903588682303826657288) (lf 128104447385737) (lf 128104447385737)) (lf 110514274869385) (lf 1666398940121808978)) (node (node (lf 10268893331) (lf 1008913530458210348) (lf 10268893331) (lf 10268893331)) (node (lf 4362477609) (lf 108861046964236) (lf 4362477609) (lf 4362477609)) (lf 5839052823) (lf 141304224719069)) (node (node (lf 18144022454287) (lf 1035953271707844708) (lf 18144022454287) (lf 18144022454287)) (node (lf 1414197357364871227) (lf 120958090969136) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 105784551419033653416149022) (lf 3326217)) (node (node (lf 1368227) (lf 8265105198911463276568) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 107763951239216) (lf 12953575583) (lf 12953575583)) (lf 131407143526567) (lf 3195211))) (node (node (node (lf 7379454317793767399556) (lf 1008889885857701912) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128655344124076) (lf 8191147077034557440008) (lf 128655344124076) (lf 128655344124076)) (lf 1794255) (lf 7852564565)) (node (node (lf 88520954929289) (lf 1026927929504596020) (lf 88520954929289) (lf 88520954929289)) (node (lf 864788446778294416) (lf 122055320911886) (lf 864788446778294416) (lf 864788446778294416)) (lf 6510256153) (lf 141304358887647)) (node (node (lf 105014032031887) (lf 1134992877669023772) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860085) (lf 130855172161606) (lf 68723570860085) (lf 68723570860085)) (lf 794717) (lf 3440927)) (node (node (lf 125905692598437) (lf 8486529180390187106332) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691421873) (lf 122058944790596) (lf 106115691421873) (lf 106115691421873)) (lf 8121032745) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3539301) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 963880282023968798) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197728441) (lf 120959567364166) (lf 141300197728441) (lf 141300197728441)) (lf 136904835915945)) (node (node (lf 1206980094170578948) (lf 1135014318682636312) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26941055082509) (lf 8191345235418162102280) (lf 26941055082509) (lf 26941055082509)) (lf 1053962173398220994) (lf 16712114389)) (node (node (lf 101165338640520) (lf 878307492936286266) (lf 101165338640520) (lf 101165338640520)) (node (lf 1387172460663054372) (lf 87970459942926) (lf 1387172460663054372) (lf 1387172460663054372)) (lf 1549304248956272664) (lf 1153061709118423230)) (node (node (lf 8191075032088930599054) (lf 1035920282936459304) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723839311925) (lf 1818718) (lf 68723839311925) (lf 68723839311925)) (lf 1056865) (lf 3277089))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 9150548923247225389096) (lf 15503515811) (lf 15503515811)) (node (lf 1614019) (lf 130857453863016) (lf 1614019) (lf 1614019)) (lf 2056427)) (node (node (lf 96217938927759) (lf 878294296917508126) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026049777679) (lf 96766418878476) (lf 61026049777679) (lf 61026049777679)) (lf 13893165199) (lf 140754200461496)) (node (node (lf 1286173) (lf 1116999922857476160) (lf 1286173) (lf 1286173)) (node (lf 1564823) (lf 90170288537626) (lf 1564823) (lf 1564823)) (lf 68725987057693) (lf 8657838145)) (node (node (lf 88521357631641) (lf 1135012668878323776) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100906021021) (lf 130852219371546) (lf 139100906021021) (lf 139100906021021)) (lf 1876069) (lf 3522869))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824421) (lf 1026938376207237206) (lf 97318121824421) (lf 97318121824421)) (lf 12027664488512300269574) (lf 9372022478413690945710)) (node (node (lf 720655664502898824) (lf 1026927928699289640) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 131403384938639) (lf 8117288045344570212364) (lf 131403384938639) (lf 131403384938639)) (lf 64327672045637) (lf 9372081034554964132026)) (node (node (lf 121506572230797) (lf 1144030866671910996) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416622761) (lf 130852622024736) (lf 12416622761) (lf 12416622761)) (lf 8265136760400524181660) (lf 1157563659344150720)) (node (node (lf 123708011454617) (lf 900818891721572376) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592315) (lf 96768029491236) (lf 4362592315) (lf 4362592315)) (lf 1099005867796758692) (lf 3178821))) (node (node (node (lf 110510650499205) (lf 136352529252472) (lf 110510650499205) (lf 110510650499205)) (node (lf 6789194545579406164104) (lf 84671522357256) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1044945627757707400) (lf 2056403)) (node (node (lf 14429642899) (lf 109964250431534) (lf 14429642899) (lf 14429642899)) (node (lf 97318524493969) (lf 127552744914956) (lf 97318524493969) (lf 97318524493969)) (lf 122060220809366) (lf 1153060609606975676)) (node (node (lf 52231030431771) (lf 1135033563021803622) (lf 52231030431771) (lf 52231030431771)) (node (lf 138001394393243) (lf 120958896275516) (lf 138001394393243) (lf 138001394393243)) (lf 140202699579551) (lf 3293453)) (node (node (lf 55528357404707) (lf 9150341751067296202780) (lf 55528357404707) (lf 55528357404707)) (node (lf 12819226783) (lf 122057602613296) (lf 12819226783) (lf 12819226783)) (lf 1071983720075411622) (lf 3211609)))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855906) (lf 8412724190796216795166) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115288670369) (lf 130855172161606) (lf 106115288670369) (lf 106115288670369)) (lf 128108474212521)) (node (node (lf 95117487743109) (lf 878297595318222876) (lf 95117487743109) (lf 95117487743109)) (node (lf 12685025453) (lf 8560289124092278980616) (lf 12685025453) (lf 12685025453)) (lf 1695823) (lf 16980549813)) (node (node (lf 32437673631771) (lf 1008913531397734458) (lf 32437673631771) (lf 32437673631771)) (node (lf 1098981675520925860) (lf 8560136005003482988558) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 6376087579) (lf 8658083965)) (node (node (lf 8191210140077751713934) (lf 1008900884195442732) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 33538661785629) (lf 2097280) (lf 33538661785629) (lf 33538661785629)) (lf 141302345490593) (lf 3408169))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 7084387488397454164012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1613893) (lf 8523735143)) (node (node (lf 927837191354318991) (lf 109964250300446) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879702671) (lf 120955675049996) (lf 11879702671) (lf 11879702671)) (lf 794703) (lf 8523849851)) (node (node (lf 33537051025421) (lf 117661167542358) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543157) (lf 108861986488346) (lf 4362543157) (lf 4362543157)) (lf 12839492374438441811996) (lf 141304358969569)) (node (node (lf 106113677910169) (lf 125357748519012) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557073053) (lf 8191147090228696973344) (lf 106115557073053) (lf 106115557073053)) (lf 128108474425541) (lf 3522871))) (node (node (node (lf 11208351879) (lf 107213659177000) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289447) (lf 1117018065336205412) (lf 128104984289447) (lf 128104984289447)) (lf 127008023044231) (lf 909361)) (node (node (lf 792721505079361672) (lf 1144021519011135528) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 26941189365801) (lf 8117360102938608271372) (lf 26941189365801) (lf 26941189365801)) (lf 120960574963908) (lf 14020102025499227619388)) (node (node (lf 121508719763613) (lf 1117010368419266646) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953526425) (lf 108862657576996) (lf 12953526425) (lf 12953526425)) (lf 9298167940976408625308) (lf 3514795)) (node (node (lf 8265006124671624773776) (lf 1008916277895102488) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4228341791) (lf 120957285662756) (lf 4228341791) (lf 4228341791)) (lf 13208364209916567371846) (lf 3342661))) (node (node (node (lf 110512261177481) (lf 878294296514854936) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560118009301034123400) (lf 122054918258696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 745551) (lf 8389599349)) (node (node (lf 7895918115861830975622) (lf 1135014320159031342) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751766673) (lf 87970459942926) (lf 106114751766673) (lf 106114751766673)) (lf 6510272597) (lf 2089087)) (node (node (lf 105014166282395) (lf 1144052856904466556) (lf 105014166282395) (lf 105014166282395)) (node (lf 1548349) (lf 108864805060676) (lf 1548349) (lf 1548349)) (lf 9371950412022486253726) (lf 3244303)) (node (node (lf 55528894341157) (lf 6862999529118679597084) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738221944865) (lf 130853695766576) (lf 35738221944865) (lf 35738221944865)) (lf 57731273498665) (lf 3195229)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 963880282695057448) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7121298999747529801888) (lf 9445732885811436437596) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1049465172316979368)) (node (node (lf 918828891648401540) (lf 109964250284060) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12684992653) (lf 140746616209416) (lf 12684992653) (lf 12684992653)) (lf 647183) (lf 9298276040562678857908)) (node (node (lf 102815008792731) (lf 1144021520219095098) (lf 102815008792731) (lf 102815008792731)) (node (lf 516153) (lf 120955809267726) (lf 516153) (lf 516153)) (lf 14832853147) (lf 8658083905)) (node (node (lf 53328528793629) (lf 864790094165835828) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557187765) (lf 96767358402586) (lf 106115557187765) (lf 106115557187765)) (lf 140752589668512) (lf 3440943))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 1117002670428586030) (lf 26940786647049) (lf 26940786647049)) (lf 125908377215173) (lf 140203773485231)) (node (node (lf 97316511015053) (lf 1144021518340046878) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015240155279) (lf 130851279847436) (lf 105015240155279) (lf 105015240155279)) (lf 14698586323) (lf 16980599019)) (node (node (lf 51129505521677) (lf 136352865214584) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543145) (lf 130852219371546) (lf 4362543145) (lf 4362543145)) (lf 121510733455517) (lf 141304224751809)) (node (node (lf 123708011454623) (lf 1008922874427998292) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100905971869) (lf 8560181050895361425440) (lf 139100905971869) (lf 139100905971869)) (lf 134705812644005) (lf 3522875))) (node (node (node (lf 1122313) (lf 107214867136570) (lf 1122313) (lf 1122313)) (node (lf 128104984289445) (lf 9150593983432754987092) (lf 128104984289445) (lf 128104984289445)) (lf 8486466154191170060422) (lf 1657395038999347248)) (node (node (lf 2080579607) (lf 878307491996762156) (lf 2080579607) (lf 2080579607)) (node (lf 4362477615) (lf 107761535320076) (lf 4362477615) (lf 4362477615)) (lf 134155184283844) (lf 141304224768221)) (node (node (lf 990895282651873420) (lf 1117015865977405536) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16711622809) (lf 130852890460196) (lf 16711622809) (lf 16711622809)) (lf 69825498701855) (lf 3227913)) (node (node (lf 11208532131) (lf 7896161310237346398232) (lf 11208532131) (lf 11208532131)) (node (lf 8523341855) (lf 130852890460196) (lf 8523341855) (lf 8523341855)) (lf 131407277777095) (lf 3260743))) (node (node (node (lf 7379454313395251101828) (lf 954870333587488792) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12550774947) (lf 6493947543058389352456) (lf 12550774947) (lf 12550774947)) (lf 1794253) (lf 8389566565)) (node (node (lf 2214797321) (lf 954870335466537012) (lf 2214797321) (lf 2214797321)) (node (lf 797232803100295312) (lf 107761669537806) (lf 797232803100295312) (lf 797232803100295312)) (lf 6510272537) (lf 141304358985967)) (node (node (lf 122606352326799) (lf 954848892573876252) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311931) (lf 130855037943876) (lf 68723839311931) (lf 68723839311931)) (lf 53332690051105) (lf 3162395)) (node (node (lf 125906229436579) (lf 900825489059872796) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228421268288176160) (lf 127555966140476) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 8121032805) (lf 3211615)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 6912598055) (lf 7896161319033439420456) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933327044768) (lf 140752253354076) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16040943843)) (node (node (lf 9961593097067773902854) (lf 1026927927893983260) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 103915460010125) (lf 8781289767206029213708) (lf 103915460010125) (lf 103915460010125)) (lf 6375989263) (lf 141303956283577)) (node (node (lf 981871590655615122) (lf 963877535526600768) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564857) (lf 127552879132686) (lf 1564857) (lf 1564857)) (lf 16846119067) (lf 8658067553)) (node (node (lf 53330676293657) (lf 1008908580776837178) (lf 53330676293657) (lf 53330676293657)) (node (lf 103916399665325) (lf 108861986488346) (lf 103916399665325) (lf 103916399665325)) (lf 15504023779) (lf 3391797))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 89464347790445215167578120) (lf 1026930679088971840) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 8412634141899923931268) (lf 1144045712696983726)) (node (node (lf 88520417976457) (lf 878307491728326696) (lf 88520417976457) (lf 88520417976457)) (node (lf 16040452263) (lf 8117261023746805940236) (lf 16040452263) (lf 16040452263)) (lf 1744981) (lf 17114816731)) (node (node (lf 88521223397517) (lf 1008922877850550356) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120639529) (lf 120957017227296) (lf 8120639529) (lf 8120639529)) (lf 123709890928797) (lf 1157564759124410560)) (node (node (lf 123705863938193) (lf 900805697581842456) (lf 123705863938193) (lf 123705863938193)) (node (lf 9298023808194401697948) (lf 127554087092256) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1099005867797004452) (lf 3408193))) (node (node (node (lf 1188972293469052932) (lf 117660831580246) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 101716705222793) (lf 76974940848136) (lf 101716705222793) (lf 101716705222793)) (lf 128106595147913) (lf 2056437)) (node (node (lf 10671562903) (lf 1026927928967725100) (lf 10671562903) (lf 10671562903)) (node (lf 97318524526761) (lf 120955675049996) (lf 97318524526761) (lf 97318524526761)) (lf 122609976631495) (lf 141304224719037)) (node (node (lf 52229017165851) (lf 1117018065000661092) (lf 52229017165851) (lf 52229017165851)) (node (lf 11585104751533025091610) (lf 1441840) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 105785658228184424664121374) (lf 3178765)) (node (node (lf 1859747) (lf 9150548914451132366872) (lf 1859747) (lf 1859747)) (node (lf 17114341567) (lf 8117459201921619902512) (lf 17114341567) (lf 17114341567)) (lf 131407143297191) (lf 3178833))) (node (node (node (lf 106507) (lf 1008913529116033048) (lf 106507) (lf 106507)) (node (lf 128655344107682) (lf 96766150443016) (lf 128655344107682) (lf 128655344107682)) (lf 1925327) (lf 7852564533)) (node (node (lf 101715631349897) (lf 1035935128759353396) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 1163278) (lf 1482805) (lf 1482805)) (lf 8120868889) (lf 141304358887615)) (node (node (lf 122606218076303) (lf 1008893187614048286) (lf 122606218076303) (lf 122606218076303)) (node (lf 33539064438813) (lf 127558113624156) (lf 33539064438813) (lf 33539064438813)) (lf 6510321697) (lf 3490079)) (node (node (lf 99517145063557) (lf 9150611967044938924060) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115691421857) (lf 8781650085962545086532) (lf 106115691421857) (lf 106115691421857)) (lf 136904835916005) (lf 3342687))))) (node (node (node (node (node (lf 155655) (lf 3359079) (lf 155655) (lf 155655)) (node (lf 125905692565637) (lf 1008916278297755678) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115557105825) (lf 122059079008326) (lf 106115557105825) (lf 106115557105825)) (lf 128108608430249)) (node (node (lf 1206988890263601156) (lf 1144021517937393688) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 33538393350157) (lf 8560280116893024223240) (lf 33538393350157) (lf 33538393350157)) (lf 14832738501) (lf 16712114357)) (node (node (lf 828750302635278472) (lf 109964250529850) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103916265447589) (lf 6493992582353198022670) (lf 103916265447589) (lf 103916265447589)) (lf 1549304248956256280) (lf 1148555359906676926)) (node (node (lf 8191210140627843104918) (lf 1116985076229275688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738221912093) (lf 130856782774366) (lf 35738221912093) (lf 35738221912093)) (lf 794657) (lf 3326241))) (node (node (node (lf 2483134469) (lf 3473785) (lf 2483134469) (lf 2483134469)) (node (lf 11745419399) (lf 9150593959243499175976) (lf 11745419399) (lf 11745419399)) (node (lf 1630403) (lf 140753058660456) (lf 1630403) (lf 1630403)) (lf 1957999)) (node (node (lf 783713206245908614) (lf 878296495940796446) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11142328850567662002214) (lf 103363488743436) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 16040845519) (lf 136905574121656)) (node (node (lf 18143888236557) (lf 1135014321366990912) (lf 18143888236557) (lf 18143888236557)) (node (lf 1368215) (lf 96767358402586) (lf 1368215) (lf 1368215)) (lf 68725718556701) (lf 141304359002361)) (node (node (lf 88521357631633) (lf 116561655496788) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115557138605) (lf 140747824168986) (lf 106115557138605) (lf 106115557138605)) (lf 57731139018789) (lf 3359031))) (node (node (node (lf 11208302727) (lf 107212585435160) (lf 11208302727) (lf 11208302727)) (node (lf 92919941079177) (lf 1117010368754810966) (lf 92919941079177) (lf 92919941079177)) (lf 12027736546106338197510) (lf 909417)) (node (node (lf 792713258540826760) (lf 1035935127954047016) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 131404458745999) (lf 87970325725196) (lf 131404458745999) (lf 131404458745999)) (lf 121510330785989) (lf 2072701)) (node (node (lf 121508719730843) (lf 1008923977362178134) (lf 121508719730843) (lf 121508719730843)) (node (lf 12416622745) (lf 96768029491236) (lf 12416622745) (lf 12416622745)) (lf 9298167940976811344028) (lf 3162371)) (node (node (lf 123708011454609) (lf 9150395792063801491480) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592303) (lf 103365099356196) (lf 4362592303) (lf 4362592303)) (lf 1892455) (lf 3195205))) (node (node (node (lf 110511187370117) (lf 138551552508028) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560118009301034123428) (lf 90169080578056) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1044945627757707400) (lf 1859795)) (node (node (lf 10671546503) (lf 954870335063883822) (lf 10671546503) (lf 10671546503)) (node (lf 106114751783057) (lf 130851279847436) (lf 106114751783057) (lf 106114751783057)) (lf 118211594469526) (lf 1153060609606779068)) (node (node (lf 86441664369572614550798358) (lf 1144040762276560998) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325083) (lf 122058407919676) (lf 12819325083) (lf 12819325083)) (lf 9371954918371161194702) (lf 3326221)) (node (node (lf 29140078370853) (lf 6641602571436743295004) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 8781650074967428808752) (lf 17114325167) (lf 17114325167)) (lf 1908841) (lf 3227993)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 7084333443002902364200) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197695665) (lf 140750776959046) (lf 141300197695665) (lf 141300197695665)) (lf 136904835670185)) (node (node (lf 95118293082253) (lf 878300893853155356) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686285) (lf 122054918258696) (lf 11879686285) (lf 11879686285)) (lf 647239) (lf 16443547861)) (node (node (lf 85231410240267290920763402) (lf 1035935129162006586) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 134153036562613) (lf 107761669537806) (lf 134153036562613) (lf 134153036562613)) (lf 14967087323) (lf 8658083961)) (node (node (lf 1318945) (lf 1116987275252531244) (lf 1318945) (lf 1318945)) (node (lf 68723570810925) (lf 6936696432321592819738) (lf 68723570810925) (lf 68723570810925)) (lf 141302345474209) (lf 3424553))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 900825490267832366) (lf 1384489) (lf 1384489)) (lf 1459221260487139394) (lf 7449927727)) (node (node (lf 927837191354310790) (lf 954870333990141982) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16040468655) (lf 122055186694156) (lf 16040468655) (lf 16040468655)) (lf 22549364814) (lf 8389615675)) (node (node (lf 51129237069837) (lf 123158725681248) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639465) (lf 120956614574106) (lf 3825639465) (lf 3825639465)) (lf 123709890978005) (lf 141304358969537)) (node (node (lf 123705863954585) (lf 126457260146790) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472877) (lf 8117414157129253093408) (lf 139101174472877) (lf 139101174472877)) (lf 128108474425509) (lf 3309881))) (node (node (node (lf 13355835527) (lf 107213927612460) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402121) (lf 1117019164847833190) (lf 128104447402121) (lf 128104447402121)) (lf 8486466157489772093634) (lf 1056873)) (node (node (lf 10403111059) (lf 878297596391964716) (lf 10403111059) (lf 10403111059)) (node (lf 3288719405) (lf 96766418878476) (lf 3288719405) (lf 3288719405)) (lf 134155184283858) (lf 114852675792889672658288700)) (node (node (lf 121508719730829) (lf 1135024766928781398) (lf 121508719730829) (lf 121508719730829)) (node (lf 16711688377) (lf 122056797306916) (lf 16711688377) (lf 16711688377)) (lf 1826911) (lf 3547567)) (node (node (lf 8265006124671624741008) (lf 1117002668952191000) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8523341883) (lf 122056797306916) (lf 8523341883) (lf 8523341883)) (lf 13208364209916567371814) (lf 3162439))) (node (node (node (lf 110512261243017) (lf 878300893584719896) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034107016) (lf 127552476479496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12175328519692063621130) (lf 8121131109)) (node (node (lf 1253401) (lf 878304193998700596) (lf 1253401) (lf 1253401)) (node (lf 106114751733905) (lf 90169483231246) (lf 106114751733905) (lf 106114751733905)) (lf 8120885333) (lf 14093889002893577404478)) (node (node (lf 122606352326811) (lf 774702708455473176) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222026805) (lf 120959433146436) (lf 35738222026805) (lf 35738222026805)) (lf 1843297) (lf 3260687)) (node (node (lf 88255274414894044026257412) (lf 7084360458003596869660) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 70922862469153) (lf 107764756545596) (lf 70922862469153) (lf 70922862469153)) (lf 8121032807) (lf 3277149)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 1026930677478359080) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 127558113624156) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1117020816129196200)) (node (node (lf 918828892453732493) (lf 954870333855924252) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 103915728511141) (lf 78074720927756) (lf 103915728511141) (lf 103915728511141)) (lf 6375989319) (lf 2039929)) (node (node (lf 102815008776339) (lf 109964048228416) (lf 102815008776339) (lf 102815008776339)) (node (lf 466983) (lf 8560289127390813863950) (lf 466983) (lf 466983)) (lf 14967070931) (lf 8658067577)) (node (node (lf 35736342749209) (lf 1135006071808557108) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187757) (lf 8117414153830718210074) (lf 106115557187757) (lf 106115557187757)) (lf 140752589652128) (lf 3457327))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (node (lf 31338833158153) (lf 7084387492795500675124) (lf 31338833158153) (lf 31338833158153)) (lf 125908377182341) (lf 140203773452463)) (node (node (lf 88520417992841) (lf 878296496611885096) (lf 88520417992841) (lf 88520417992841)) (node (lf 131404458762415) (lf 5903651734897633214476) (lf 131404458762415) (lf 131404458762415)) (lf 14295916691) (lf 16980599003)) (node (node (lf 51131384602653) (lf 138551888470140) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362543129) (lf 90170691190816) (lf 4362543129) (lf 4362543129)) (lf 139103053766813) (lf 141304224555201)) (node (node (lf 106113677893785) (lf 1135023663994601556) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905906333) (lf 8191345248612301635616) (lf 139100905906333) (lf 139100905906333)) (lf 128108474179749) (lf 3277117))) (node (node (node (lf 1188963496369373188) (lf 107215269789760) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 101716168319113) (lf 9150593984532266614870) (lf 101716168319113) (lf 101716168319113)) (lf 8486466157489704943750) (lf 1007733)) (node (node (lf 5838675991) (lf 109964250415148) (lf 5838675991) (lf 5838675991)) (node (lf 3288703017) (lf 8117459182130410602508) (lf 3288703017) (lf 3288703017)) (lf 1761367) (lf 141304224768189)) (node (node (lf 990895282853224588) (lf 1135030264486920288) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9150449853405299277976) (lf 103365904662576) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 69825364418591) (lf 3260681)) (node (node (lf 1351843) (lf 8265096191712208519192) (lf 1351843) (lf 1351843)) (node (lf 12953575611) (lf 140748495257636) (lf 12953575611) (lf 12953575611)) (lf 128108608413863) (lf 3342663))) (node (node (node (lf 7379454317793297612932) (lf 963877532842246168) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 102266259734690) (lf 84671522357256) (lf 102266259734690) (lf 102266259734690)) (lf 1925325) (lf 8389566549)) (node (node (lf 3825410057) (lf 963877534721294388) (lf 3825410057) (lf 3825410057)) (node (lf 864788446912544912) (lf 108861181181966) (lf 864788446912544912) (lf 864788446912544912)) (lf 8120885273) (lf 141304358985951)) (node (node (lf 122608365609119) (lf 1008892088102420508) (lf 122608365609119) (lf 122608365609119)) (node (lf 33539064504365) (lf 120959567364166) (lf 33539064504365) (lf 33539064504365)) (lf 794719) (lf 3195163)) (node (node (lf 99517413531813) (lf 1008916278163537948) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268019740704) (lf 130854501072956) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 7047258153) (lf 3244383)))) (node (node (node (node (lf 873787397950718084) (lf 3375481) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745435815) (lf 8265096200508301541416) (lf 11745435815) (lf 11745435815)) (node (lf 9445602263833815416992) (lf 127558247841886) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16846282987)) (node (node (lf 9961593105863866925062) (lf 1116999920441557020) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 846773498580074636) (lf 84671790792716) (lf 846773498580074636) (lf 846773498580074636)) (lf 7449731087) (lf 136905641238713)) (node (node (lf 981886983952629915) (lf 1008913531800387648) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515687) (lf 130851414065166) (lf 1515687) (lf 1515687)) (lf 1810525) (lf 8658067521)) (node (node (lf 10625756950164884652056) (lf 1116994971833925690) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 103916399665309) (lf 120956614574106) (lf 103916399665309) (lf 103916399665309)) (lf 15369789603) (lf 3424565))) (node (node (node (lf 4764803079) (lf 3408255) (lf 4764803079) (lf 4764803079)) (node (lf 89464347826474012186542088) (lf 1117002671636545600) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 8412670170696942895236) (lf 1076488969238724782)) (node (node (lf 97316510998665) (lf 109964250382376) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819226767) (lf 84671790792716) (lf 12819226767) (lf 12819226767)) (lf 5704933445) (lf 17114816699)) (node (node (lf 103914654638235) (lf 1035944475614822484) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639513) (lf 122056528871456) (lf 8120639513) (lf 8120639513)) (lf 139103322218653) (lf 9482770506747171569856)) (node (node (lf 123708011454621) (lf 900812294651707416) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808194401632412) (lf 130852622024736) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1044961022799544484) (lf 3440961))) (node (node (node (lf 84122371432583) (lf 123158389719136) (lf 84122371432583) (lf 84122371432583)) (node (lf 128105521225897) (lf 78074452492296) (lf 128105521225897) (lf 128105521225897)) (lf 128106595131529) (lf 2007267)) (node (node (lf 10268893319) (lf 1116999921515298860) (lf 10268893319) (lf 10268893319)) (node (lf 106114751783085) (lf 8781641047976964751372) (lf 106114751783085) (lf 106114751783085)) (lf 118211661586583) (lf 141304224522429)) (node (node (lf 52229017165839) (lf 1135032463510175844) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819341499) (lf 140749300564016) (lf 12819341499) (lf 12819341499)) (lf 140202833862871) (lf 3195149)) (node (node (lf 1351717) (lf 9150593950447406153752) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 108863462883376) (lf 12819325103) (lf 12819325103)) (lf 1071984270166999238) (lf 3211601))) (node (node (node (lf 122891) (lf 1026927927625547800) (lf 122891) (lf 122891)) (node (lf 128655344124066) (lf 107761266884616) (lf 128655344124066) (lf 128655344124066)) (lf 1794243) (lf 7852433461)) (node (node (lf 828750302635278472) (lf 1116999922052169780) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33538930286629) (lf 130851414065166) (lf 33538930286629) (lf 33538930286629)) (lf 8120967193) (lf 141304358756543)) (node (node (lf 122606218043535) (lf 1116979578671136798) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570860061) (lf 1802332) (lf 68723570860061) (lf 68723570860061)) (lf 8657838173) (lf 3178785)) (node (node (lf 125906229469349) (lf 9150620974244193681436) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691323553) (lf 127556503011396) (lf 106115691323553) (lf 106115691323553)) (lf 128108608659657) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p24926 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20b43bb47859afa1e126aac2931a592ebe3118d54972f1a6c3a24b8f891e124c6064abb971e2b0c55d812b15a12e3e5c78127026a2e5a5c7cbaf025e2e3a6cdc7531b3320b43af4d97884a00dc21e47ef988209fa3e5c7ef101e1f2a35ec6bd0e091dd601087749b2b0c740824d93857e0ca25c8c75300ad2af61f0836a956f2adc0998129026e2af255bcb91027204c455b4b91958a04b45c84d918cc6187c2f186449b1f1d7c41687531b1b03d402b4d8b8526277a6c4c2931b0f075c13e480b904a202a6c2c62104f5360e25986689033206432d4d81802a083a6acc2c30c4235623bec7ff0ef935fe6b486689afb203c3ab4d7b81ba33c26bcc0f500b535de07a819e9aeb14a46b6c7ed0fbd01762438d6c80b70174000805a9ae7130465f4d71864a10526b6c4251ada150a6b7c4c9098e356a6b6c4c9098e35726b5c1d7042135a621586230909359e3128d629acb077400f4d638c4619a26b0c043016202aa6afc2c31a6d33762878cdc8f0f1ee43c34d5d890a356e30f861d0cd10fb61f681a09ab309fc00a80ae9813124c2488c089aaf146c08f4d5583ba09fa684c58d1a11354e37d86409a7b00cc69e4d51885619a26a7c6211a9535362878d349a970a4c6474d4983ae09da6a3c1d70415350e09e8d43012535161a684149a8711d408e4d41801a048269fc48304fd34ce01981d71a651ede40787b68ecf1ee43b34d3d8526026269dc80f0f0934e6310827f1a1a09ea3f6c82d0fd934de31086409a6b18842424d338526082a698c50f0ad534be28786fb0b1215aa696c2c30c42323a695c68b0dc934a602180b10151349e2128489006a16dc21e4d25808602dc0544d238c4209fa690c48b0166347e0a580929a3b00840434d1b83ae007a68cc5d50c7d1dd6042875d0ebe20ac41687750ea6044400380589a2f05340e84d158176344e15c80aa8d3f1a7c3344d1180420162687c361023d34360eb829e9a17075c13f4d098df615aa683c03100ed1b7636b86dd0cd13416024845b08a5340e23b84710baa18ea680c29119ff075c1074cfd852e0bc267dc40308220ca267cccef04012ede2bd8587176d33de2ea845908a533d616180aa99e705d42b44c158b0a15dc2bd8c1499e301d40398351020533be0b88173065133b610d8c2a99d7122404c4ce9806e10fa083c351020d339e23e84830ad1339607284e499470f8c6514ce38d5a1c3431886ee99c30d1c18747698ed220ac3a84cdf86420c740c64cdd8b16152266dc421005212bc2188cd98f8e1f7a66bc02919ab021c669c4af19a31d9c3dc87e299630f7420b4755903a1d5241dccb110751ef63de8302999f04341ae4ccd907a20ea665c50d02c60442664c3250839331e65e80868f8f20b43e34cc598921d7265fc421005232fc04244d58c1e1352661c0e9198312cc2734cbf886232f63b387b90f9932ee3e9881d0ed91f063e087c310711e7e412879e8f6320f43d84cb98442178a65bc18906051e9e30586a28f4b0f9c31f478b84760c6c3d3878a8e9f1d3c3d24cb587560d0c659c68d061d32c641e881e8f23205c3c84c998ac63262657c7bf104720944114cad8f22205c4134cab86860c3a0c4c79d104106160c2832503112ca6594812f16c932a63a787c0994f0f7420e4ca58d0e0d2435147bd8f7a1e76419879c99471afc3824ca18f7e1e3e412878e900f20f44034815902e205264fc13516453276359866899371a441884c9981da0ca23b9c12f024e2cf23a6c74d0ee5325e35f8668992b05343724c938d5e0d6a648c807107a1e2a647c1d704f1323606d81048dd7145408e46e78dd619743734c8b81c2322625984e4990f1a0c4ec4c858d121ba433185bc99071a2c3744c81878e31fe1fb831b0f4e1eea2e2c2250b4217822dfc65d0cca133a20fc5bf0cbe1712084c4c115f1040608483210201106e20f831d083531f60a58c7b806a024a61fc68f0b75289e39883dd0e0928961a8826c8803103c20083288f9320743e446a9869e1aa23f2c7c7105a1f92511c035187d114e213845293bf00d4244809489ab0d4c35444cd899a198426a49dd8cba1994265479785320252137c8170f2d09a6134831f04dd27661a986a693af275c4ec89dd09da277a510c3550d5128761aa86a693b7276c5128a2709da28824edc9db144613bc50f49db89e613e450e49d793aa276c27789d693ab13cc27c89d498f308a463bc59d0bc131d627286650e09310e05480ab00ea01cc07483e506a2310a639c2af0c7d1d2604387610e921f242194c7186861062637c80f0fdd12d625a866898db008c11c80588f131fec3c442a385463182635c51b0909021e03e808698d300ac633c23518cb00fc02c4c638d021a92630c07f013d317e15680aa98bb098403a4c5b86a2099a62cc34d08391f3e41587ce98af0c6c3cd87a7907a1e9a62ac25300e9314e020809e98a3096c03a4c4587d21acc6224c4f8eba31364158768989703ec1944c4990561dd2623c777105a1daa622c5630e521c12621c221065131061f186bf06d5080625580ae83e707cc100801e987f122421e4c3d879206641fb4c3b8c6e30e611485e4986f18bc10e82a6986b08842f04c338bd216642d44c31865a07b41c0830084bf0384272424d84be09341944c2f80a2115a616c32d06de0fc2615c5990b9d271e1968337138d) (q (ReplayFast.packedGroup 6 0x13b42224e9382b6373a748c1451d193a3e2448d3c9d1b0a3c04c4e8b806a1224744c0bf051e0252743c0e909d1317e0218c5e8fcb10c43f2850284c7093c1314dfd989237f2742c6890b79364e16282c706510aee15d8d929d0705fc0c083289d0312e42734e238aea388a62fc0b918bd39fe12c803f1bff125c6ff4e7d8ea636646ea4e7b89ba12ea73cc0ef033d39de0fa801e9bb30574286811082f712646ec417982f605e273ac015042139ce2b685690df6165a137c26f054d39c60af819e9cdf067c736cd3b0edd39ae017807300ee094c0644e69893a057c04e4e678082126c0ad8127189f027462780849b7f075c6df4e6584723192727ce4f010931ae3108c6a9813128c6044e63805a02f40494e618ed2016272fc5d708a9397614280869cb707742d14e458d0e391203dc0c300f538560178e149cb31a1c1874e57893a058c0504d2582ea12a46924e55816e12ac0268cef1a49394e05b8e51808633d62558cf49a2b12ac68a4e4f997a10ca726cd99010d392e6638e1e9c93111c15085c70c7d147628e8369024138d624e8e349c8f07642e985a29c8b0d243524e438032083a71bc285046a38dc6d04e4186920c3a71fc4471976314a713ce2700ad38f6289851506d538ee68e8d9b1a21370601082391c3e3704688440d817635cc15c804d02e605c4677824d081a0be271cc8090fb616a2634c28518d238de6cd8d1c9c3b387468e4e3582c60272719cd99011537d60188df49c6320f40384e2f807a0162716c7450e861acc3834e2b8156069c0574e2987c61afc38342a3893e0a8a713cdc1086138961a2830e9c4714242944c4b81fa312a2b8c5090ae1078e0f187469c431d9c0424e1f8b4e10ca70ec0291b4207a421947f987be0daa3eac55b0ff21f5270dcd99010938663e787509c2f00cc14c80909c2b096c0384df588b60124039481990321bec6fa4e138df6159a708c6c31579383e07180e7003d3836626809c9c1703041478e09001e0242704c28f1b45381e2ea844e98d7129c6354e058d1e16f22b8c5710a51380e64584509c0337042194dff89b21d443e784449bf300cc6fc4dfd8fd614a26fbc0c11bed37ee6d780709bf30a4c0484c7b891231ea6fbc28f13bd0a8e01e82a29beb120c31d4dcb83b2372a6f9c4130186073a6f8c7c308b2002c21f4def8186098417c4ded805237ae26084309bd3104c17c4de7801e09e26f2c5b10b7219a26f1c51b1031378634185fd0b3a16f26efc6fd1bbb03ec41e4ddb8062012422d80749bb317242234dd7805e094c03840d787fe035a6eac0210109374e01484309ba3128c68c4dcf807a02726e6c4a308a1372e2d785d10b4535ce05d82b9095602b26afc03d00ad34be01e8c609a1311f413c4cf7894a013c0574ccb808232fe26c84449887058c40b8c2d800e0272604c5d508a5275602787c2907b092c12e8328906701042224831894a013c054482d8092109c0b6478b80421e2a415c0431885209603e8d72903b01f465f481b8516372a40cc4a71a11205e0408cca901f1a4c268480389fe2752218c421086110be210842e88671084219410f8102043a089c0810225111e21184468223020408840a180fe028204ec07f01391116211844490030f14616408580fa0212044c07d0111022e03e808a8fff12ac6af47fb891e30223e1c4a319ed1ee62538d2e8f6b1f0c3da465b904a196a3a5c8250e9500263dc80088ee31ee43b8446f905a11ba3bcc7ff0ef11fce40b88028fd320cc40c47e7906620c23edc83310011e4e41e879286831fec1a047d9901e1fa23e9c81d0fcd1ebe40e87d28f5320ac3d4474790561d1a3d5c82b0fe5196e40d865a88df1f6c23747a98fb211ba1a0c7af06810c6e3d5831a8e971ea418d40098e9600223a3c7470011314e24d807f18a533a6018843c99c70f4c6714ce5897233923d3c3530f4d30c62128ce888af109c22b444f884e113a617c427185d271e19c89c6897710a425d443b884a10ea33ec67d18611156213845488a3109c22845a38856168a21cc425087111062128440887f109421f443d884a10f26cec4251b390136255804c990f182c6434a23884a288a6e5c0bb055a05ac056847d191d372625e85449b8f02ec6e2c04f094a317a3fcc80f0ff1370e1458c8e9b831f1c3a94dbf8516083a5c8c255041d1d7e043875f105a2e426cec037090e13242dc84409a37144c6ce416d805e346a0b4c25d049605b40b483289b7b11c423d85449b7716b42d986689b730a2c15681d704ee323c23e8625157a02b2679c4a90a1e162c6794db789560ae431f4d138956344a6d8c0c1091636c206bc40d1b5d027e020807f08461d4c3b587d100ae016404e809f088a035c1e882190f1536be0228dae9b6b0ffc15b82f89b670304245814b1b630a3c04b4da9817a36a26d7c0470651347e060848b1a3d1e2e688805706761e2a63ec487018231f26d6c31b0f5220943ca82a69b57129c287858b0ad13246648823a9b53122c0a58da7805a024a3adc7b90eb536962438c7c82830504375407b84c201e603c800b00f5368e31082af04f1368601f8d108afb03d42be81a284b300fc6c6421584b20ca2106c215001e0832026c04d058a02aa6cfc6890dd105e60bc83289b3b1444334474980521d22131c26306511eb618d87c30f5935f66208d5e8eef) (ReplayFast.packedGroup 6 0x1a144eb4a47840e290c0e4850f0a2a003c4e7818d01d211ec6d4808d052a00d40e88e110e561cbc6918a51185e275e30984651395081e52181c90a1e145400789cf031a03a466f848308f616941038a471a36275c2ce8f3d0b5a18fc15082af04e63cfc14f808d03a21cac2a384bd17393cfe20586df06220ef279eca471a36167423d84830c7e0abc103841f1493292401a8031018d29260e8840b0826369414f4a478db61a3c2a34a438392143c28a800f139e0634074848308f619041578a430a661b7c79f81d10e6a200a521c48308f618ec287851519be151c39d86851e7a346a4e7c3e507c2348a4e5c9cb1486273427989ce948713dc27a8a489397290c4e584ff148d3cfe046829f149b00bc0634a4587ca294a51cc48308ea34f4046831104fa0f0c70849d78bb230ba224c40b0e8907264eb85471e7e1a3c34281cb0a2a144c2058f0d0826100c20885110a1e1cec0e486371a4634e400c801503ae076c6d4832904ca03b427185d5089228545d18c1f0aee28e20e4c9d70a8e3cfc34786850396104c208848308ea11ec31f82bd039234f46d482650c26311a0e4c1cb0a2a144c2058f0d09061044201841313ae3cfc2a3868f0d0a29340eb827d039229140e58413188d2936241847b0c7e072c28a85131e1a0724288850f053e09f452684e3018e3c5c6234ea78ce63a9a7a8c67907220c0c369874f10713d3e41188129e9b1ec44174a4f8bf617c45274cc78052331c2184f4b804638ba7a4c48308ea0264007827c9e8f01442294f3f83963cfc4eb840308220724241847b0c7e0a8415e8f471e91291652286129e9329340e5841308f63d246178cfa9e93120c68d85a30a8e346c2d284bd0a2a143c5ce85ad188d2e765b9842f0f8a31345ce8c5315f93d1e28a851308163c3420985110a1e120c23f8f4909d603ac0728d1b03ba09f42d1801f040e3d1a7a4c5470a2a144c2058f0d08261444287848308fe11ec7a48ce509ca03ac68d845303ba09f42d1801f086a081c20f4f498a22143c241847f19ca13940758d1b03ba372c13e801f1e8f023414f4f45890611ec397863a9e7f072c20889d70a2a144c2058f0d1e7e346a51cc9f7140e043451c4f4389b215dc5214f418c061a9a79fca5314a23cf62e886a6988f2e245d7c65116b9295e6268c5294ab395c623881694a72ebc68d4a518c6e1cea4ebc1cb090611ec29986db0e6a1cac31d8f3d1007275c4018a5109ea13c452a4a5194a613ec52b480389fa200c27b8a50949b11fc00c8015001e03b41114a45853e096c0634a15942a17dc2fd8a4c942b286c2fa8a1688cf179c233826d148e29142fc8a149e7b14442878d1b0bb2138a5cecc07173a395c5884ef98a26145423a847f08f60b0c77c8f3d1c2234e4691800f1a413cf60e58f0d1ab13cee0ac85689e7309f413c83df057a0ca279bc509092211ba79ac041088d15362bb84ae8a8f151c23a854c9e6715ec2574f3181ce03740394f2f80523b72796cd3b033d3cae1a8826a9e530ab420382f6905700c422d882a9c63312c7184f2788621f2c294478b804200f4697809d1a22015c1e880d5059a08643c54e31818638c2792c47708ea0d84090801904f93c8e01f84449e4315ec26084af19b210c278fc02901091ade19a86b69ac312ac6b04f1d8cba1a924ecc60f13b1328611485e0944f1acc2af8a268447007c11183288d6f090465083f68d6b1ad435b84849e370f4c3774f19858e05cc0564f1788ba01246044f15884a121c2424f138916052c2a2474988421d22788c6211b853c3e35987290dc53c361eb836a9e1719dc29386ce9e1306fc1d484189e0f013c25280aa9e0b1ab437743f387920fca781c3b519c13c0608a8abc812f030404b4eff8a1e129c2424b91806e075c2db8b909dfb00040424efb9d9a314a77cc2ad0c4212ac68a8d73090a00540b58db99c22348a40dc81b1b713bde14581d7090614542898c8f04fa0aac1b54ef585320262761c1351d863b22779c3e90e0d1e5e01987969de311f4673856707d21c0a777c7910f413ba611d8ee90b513bb628a85449dd730cc774c7db0f193b9e24185449dcb1a6465783f09dc716247094ee19dbe33447644edf80423b7609a80849db73b1c2574e13894e384a706ce0d0ea13b662098ed782ea073276acd991daa1f7c2574ed5807e1d743b087cf0eaa111427a80569da7104c17d4ed19c1a1f72767c58102b6125476584ae9d9b1dc43f14ecb8fba31346e74ec98b0212ba763c75b0fc5319663284469d7f123c75f4ebd891e00847268ebc9d8b1ebc3f04ec399a2021275ec03f0ea61f4475e452d9ada14b2760c4a90ad13afe01f80850eba1d843e787551d7b111c2f88da098cb17b4632459f884e167c2ce801f08aa114c2508ce49d771284229418b8a36062a75cc0bf1c2d37ae0128dea9d5b1a447564eb78d720daa73fc0231cfd3ace05a8eb29d6b08bc17a4eb3851e3aca0bfc17f01513ace1568095015611dc00a82789d2f146474b4eb18082126c04e4eaf8ee239a2756c20506193aae2ad84d708a120ae252804908a620ac2284e89805a3a22754c48b028a024a753c3330d313a962a485450d161ad43344ea38d7e0f8c3814ea1895205f46944e9f8fce1b3274ec4b3099d1e163c2819e9d37388c7348e998ee21fc274bc625090935ee6bd80729d2b))) (q (q (ReplayFast.packedGroup 6 0x3d241388da903ba1444241847b1a36396c2d2863b0e5607340468a7114aa11fc069801f007603bc21b8b72831b03740c64437804a380452142bd83ba144452484d108ea281c5248535007228240e080930016143c645847b00c6145428984371a7a25cc502873f001e348c528845713ae36a415e826503ba1a3c2318619188d28260318744940b102c5024a0780c6112401c806313ae1454289873f0e8a11ec2878a49191607742888d39057a29441018cfb185e1344231868f0c22289450a8b88886f018c21b8038940b0a541e1426d940e28242798a0483bb018c01c81dd0a6609b421bc34d0e8909b60ee8a75086e002c13680630a66275c2648535148e00e428985150906041419380dd1a36396c5288a5319f21cfc063840b039929d60ee84c90a66291c03180390e8a1044082827514a909b60ee85330a6a018c01c8c7b03821d120eeca490a6e1b6c13681dd1c16311a322c515090611ec5298c410c89295623f80db81be036c00f41dd8db609b40e785110a261454241847508f629542208de503b909b6241826c94ab1b6c2898515090611ec007803703fa29365298c410c8107f615782c1053e0dac13e41dd8b7a07742ce863b0c7e31040fe4a478072144428a847508fe03ec01880d3148e110421d806108be05b400f81dd14921b6c2de4a4980c600e42a381b70e89291e28a8511007203ec069803101fa018c29984c90e7611fc37e82751b5e007a521c02500ad28e6014808693131254630496f857a0b0419441cf829a1b7c2a3406380c600e41aa851109061a9c0e7814d0dbe151c268826d9a36019e2d68066839f018c01c83550d4e09d4289851508fe073c0a58da9020a323419280dd01be346c1b5801f0ba23d247a2808d0399073e1aa86a704ea1454241847b039e17f431f863b055e310413e8989053d073e2418d1b00cf174472d406380720d5428a850f08f61b6c34286830a8e04940a6814b00c6019c0e74203857a0b0462541cf9566073c5b940678a26145424184751b3a10e4220800f00ce0414192836b1a4607f613e82af053d073e78f875d15fa2e144e78b32807300e40a685150a26073c160836b04da080c16581fd0906052c29b853514721a6c3a28a510376290c14f8283131625bc27e898e9487075c2da827d0c2607dc34a4a3984061a761658c46839f09b410182cb03fa197c23d84830a2a144c01c814d0296018c29b85110a1e34e4620836b039e1cfc32283250646031c34d85e301a61394024882d08a20a0c22d8a4284db00e40a58ab282db11fc0b6420383fa11ec23a84830a2a00e40a6814b00c614dc29a81250a1e28e4101869b0d3a1a1c1368413055e3bdc3a08c4104f6348c140800f08822acc521c1250a2a143c044875d14862e244c885a716a5290e5878bfb1736273e6248c4d093a310a136caf1154a273c140828303ae323c109820d057a00bc13649cf811236643ef8be5092a1532101ca3903fa11ec24185150a2600e40a6814b00c614dc29a81250a1e1a544eb873f1a720a841608745154a06ec208830b03ae367413e8b59050207dc1018f1f1bf61d746268b0b092a34bc53d89cf14e928e601c853703fa1a0c4eb8b5c8e7f3104786873e93af104c3a241cf9e023c340e749cf9cae29543b580031c6526460148e4e9313120c201cdcb1a3507f60fe8a53055e00e40a5814d090609d413e829f1a36372c623427583ba346a0fec5150a2600e40a6853718823c343a04063858638ac00a8d7d1a4500e60318ef900c60194288851508fe102c36f8291052a07440e58547016e028c0b881fd0d2613241de80d3007209d400f41fd851a0b0c68d81fd188d081e2348a8d1e862a020fec48308f6174431f41c988d22b847a18ad880cb0b0c28a848308f609e413d801503ba02ac10081b11c221b7c1e185470d26346a031c5150a1e072466f806500c6100c708840b0dbe0f0c103854703fa25ce34983108807018c032850f0a2a072466f84830e12147c13e827b1e92003c0eb81db03ba0abc10382670616346c36d869b0e8a06c4073899112e626244c783331ea1039e073828383f22f641448bc483f30a1c1428bc681cf2a9456982831595018e032850f0a2a0724073806314721b6c201854680c7143c28a81c900ca039c66f8475001e07e469182bd055e0994731806303a2102c14f40e799be11fc70883e1072e09d4148828d031a074419380e701c60994031801e80cb072428a850f08fe01944e789d707c209d4707818c93af273c03281c914721b6c4eb854694731454287847f148a063407380e314a609c400f49d7839201944e785330807100c342874488071454287847508fe06c420584030826024c0c680e701c6343400f49cf80ca072428a850f090611ec1038e1104fa09ec00a81dd058206340748d1b0db6151c264868514a230bc3a281b100e2118c4e542078a2a143c23f840b0dbe0f0c1df85470d260f840c680e701c6359468d40658a1e14540e48cdf0906003c0328da304fa384420586df078607442a38693147229341884065801e072428a8065051a0abc6dc4065948e07242878515001e273c0c680e9040e102c36f829103a2151c5248511018e019426886851395081e5238207148607242878515001e273c0c680e9090611ec7088d230c6e0a7c6178e5b005e00dc68d86db0a8e) (ReplayFast.packedGroup 6 0x1a347814dcb81c2330230ec61d1b951e9e34187a69f3f030c20382fa99b333642194f9d87b20b227cdc7df1f33161c1c34f978c6215727cac407055e0bda7c9c2af14a13e4624a8f208f4b1e9431d4eed805e3bb27c7c59d0c0230d27c6c50f0b1615127c5c5b7186128a66e98a291e3d3e26244879699d700d46754f8788b633a2521c03f14853e162478a2a9bbb14540a3854a907b20f40398ddd00e920f60238045189620f403c4f83851a0d7c155827698ab00bc62a4f8186aa1a9262ec03108be31727bfc4951e653df60148f209ef7007413c4f79894212127bbc02d051e02fc0484f75823a11ec0544571898215c27b9c4910ae612ba617c491185d3dc601e8e689aa310a46a84f6f804a3c82689c0b51a25365e6cb8c529abb29343a8452f884a131c2978d5c9edb123c0108ed5010d3ad61508eb498e718846394f6b8ac61c127b4c7550fc23cca7b3c03f0c71284e05d8a129ecb127451a4f638062116c21d4ecb892a3b2c7644e118f8a1f34626875b18c20b4c02c49e78916279a08cc1191c2130be2bc84ae8aeb057c24e85750a1230ba7b0c4951d91364625e8dd2997f010c05c8d128c8736441b5463d8c8611f431e41899e7e06247534639892e32fa31ac6350c721212788c2af1e211b3e35786ce957719d435786cc956f2adc55d4f5f8d2633827aec21d0c5e30aa7adc3890d993d6633785f91eaf0cf434c4c938f62324a7aac53f07713b9619a85fb0ce61c8c77249d98d0a27627a9c66d0bf61a627a8c21904753d1633c83029e871f043664f3f8ce60c0279ec3431e771a341864f318e6a0d3c6314f018a7e165a77cc14d1d653bb6129820e9d771c7c1fc4eb38dbe1522757c6b10de139f6010803d1cfa0162755c3450d2207fc1884e658d0e399273ac3db083139961a486a69cc30d24343830c949b126c52647b78f6e1d8a72fc693195539763c7823a9cb7109c21486449caf217c00f4cb1869e1cbc6584d4382d604f46a18093002611c40544e4f80ea3cc41314e49869a040a719c685143938ae11482c882ef1bfc0bb856a985f30bc2ad4e218ee21ff2707c3ad0835383609a80889ac30b0c6b0410f82b6049c050876b1b321ddc0428003021d2fbe5f7828715a9382e0a78d7c9c0f051404c4e01850e04e40444de7804e39726e4c2811a59370637086689b73058c06f42a39cc20a8a687c515028e343a6cbc2a11a9d35362138d4c9afb00cc6be4d95852a02626c0c58d039535f614e809890631294027883108a2056426b855a9adb0c9c1324d65868e0c2a6acc04900e934e61b382769a2f135c22b417b808205ea686c2b9016a3c1a67ccd6d0a5529261478a4899df1a1c6704cdf9c1a015a662c15901de072a4d9c6c90dce26ca64ac00b1b01323e0118e64991b12645154c65805e36fa621c5430a8a19843328c94985f1ff43b8809c97b309dc00c8120978f010c12e824b19de029a5cec4071a2d2e5e0a4829b01212b860a4809095b3013c6044ad3848e07541054a8184a6030c17d4a7b806210fa53ac3cd0f5929561a3810494a700943ef87dd0fc21f1c3e7875518ca10ca528c36104f520ce24d8832949f161c07a85da949b010462687cf1c923182524c0b5055a292404a800b001e34240554a49855a11c423b8de71d650c26107820d03b20c243344a479996010475787d6948b142c0958110947f00942184a3d8b0a12ba51bc45f19d128d628487ab189a15d4734815f00763aaa419c7cf189a0104419809d09ae3cea519c03d0f1607a46884a31807a3702516c1d706c209f2515c03f088d28a60928dc8943714ac71087f0904b04bc4124a158166284e0ba8830941333140424a0788b2365a502c0210bb527ae0298e5e93d3122421d49e7828a3bb2083c069020d275e0e0806b020126c601a8440935335ac14f480385ce09e23afc04f094a114239fc4a31c0d191607084e68bb700f424a85d19db6015a2a6c00b1ce9063601e818c8a6f25e427c89768a67121c220420182b20802233c2ed0835104624784038b0e12ba1dfc01904210e3624d8832870f1254257437d852602521bcc28901150dce243843885a31b6c5c642c18916053c04c42bd89ce3aec272426d89ca200a103c1d508fe00bc023801e840737940fec037088107761c3838d06fa28da032c0650392279c1b789ea839301941b98379145505b65278a1b0bde286206fc03d1c1a0162046c4910a9901964f48a29070628b2031c6db172d017e0a683be8073120c15e86db03fa100c15e86db0a6607740318039090611ec02f81c108221cac31d86411a361764101896f08ca03844d389b109de26a202fc039057a1b7c36d816d03fa0b4404685370a66077403180ef0a22144c28a850f08f6063c38481cd00be031c16180651ab21914057828106d6346c2ed859d0bb200ec06f831d144a13ac23282c103921744136846683930724103818d80421d7a0b6c5150a1e38445228a530586063202fc0fb00be034c0b641fd857a1b7c36d82d1011a144c28a8483053e09d40fe42d18a2a120c23d82af149907f60fe827884db276c1368219066a0b4406c8c808ba328fc51e85f914250b065188a3509de28ca046cda9057a1b7c01c85130a2a02341b583251b29023615e85371c161b6c0468d1b0ba2311a046c50f0a2a00e415e86db14a60b0c160818d0a6e)) (q (ReplayFast.packedGroup 6 0xaa46254819894617544128f47103209326e4c0291f2135660ac81cc9a8711746ac4c69989637ea514c29705f5283e14682f6904b128c2ea8c090c2e3d1c02986a10652206615b86fd0c791a7e0ac81ca8b2b13ec1c344ad85160bca235c0290a86152425e81251f6906060c08b5c858b096c680428388e211ec2548dbd0b2a152a0c0cfbd095a28a441281810052194c507875d0ec21f3c3aa87c90866374c25e84c1058a0a141418bcd039e2f5a162c4c10cf6381c5c285e702ea0b142ea881917190b166928d430c4e00a47ec8c691bb106062568a29104a3ef46e486531ca600a42168087198e1d743b084c309821f3c3aa87c9086606047038b84830312ac31381df0bce05d46a18fcd1bb2013c0c08cf708d60b1434f4dd9980a3f5c6074d43951234b67eb8a9497a712445c2469f8baa206434f8c1c904b3a944128a29095a19446a18bd3050a331c2608c171fae381c60f4825895a20943288c1f092215dc6e48cd6904b12b451486511a863f5c6f18c17104a2e8a05bc043016e03f472a4a29895a28a46ee8dd894532d0c2568dd90502161c51487df095e34b47d74a29850e0a040148d990f8e0214797812714513766256864d1bb22efc3298bc10ffe2eec703c4910aee335a6ecc4ad0d3a161c66b848f1f5e020c5bc804f1e2e37626eec28516a528a66e984bd005202140928b6b16662dfc28a8f251c0e28a46ee85958dbe16527f4c48f19ad37660668cf49413049c5048dd887df0fbc0d14dd9824e37627f3c6890b8528be41d86ee941f12ac6f3808717ae0b3c16c82d705060b0c310840b0c7e28bc3038a0e9fc3189413c4fdd86860ca27bac4911841350e3298d218ca2309a628c02f18a12e3e0938b4295c315e466b429d80660a723e5cf751a8515c63e585708d3f175430e858b0a1e138426e856b0e0219a42da869e942b12a40ba80ae8c6f18dc30944ad895a2acc5708b5d142a002c7f08fbc942b285424880251e4234845bf4a159a4200947ee8fe5171e285461084931e412e3e0128b8f1e413f963268c1a9fbb3f745c24f7580160034059816b027a3dd2570c4ad15c22aca7f1c4e70ad92b865708fbd16b93946762863895c33944538429d853a2b827f0c0b319e93f7e3ef8f729fbb02cc1618faa9ca302cc7284fdb84c6312c03c4fd782ea1ee234fc329042a1a7c3094fd58b8e20627e9c16b02810f0e1e1827307793f3e7af830f0d1a151a646c6df0e8903f601780fd19193f2610f82669f7f0f6420b4c91800e3632256cfbf095a2aca079cced043603cc64844ad895a2d72235c45108ae17542354fc78b0e00942478d199db609623f2c48f0fbe1f743f087c70f9e1d547e38a3e895b2d0c5388fd71fba3f6c3268c2f1fa6110c2568c131842160432887e4895b3f6c7e9804f094a346411a84ad0f9a1d6c6bc4d198c9a00945e68bd50b0219445e985d508ae03d42608fce895b3f4c25284430c9a3f7c7d08fc90806194c2568fe11a323f527e9cc2f1fc63f4c6034fe38ca619347f08fa5181a1ffc6074fe198361ffc60e4fdb8fc21d547ed87df0f8e3f7e6f58bcc9fbb3f5c5388fdd0c9a30bc7ef8427094a19447f08c21183e346631082c31a313f86245850f1a6a2e2a7efcc2f0b0e12bc329848f171e303c3ff8c069fbb1f843aa8b531fb708d46bc4fd99f9a2f2a7ebcd551f793f266f58c1a9a2f3f2402d47e5895600946098c1f180e03d4260804f0baa345c3f24fd5804a10b4605846b01ea13040278fcf08a13f4e7d28c129fa337ac5bf4fcf89ae1f927e6c48f007e28ac02c8fcb846638e2100c03b04013f261178cff80660a4c67f4e398b3238e42e74fc79e4613c452147e98fd220246764fc587b60eb420a4fc3870a0622067c0cf003d3f0665686989f7f2d745598d611f7b19345c54fbb80563c827dcc64717d93ede12b824706510b1e2c382c6822f037419440e381c6045a7a4c2911a593a9632686511849381e0be8d0e858f04a41f6418183020b1c67b47ff8df61ffa6a0c50b025614a2051c0130916051437580a3012509262458e06842b092410a455b82ba14342ad4c9f852a0d840a18f251e92350404c41879d4a121208bc3e1022e061a15ac2b5015a0f6c17b47738ee6327c5974e77841239da721c00d1c853d6e0218f5a82ff012c0bf452b8a1604bc2954b3d884e119442c4b39967a04e459c4fb5811632f665e843082e702ec15a8173014d3ece23080749f6304d47114a53807e294a66cccd9185d0c1e1288306822714340ae81129f5f124c5c54c8d84ae01c22e4c5c919191fe613e87f904f13eb62488f209f5712a40ba80ac9f53004400e820a860f0c1c1064fa781d20ca273ac3431ce91d1e3a387509eb702e4055483d818620f25e3c0b7178d3b9633a8f5a948f0b6c77241dd8936291a0e4c1dd03913e962478ec89d7f008475f4819894e20620c4c333031105de2c681769ea71c5c7a94ccb8936332a01cc58f0071206e05d881a9e130d0c7844fa38056387a7d0c0231c3d3d762f48f5c9e7f0ccc79f4ad3805e2b4a6a1c0b31a852e5e0608b969e6b126c79a4eaf879e3aba516c29114593d063428f4080cf188c03341cf8b1e073a5c8c28b17213c662558f189bc705bc6f14ced8bda33b2705c48b1c15397e1d48e5e9e7b0eac79e49e9806a27a24d8c489136125ce1a389729e07) (ReplayFast.packedGroup 6 0x36f4332865d09a106ae00781ab050212ea0d5c113001a3f4c007804302e610b405c8c5f055a11c423d847d014e09fc1b586650cba1ae4268846b0356152a331cdc708c1123602180b9014e06b417c427b824e2cca089c2ad18be11f42548dc3005232fc0898a3104f6191c5aa427b8b4e191c66c8b86822702e402182ad18be11f4053848d050212ec0ed8ff704c2097413d8359168212a45c18179185e2cc43ef81270eee044a246c98718bd0a0e1568043050605cc24686630496097405c80a702e20ca2331c281008602e403a800f0977317c1568d08891b0a0c1568bc70506010c05c82ad014e05ac62f847d08f611c40b98d25097610b403c80750cc606bc0d2800f13ed0a0e15684bb008602e465f80ab095212340148ae10b0e26ac2578cdb0b221f7c25e8d99010a0494099828317ea191c5fb4987895212344c34ae1977a28c63238bbe89770ab425d80b904c201e40218ff5014d27de4c2827f06d61ae42358c15025a27da25dc2ad0172098425d8078930f2d0c5708b848db31b646e04985851a09e24c0c47b08e236f469585488977010c05c80a705f2037606e8e48889705ec5c5407b801201ec57e8a310052021c3b087c90866169425d80c30052021c3b087c91f4610cc2f3842d16a600bc12985f70bd226044c28461089603f46eb80fb0b4a179c2fb85e90bea26144c38e651442084420985c505660be225dcc65097504b6594812d02722e7a5b2c13516fd062e0c58120897700a4725802917523e6c043407b801228c457e8b6500f62ec224fc4c116fd01ee03d8309968604cc5b5407b971e04941408b43166604d45bf807b16a61254129802f0a2a00a47cc85870fbe336c3e384bd086616947fe8eed060e390c0ea812106ca0f841848fa7097501ee28a82811f461f14626807b00be127c1578b8a96cb28c40048b65176326442d285a718ca2d4a5b2cafd146200240928b6517612f66670820a9763030c1408b531f460a243e287c916d631343f084071ab20a8417b4a31801228c45b2cf11148b191c5c54a3384a209141944a3180122bf45388a3116a50aae1558d38904b056c6168a448dc31b84099813917711b860bb8bb08ae32f345e785711bd900260048b888d3f0c7c08142a9891e12ba113c0070c71088e1118227065105de09a8b6481af38bc150822f1da9002657e800900522d0c24a8f2f16fe3e643ef8e4d050200a43ef87dd1b32313404281250266049c5b58b3300f71454687900300bf0d845ec400980122bf401484951f222dfc02f8cd71b36381c2c28b79170a2e3422e84a10a1e3fcc0bb882500f5017e061826105020bd47cf82fb16d60ffc06b828916a60aa46ec400994e2002402f8afc8b2b03d45a1405f810603143a38b431abe12546e78dd503be3ad2004c00915fa1d1c538400995fa00245388029092a017c4c880851cfa36640f48fcc80bf017c20380d196d604e45bf405f824a00a402f8433086212540148b7f2022148c5198ec7070d00260048029092a16544c880850eba1d84626875501a11656538803d024a1254140802916d60a240968b531f9a2ccc12a87c7086610c42d28e430dd6056466f809d189a1f742ca4009801200a404287610eaa1d746268991092a034202fc03d0f8a1f343e48c4d0eb61f8434f400994e212541408407005201f402f8b3300123f345a987c71e2210c45c584bd0c92073c5c640d1946629c202fc515029a0d8402f81210db21b8400c80d11ac609f24f8c38513e13b5617981c705e937ee2478ed49637124c58d4d9b805237ea3a3ccc70052366c24a8f5a83cb179430941e1893a337a004c03d0842079421987c50f9a31343ad809d1c5e042c0f0800883cb07a40f28746a02b117422850139b321f7c2014f9b9b323e6a808c76b189a1f1c3ee84310a460e1a75acd991f99373e24a80291b9e06542574d5f892a0a040148dcf070e357c2198195010a39f46cc81e9202106560ca819b19bd357e3e287cd189a1d6c75a469f9abe12541c3809d01de15bc34f4eb59c5e3ad46974d59892a0e1c050856f1ab1404624a8fcd14f1403e11782f2a01b3134697500b8ea236823a3c03d01be01640858746a01313b41c642b787ba1902159c2b3056d401e254817d01513a5612980b91d290fee15583fb05e1401629e84cca007056415080a0856f0adc1944f2f9ec233447974e95855a3a52800cc530c5e3cd26c7cd8f01093ffe37d8d37855e34da7fec297028e390c3754ffb855a33da7fcc7331c893fde14082f49eb713ec66b4dcf892a1f7c3ee87e11b3231343aa8dd51b9e06446af4663882602ec02180a702d63d6c23e8f0702e632fc178828d1f66003c13f8abd0cc63fdc2ef822c9fef312c23080789feb06b46f74ff3882637ba7f8c0bb055a0bda183c297060d3fbe05d8a29103533f62038cfc9f5702ec1568faa98eb175439f8f470c761e9463a4fed855e0a341794ce18d2233827f5c255018600bc6a1445580921152632c25318c9337e01e8cde9fb331343aa878a9f9b1d4c3b5878a9f6b09545144f25851a0bc274ac28b05e939562608b769bf7021c24a80410eba335c66387cf1d29377601484330b4a34026cdcd1d1b36357a514c407145131560248c549bb3312c6eb413f82de04fc1b08d56990332040e84a0f855e283a640c0dd03990a961528c80904b)))) (q (q (ReplayFast.packedGroup 6 0x207640e8d991f423fda7feceb11d9a0aa27fbc7df055135362508d4c9cfb08e473e4ff58c42363a7efcd991fbd3fce14a81528ba300fc2e84fd390663f3e2418a4c9f433e7c3ae4f4d84fe00640914f3b9c5e1d4c3e38fa098ff1c7c1ba83f10f822aea369cf4d06b91b461a28f3a87f31b4432b86d287eb0cd410d8c7e862b0fe418a83f49f8b071c20a4cb78ce632dc7534fa787e232bc7534f538092116c0188df500ea322c7c784549cd330bc7668e689b4b00c46d24f07891202c46d3457181ea15c277ec04f1e0e28540664c678046319a76ac03108b6012403b43fb851a0fea740c1a91f89361e2c58fa6997f02f465f43cf879e3622051c00b014528d63108d868eeb0cf47a9453981d23b52072c0e51d01027e24d809e8a5f14e4297408181021dd235dc6bb090915d651a85750eba3bf27e6cd991f871f7c7994c5d9f0e1a3c26747d581863172286c1630a1a15dc3ea4fb780423ec66fd8dd48497123c1254fa78a1e3c4a7cfc7cf20113dde09e8f769f27154c5b34f7980821bec2538e3f8c8218ec15085c71c7d14a624a85289997125c01f857719953d6e7068cd199a23dfa7a5c45b0092096c2db8d071c073e1c53d84711c0531460248c509e8f117c6934f2f8916052c69e4f2d816a06026a5c2351e95206622c88188ccf0a846a5465f8046293a056c4ab0159174624785d08b7b199c2de41198cce197c26740ad99ea18841618015002e121405681191a4532267a38c889e4b009477ac48f1e413b562b08c889b0f0a347c942918522361a760ccbb07193ad61cc827c9d3b022c03d4e95802a003c03a47f1850a2f323b3cfb1026a3a6c3f880010ece3b72728c29519d536967c3845b0092167c6e74ccb9ca212ba3f5c0b31b4914a62bb84af1d8a332a0d0c15f0ae6142429487eb0fe231343c380a105aa0682731c13d1cc53a0e52481809c9b00945274e05806233a421d868f1c09392e0c080c69c9302ec12e4e4382ae355a716c51b084e3de270ec4a10092114c7c780749c271dac3e890009c0b188c2de414182de05026f6c00b087537662538ffe9adf35bc6c74dcf9f0e38147b14dc5825e37526e0c4931e65168611285a10bc536f60ad8eb093e7022c00447d5893a13643ea838c93df1a1474e49ed869e1a0c39c86a48fd31c6c7e1423f86023bbc11f41c98b321fa2032c065039227cc4f6837113dd27ce1c0837713e5330e2878e1319861ee26c7c425090e3bfa6c4c6b106b5033e017820f068a3edc6d780ce9ac704bc0424583891e3b821f7c58307dd12e625c80e501a5357e0198ef49ab30a3c04b4d538d0a1a9269cc3dd07ae1b1262ac45b18a934ae02784a508a5346624a8d2e9a13129c6a94cd98116060265fc489027a369a3fbc0250fed32f62608d40934b11b47934999812a11dc6c44995932a26641bd89a4991b032c6c54c5f8042293a624c29b02a530b62458e88982b1f742574825904a1f747b04825989a31244124bf782b6067a5fac0251f212fc627a84ae978f36643e3875b1c392ed67628f6693ef123c4fb4a098b0e2ed2003c0211412049c0038d8e976b334c6ea4bb1811e055a5c7c0f50f0b08e402d45718f0a016a128c04f094a091412885708eff1dfc0cf45719d0615c259bc17d1ff52ca63a287410d421bfc1944ae188b211aa554c6910cd111ae2db846a95470c74716405f855a0a3402f4a6f804e3b0a52dc13320260222528c29b13bd0976524825c94630e54655482b868e3f3a235c037090e10f212ec46b04ba022c518882b14b528c612e8fc708d62a824c3c51b02fa3b02235c25d06f200a424c824b16850976235855b08d609745c88aa888d709740458987146211ac0458b9114d528c624c89f78042092a4c3c25d0c8e2d045c88b3a93031624266482b9f8e29623fbc03f0fbe1f743f087c70f9e1d542198f8500b216942e3822f0c25198e2048c8c84bb09740458a6715461264010824b166d09761bc8b43004609722b8c0af05ca02a225dcd1b090e16242a18741098e1bdc334446b8c8e29ba1bcc08b14e1097624c824b8b0e3462113c33d0475017e28a814700bd022e74a808a835f36643ef808c82f31d9c3fe417394922ad20b8c7630b0e3cb2045c08b197e2e2a06ec02706f102e60008638811703740d7808b0172371c0b88b6c817303740d780b908860ab40b88bc708c2089c03c4171817220ac0188425008605cc65f82ad014e2f1c0b8816b00e2312c0ed801f045a034c33385de81bb292406e81af0ab5037625d864708d60a240138281035e02e406e849318be0ab46e2847d176a2fc4528866281bb11ac05c8043035e126414082ad014e009c2b8803101ba09741258179177a198e8098085024e2cc22b8c08b17fd11ae0d7846b0ab7191c558446b88d612ee0d7848d8c8e2d42235c1af0926191c0138b410563404c04340dd80e20374178428391a207ac46e4227808605cc62582b1091906be05c804318ba022c5b941ab89b205742ad850d02521fd43fb87770f5e089c088408b9492022a0bfc4a902fd022e0458ab2822710c42608aac8117044c141842d0cc602e40458113080e09841568f248117044c40d81ab01a2022c0898d250ae20a245b5408b8052022c24f8cbc8357044c141842d0cc6044c1308043085a02e40d58071008602e462f82ad014e3fcc0d781a51302) (q (ReplayFast.packedGroup 6 0x87c1324a1b875a1062508c7c50f9220cc3f0856f05511776712821280a7014c2ee8452941b0a4c7734a0b89560172501c64d1c723e12151c03d054528062bd8cd493f702fc4fd49fd81b6040a235c45f08d514d6204873c80bb14f429a854100b927ee4ef89e3989231ea297c4c90a5d278601f8d5d00b1276e11c8ba8856b02ac02582f5056a28ca4ddc3d70e6e0e6c20c43f383260fca351c34f0d4526e61a787391aa5045e1f28116936f19e41c2830087530ea473a49b5837a2ec24d0c6871c81267e08a80a503092676343834906211e863f987a0857b12cc15e424f874a3ada023c2611a8501161278047008a3f6a127c07300ea093c625499b892a124c54e49998a76132a4cbc255041925de6268e928f6f14242b98a1a8ccb03044ef461f8952162c0ba8d3086bb02d44ef420980f62dca0fac333196d07c60a48c7a835b265c1b789a0819f15941f480e90e0a199427540618f86002c22c873f08ee187c21d843d096636ea00cca55202e07c400c83a907560d1c4ff81c107fa326c7558209019e06b4030899a835b151c1048eab0d2201d421a84d1085212dc73b40cf83e20d1c4ff8c9b04123aac0e08019019e25dc4cc804700e9033e00c83a913fe405c20381c1075606b41ae80cf16b506b61a38019072a0ea44ff81ad07fa07c464d81f504121edc80b899d1d56276a4cece5b1b5e007c6728d5709710d764ff8019074e070480b87b706b9266e6d7807486bb0b5c1ae4999886a13324bfc42b12fd263e214842508e61524269498d8d8a35424bfc4250b8525ee1ec82e7083925e61ee872f0839091e3b98975155907c652a8019074e07c44b98347048e040c4bbc3fd1895091e017824692eb2a84148c12b153d0246016809083e30d1c0f88290912b033466c80c88523405c00c83a90756033c148420784a6081a148c29116fd1ede3438019068e1edc352484383022f6a3f8c7f115b91ede205810286bb26344c784f913150a4680b801907520eac2a3897307520eac1ca835d0a9211dc148435d89060a42123c2471ea5081e0178c9500e907c60e08102819f081c4bd4019819e00641ae821f03e235921aeccb506b91b3e42882d31099149627c886486bb0d1c72c835d0a4a0d1c6328019064610540e080cf133e0d1c6328019064610540e081c5019e13e44ce452586ba0d1c6328019064610540e287b7082e1c240d685250a4e19dc1bf86af0d9e20d441788230f620c3c34886d3108613e45018f591419210e632834700320c8c20a81ad038225fa369c3cd199d14961a38c6500320c8c20a81c1038a26e41ae8c65068e00641918415038226ea1aec34718ca0064191841503823d7c4db834718ca00641918415038a3d7c0e089b50f6e0d1c63280190646105c3848415035a033c7af85250da6282c51d83cd021a0dfc357835d0f6a20e4187866b0d9d1b4e3db8525068e319400c8323082e1c2420a81ad019e3d7c33686d30bf6070438485250cda3d5c41087e713361b3e1bf86ce8da7280450883cd021a0dfc35786d30d9d1ede6778c6500320d1c1918415038206dc0e28f5f0f6e25da2f9c895003d17b62f985ed13f917ce2f989e10bd6278a2f9c5f30bf227ea053c043014d20ae3188f1a8f6f1edc4ba45379086195208fc5fb1ead006600c8c651ebe047c20d81c5038206dc4ba8e450a6d1ede27c897883e307c40fb8276823f33ec4ff4019868e3e8400c411b8aee2eda00cc9ff024a3f741ed9019019e07043db811b023e006469f47b7824a20ac6b2812d00662662103c1250f6e081a4ddc4f91375406e23884750ad540661ec8fdca02f0d1c7d04c65868e04141a3830f0d2231946b24fa1838a040a7a9c1d5041d2796239847f0a8904b609689e5154d3c3623884529a930a2c6a445c588aa114425185c49adb0f6c0c5c18b030528662d285f5143127fe1a3810293cb04b454f8131155917b64ff85ed13c9062e0c5811a9497007413f4a19919217dc4ae40cf819e359250bc5270a4a24f23dbc5270a4a26d207fc0ff0f6e17c452547b7942e03fe2f485f71431033e1a383d7019e10540eb828b01fd0e4e0108cd4819f06dc0e081c506b20fac17e882b1bf2033c1408ab316d603441c987b7011125ee10389770a4225d2103c97b136e148c4dc40cf87ae0d1c187865d1e1a1a440eb82070036033c0824207835a06dc1a3830f07ae3f7432e8f0d023a081c08240ff868e0c3c07f86911dd9041e1a8810700d235b26fecec50719273e0978fa0902f142c40b85731bf91dfe0ad89cf0efd387670e8f52a02700ac7c84f9782be142424a85810ed61fd47cb80a0a0233e440008e68a013160409a89a48aeb12742ba41e182be078271fc041093638fa007c00f1c113b9e01680b10129379624a87c50f9231343e787e11d620e342a984ae9b0b0abc6c246d183ee1b4241dc53b09991bce33785f50d310f4e318870f07a61a6441d86f293330a4c4cc49a58982269479042c9843e0b22311c03703ae370c1458fe108ee188c101cde5040619a434982128a5b16042968ec89d3f11dc77347f98a7e0ec437346738ce63a9c74f88208d871b0c3fc41ab892e06aa801cba102be2c0a743c5611d0d13a63028cb8889b189c61c40eb99ca007c22680eb09d1210e40a88429fff07ac5a84ff786460c741324825892a20927d0c0291ac6) (ReplayFast.packedGroup 6 0x9f41cc85490f65236e38e88da8f672e34354898f0f650ba616f86a9069e105c5c6847f08e60eb42a4898f05d11ece38e889b142e2dfa174c71d1136285c3298b5a85bf2e34182877907fe1aa41a782df1e3a1c0a16fc481208a0b7c5258b8d060a1de420386a908fe109400e8011002e11e400d84271882328c751816f18e6368c08e82ed05d206dc03890210c0611923bcc71d12b104ee38f88ab120a1abc21288931cea1b4c08687b30ef204ec28f8527099a246a354c6a90e2e2e3282fc21d10a1408e81181bf038e2122811c01d0022005c00d889b0376395a354cb8d0e3e249482f9022860b2e3418286a8a0bf071c432501d86860f5c1ca841893db120423f83d71319203e2128429101d1c4e0e3841c8d531c3c3868968860b2e3480e8713208e417c7229061120219fc35489ed060a24da830c70d17190c1626a86030609417e3868942860b2e34386895f1202232c4b2832f03d618b467688090f3a0c12389c70d0e26255a80ec71f171a1c34493471f87d62e3480e871f20be24dc3048ed0a0bf1c7c4af9047128619ec49b8ed109aa179c30188cb1c8a259419a82db043624042cc81eb1dd1411e2128429208d3dae3be879887d30fa47b5505d884a10a4827c69309a54136827904ca0b7413c48f5059884a2dca82bd01f17193d4623f801b02423d4408e50558386215a829c68b20a3109421484caa09f1c9438a89588f4f007400887a7042540663929018a09b1c4c494502f8852109c817471f8e3e2e321d2c3b7003a0e92825c42b084a1a0c2e15049885610942dd85c30c163ea2823c68509a140ee34584d0931f11fc342898e98e3120400e903a87570eac63842b7890211e41ec82b6a08b00746d1504388e6004404982ed013140fe470871711bd3dee2408f7a9f6711cc008903e9ea3158c6514a1994323d4259ec4250022005c2138fb316794106212842708c540fe04c81bb01290c5e80e8b8c84870154231423d84860c5c11e42838506079c0f488faa07b325c13e49998d16266281dc39b075e09f281cc4f710d940c681888caa06f13bc48d503589de24727dfc481003a3efc20b903387ae09fa818c717119140be2af84e28beb258c2fa895aa05b1acc6a849b7865a26da815c425084e01b423250298d0617023d3c7a70415409e475871711d9409649a85fb117d34e6240847f069e34e420c5023a046255438b8956a0471c743908968a04324bc38e8936a03f407c38a872312d5407e494870f1249407680e89270e2e249280ec7230e3e25a280cc72312a9405e432871710cd313e0af8c4ea02b32e44315001926a13cc4964fdd90e613fc49a4fdb8852109c43284ff09e6211c322885c9f9f31343e790009f8317bc2f888c89f4308842f24f8190c618b443443a5874a09f27a9c8f106f624127a8c8c50bf625721bbcf4511aa0ddc4784f4586e20dbc4684f3b924a21c427b891c9e3711cc0088095075a024a6cac47300223652785c85306de215252bc66718a51f160148431198e1f141678a56903b207478f4ef98bce118442c4eef884a109c23188589da3109c21284609d77109459e4913924e24041b789129d6f24bc27684fb125a396c4394eb3927a2504755c429084e13fc27988750c8a24ea292c5251cad39de73b894d09e2220a73bc4ef09fa21da73ac893120a0dfc4934e6d84723cea07cc0d5032e03e2664c321199138c602490149c0b11dc70245a38a1e109426484c70c51125e15785a287db125c020815f013a39b41f64d7f863e0c3c5694aa1882603120bbcaa102ee04cc09b8aac8b932bdc2e48afe9a8b129c31d473f88b21cfa385c5990cb506a61ed81a9082917e638586ad1e1516a60f486750bf23d6441388210fe61f9c2d486591dc932be19c86f3195e387259cc2db04760c641fb4ad183823512550cb3915412b0e35c86e881fb02f407e4aa7863a0c7c1908e3084af095c01780791d2a0d1c1054177958605dc5538ad095872ce45614a339f82090a180c67903ce0c047778d7e85c70b8c5194e598e723e023d0c3010f4230ca649c71f05b60fc23e0c2d91d761f041fc4c839926207a1f0c5411905045608a83e1049d1b461d986d09c8306dc6a24e2586960ba420a4e218bea07b40c44e1d878e0fc2708c343074e10525dbc34d1a8a10741b68bb69b6b0ce41fb8caf0de536be10d82409aff0b347a84d5d86623d126abc527165d2276445888f03d622726a1c331060534fe0e08c5894eb035453a42298c7608a43204aa7826e2a9a698c0270512021a314ce971afd15762d085e30856007a050c509092a01fc2c08f971e6e18ac31480a11c421572691c7691c5d190e15789848b47188469189851882190a23dc58f1d650fee1fd883c830f131c68d818688a712f42834439890e14442898dbb0872132423d84831a36174c2d1801508a53316662809c99f7101c14b80bb05f5333e68d84c71ab63c522eec29303ae177467f4cb7852a0252151c23500460a8a64dc143053633aa113c21905a6089a319c21d0c6630aa632c50f1df1312624a809d1d9a3d825ecc4951f223ccc0008ed0976f1c240c4424b8046092a5d8c4891b49081e12982071d2a2f6403c4a11894e1f147e78a10808b09840618db500892a7e024845d00ed2a760188e1c94ab0a641ae4a3b807a12540128e108e071cbc3814a338696))) (q (q (ReplayFast.packedGroup 6 0x1d1472b810d0c7e218c714862f10aa2f9c1ba857316ae0f5c5f1489b819e1c2421284270e5a2194336833907ee1efc4118ef90d3121f6576839d175a109c2948baa84c7109400b801b084e1184231887d04c601bc2b1855f01d921f621284270e8a183c23043e99d660fa427e84fb12a90fa643e83e911051e8644d88770f4221d244dc89b0f4213d449e489b928e13ec49d487181d21e9e43887a7128e13fc4a6487190fa220c279887681d311fc2148479084e138c27380e90ad5204e214842701d213aa3fcc33f066e24923d9c6790cda23fa3d3c4f709ea25523d0c4f109da21f23cdc4730022024c78d8e408f1b1094213878c833b00740088017003606723c6c06f08c91de600e8011002e006c38e419d90ae395c0ce884686b71abc1e2837506b51c7e432885506721a641e2837519051c767ed8e568e331c7c0678926860b033c182896c893710ac21286830b750e761ce849b04c23bba369c5e7019e1c2421584270c221794313865489373aec213842b073a32e4431825309361b4a381c1dd183d126e2f785e910ca126c43046d381160e74213842b197211cc21280110da60b7404a8bff00122b92369c863090211e442886a98c7e18bc612439d85962134433839d063321943ba85fb103e333418c824100aa3bba18cc0cf0e1210ac21383190432086c354885110c621a461c86271e090e761658b3d047b3bbc2f3884d0022005c02a80750c12180c43088630cea08f40f481eb109e214c1ce81df1cc10e761d3839d10ae215419a83c518fd08f6775823c8d5310ac21382190436214461d88628d4b10ac212866b0cea19b42e1895c8d47033c3848935120e23cc1bd81f484830cf4120465d8c5e259a325c8131022208c666877511d6338c4b546438d3619a22e2c38506ea23ba2c9c3350b261efc27c85c5122209061208cad0ee913e619a84f88b8b0cd418c821b19260dd4487459390461e3c3ba82410436258a27cc3c506ea324a274c5e7019e1c2421584271872189c29b86ee89ab0f141ba83f0893710ac212902888f7120c778441d87ba27b220cc56f20990ff6341904887d313e475543d7829a11ea181c67f06050f360d3899e844f17ec11343a98b123192198c0490b890cae0148432862f16bc72342e98b6e281a16fc7370ff1014e2518052819f1b1c067409f8042027a0f3c49b1ef106d62518c7482771624661410d8856109c27440cf971a1c5c0678b8d060a04ec0da83dd021a079c8138317083a0c7c1a5832b05d20b7a195c42b084e179c7e085e312c50ba609d810d20b20ba45c64317827621940f380cf0603120400e82b683cf04ec06781e705ce21920f3c13b171a043482c81e705d3015480b823f819a3cb406541e78276033c5c68305036a0f74086841d068623fc33c8427085630ec4b1834b2062086c1a688831f820cac20d836d1992006c11f81e7207e383c1cb889f12221abc6ae879b0f621b4c4589017014a35b216fc13b019e2e3418281b507ba043420e834311fe0d34441834b20620cac20d836d05a60864120878d0f3a357215bc2ed04f106d638b896a8277033c1a7810d060a10ac213813b1a72106419183dd07ae0adc6a88e45120624542f2866b0d060dec49c84d5036904ee067834f021a0c14240801d06da04ec76884d50c06182472286a50cd619740da83dd12f2190c38142838506231445c81ed116d06d6466896712c2240c197819183d61e8209dc30512720db409d80cf069e043482c83dd12f2064416f90431e36023c784897b0f4e412c0da8b530b4e24c216fc10d019e04ec1b6834f12f2064416f8859021a033c1a789790276411c23f8473002e11e44bd80c505da02bc2b183e90b2619742a586a30752179c0dac8d711ca22fc0da88f285bf0d3c82c8011002e01dc04580751cb23914510897b05da1a0c10685e705be235c03d88bf03d22b2a16fc8e9118a237447d81b5865e0c020c8c2ef10b104ee5c69021019e0d3c6a9810d171a0c143bc83dd08320074008813b032232941d3860f0c12083c4ce41918e3a23e209dc2fd021a033c1a78b8d060a1de41ee847f08e6150c38e8b7f142e226c50d88db0f4e412c5a981ed12a5033e18b871f019e23c433c8b8d12323b4426a86090bce180c45e892112460cbc0f5821b0b323ba43258e38819f1c7c7228925019e24744079036819f10a421583050e3e24a416f8c971c8a24945c68719123e06d444984270abe033c12f88ab0276064443842df8e3e04347228925171a1c6448f81b508fe11cc349854b0b2d06d638f8305125206d448d8925205e40d20dac425085214f4827410d8e3e04345c681b50e3a247a0dac10d0e3e1aa48238305125240bc48e9055123613c4438410d8d5211fc23982df208e06fc0e3854b05d204341828868821b0ff41b681bf0036411c0e281c7036a0d3c00b902f01da0ca410b833110aa39140864331890200741cb8f391d45043600d847f023a0cc4454888f11ea04346ab4331803611fc08e83cd0f66149c43a8331115d1ece597810d10950f36444886b06630f3419880d518ae3572174c1bf0036004423981c7012611fc0da811d0ade04b481142df8d520c1423f842908f2109c16f832507ba0f6c1eb89ed07fa256448a88b50ad61a1c275890312a20dec7c942df85be1aa41a78417090211fc239801d05d2) (ReplayFast.packedGroup 6 0xe9c03782e310b61a2c1bf8011003a005c00d90510a76395c1b18413063a3efa1b1c01d0036004400b836300dd104e1d3806f05c6216c345837f171a105c1a7902d10ca1c4443443a798e201ba1bfc47300220e9c04982e300de10ac214837f0826102442d88490d160f3e334847f00361ae436a8121156d0dfe03783cf0d1640b41bf43e5884a10a44cc43cf85c6216a1d3c06f05c61094214885b0d1615042694191885610a40c88a19073a1a2464e439d8856109c0fb85de85c701bc215801d002210a400b801b05c62e341ce86b3074e395c39086690d0221921d3c06f073a289c42e86b3085610a4334868109de21921cec2e306ff2e3403788690e1e3cc443242e380de0074008801700361cdc39a8524837f06fc17143638e6e1cd438e432f8c62197218ccea517d108f62a785550aa222cc409894e837f153c2a8881310b901be037831880eb201c3168cec80df01d473281bf00de08f44334319837e0c62131c20504c506fe037884d10ce033c384807500de07b41a1839d08fe11cc00880170d9e0b5c1ec884f1c220e9c756886104e62dac33a885506fe1abc42490231cbe3a0472081bf10b6212c03888470a86148419d8a890d9608cc53a883880eb01bc426807510ca0d8c4338853065e179c0678709079e0b5c42786cf04e621543578672879f0d8c037884d05ae213c367885310ce0dec1398854838b071462c436380ea0c66037884d0632219a114c01d002208441144361987609fa197c06f167906467e088c70bf6258a054c0a9122501d60378191065e1a0c008801700ea01c43048a1c865f064475d860910b108a61418bc483230644037801d002208441ce8bc500de0d6a0c8c06f003a0044108847303220db41ce81ed069e32c41828739045226a40498e81065e0d6e426885303d62182197c47f08f215ac00b801d0022006c5e788691cae0b8e2aa884a845301bc00e8011042211cc1ce860a83ef1204008801708f2006c21382290aba18ea0f6c84d05b6215a0c8c06f084a004400b84271dde01d4230860910ce180c426885310c2218c19786790321062665c85f4815710ac2148aa880df01bc2398011196e01bc0fb835b068a02ac1e184270856219c06783530e7a30ec0c486a503da09cc43288630bde0b8a0f6c125084e10ac0558867019e07dc1ad83530e7a30ec1a2839d10ae109442785e310a60b640f68bdb13222b3a1adc06f06da219c06781f703121c24055821f05420e7424084730856109400e80110852109c133835b012a215c42782d904fa0d8c1b08bdf17b62b3c5ca83590cd20604247869b1616219408789cf06721f021adc06f06da07dc0c48867019e1c24055827310ae2154357835b0f6a20e455d86cd10c20884352406f831202ac10f839d079e01bc13343cf96d607dc0c4886701560e742398011068a02a4139809501ce099646a838511a101be5b581f70312219c055839d0c8609cc1e7806f1cc202a62e28f5280df11e400b80a90156087c1ce818904ca219c06781f70e7a0f9c19482c90df6006c2148017084e138c076806f1aca171448c42e3819e1c2417143cf873a02ac10f81890c8609942f3886703ee004400b83e51c9e183c1e7464388e60044305c09501ce213a1e7c6a50c150b8e38f885683ef02ac1ce818910ce087c1a5826705c60f642398011002e07dc0498f1b0f36049420a80732046183c7ed41f78bce033c38481f7053e0db41d3839710a6215433c86af0d9a19cc41788650f621cbc1e7886883ef179c067848108560074214884f04fa039c1b1839510a607dc321886483ef033c384838f1d4e2dac410840b16860e641b087e710920fe409a89748313219c06787090856109c0ef81f7044207ec0ff8865109e214c1c781890bce17bc80a45e390ae219442988630bde1fa20fbc867019e02ac21584270da6178c0fb810d18761cf20fbc1df019e1c242158429108e215c4308863066e19d461988050fb61fcc3a78821106e26dc379885310ca1a1c0fb8669109e1aac77245e38156087c1ce84250bc63e7437ec18117b61be63268c008bc702ac433821f0856109c37e86f90bc51bf60678481003a004400b8479003618ec39787310e391b4e36986f984b63bba369c78d10b1182e42b80cf0e1209cc38f45f58bea17a42f7895c8c0f1ac424dca2f1d4d02ae23c8481015619040c9886710d22144431870d19c6210440588231eba218411088650bde3a9c42981ff04c71a444bf42218c16126a055c0ab07ba1c6437f82630e5a219c110885684c702ac215842907ba1c6437c86690dfa219c43e88508157219c06780ab0e621cbc3bc41938856109c7d040ab90ce033c1ce8481003a004400b84790036215c42882d50156064c110810d0e5a18fc4318e570c5e15e45f3422190a20b541e380cf0e1212042158479084e2194336833904c618fc11085e30bce181c30086991e9e1b4a131c3390cda033c3848e2910aa0dd463f83f110c21efc7c7882310c617bc34c4193884a215c067842b08521bec37b866910fa1cb42b1855f10ca212c42e819310924014277885a8157219c06780ab04c6216243ec85705aa033c1ce847f08e60074008801700361d1472b810d0d0a218c2a1885b0c5e14845f140ab90a2215c16a83c7019e11e400b80ab073a120423f8473003a004400d887d1136)) (q (ReplayFast.packedGroup 6 0x15bc067870d0d5a088439c8931123219d41e58f05107e1f6c3f38c330d9a1b2c015838b134901d645f8075126a02ac49b80cf0e121ce4396891912720b6c1e581f7073a24cc31685f10a6e3c120fbc075126a02ac49b80cf0e722464396893907961ab445f82db066a1c240fb8c930f76333467186ef11ca18b4274893283ef22fc055893700ea24d4067873912321cb449c86ad079607dc47982db0ade01bc240801d0022005c23c801b084e0db41c4838b1cc2235c2f98205011e1854274864111ca18c45738fe9181907de19a8679070a1ef464940ab80ea24d40378481003a1ccc5c681ff12721c5448c81c7069e25ec4dd827e80eb22fc037801d00221a5c2fd80ab0c3224c40fb893700ea2e34391870f123224e40e383dd075608ee47982111ffd01d638487291eb224e41ce881f00ea24ca0fbc9310bf615bc21380cf0e2e1dd44138c0b102a07dc398891905b616a432a8be911ae126466b828f15c907de49c839d03ee24cc3168c24815702ac5c680cf0e1e24dc49c81ed8d1240b2055c8bf0e1202ac48c87370e6224dc49c866d0eea1ab440f8821199a1f9c67188e507b201bc17389370d9a01bc0e38011002e0db45688077047d02ae38488bf067a17ec215842905b602ac49b86890e5224e41e58191105232a41f886690daa0db434481ed11e6098c56188d706e2241a0f6c36d0d120dbc561890683231a6433883e5125502ae1f5833d0d2e10ac21486c70eea1cf441088290f3a32a427c89070d7e325c055868f11e624ac1c283028313227c1c188fe8127179c21584270d1206240c8406f81262e34171806f10ae07b4391886503ff1a0481641ed81262e3417188570e2a21a2049c09300de10ac21487090e661ca420981ed0b8e0b7419c82f90d1a0bec0ff88691f020f2c18683f10cd21aac35c86ef10aa21041b88823109e0e9c11d41ff8b8e10ac21285e71f8217d40ff85c0861b1eec66687bf1046104c1e582dd067207b438486990cae18b437742fb85f2104c03782e306190be6049806f0e5221a416e81ed0b8e104c049806f0e521c241e582f90a4a0cdc35888531f0217bc24d42f985ba07b438482f910a60bec42088230bde3a9a17dc41307960b7419c81ed0b8e024c03787290e123e0442a85ef0dde3a9c7d38659103e0e04403884f0b9e09cc82f42f988260f2c16e81ed0b8e024c03787330e12214c19c842b084a0dbc4008fa70f7e179c2fa879f0d1217040ef8f3e85bb024c037873310c907b6049806f0e6607b4432429f8d1a19a20f6c2f9053e218c17d81ed0826024c03787290e1210ac214886910a621341e58ea7148e209c1c08f0b0f22213c35c82730cd22144344835b044d07b617d81ed0826024c03787290e121204215842908f2064c30086410dba0b744298861109e0e0471042dd882609cc16e8f0b16ad07b6209809300de1ca438482e303da14940c9833710d2214c31383c50c0d0c360f686d10a490bee049806f0e52104c346842b085219a435c855d0d561c2421382fb103e3334434882b0dde113442842fb80de1a3421584290cd21b5420983390e12109434c867113ba216a14fc09300de1ca414f42f9812601bc39485e7053f0e744314093803a004400b801b1cae0dfc0498b8c837f0e04469409380de024c36a819d8db6354204ac0e920a61e82049c19d037e007400d8011002e395c2398095012601bc14f88531e061b440388eee853f0b8c42b806f002211cc04a8093076e0be47ed8681053d0be6037801108e6025404983b7074a0cda14fc2e310ae01bc215842916ae19a41b786b910a906fe171885700de0044239819d012a024c1db87970ef23984340885315860e9442a419d85c601bc2158429053e215c3bc86810a822e3433486dd0d7221541d2885306920c340df82fb033a08ee1318860837f09541298eba833b10a403787790d0215045c6842b05961b74393886905c6215c33486ab07961ae442a83a510a60d2418681df003a006c00880171cae06fc3788845195221043c7884d05f20cd42fb8c3d07ee08ec425819d042e045a20bc42b084e20ac37788e30c4e18b461c88fc874b0dbc5b5429f85c60a7c42b4363958609f214fc36300de134c1db8b6b06c6134c2a083a5031e0a7c19b806f076e215435c81151586367c425868110c20f246da8864866f215413982d510a10a7e1b7841700de0d8c26983b70dd21acc2a0806f06c6134c1db829f03be0dbc1d2818f003a004400b801b1cae21a40df88531d5e3c0c368826310822114423884d10c21e3c65483370bee2ce2269c541171a01bc21584290a4a1b742e2868d1586134a2e2c525085215045c6806f08561b745ab83a5031e0d8c00e80111e8a171434083fd1586084c07388d28b8b149421482e3171a01bc21586dd16ae3d1400e80110e8640b434482130b8a039c46e85df079236d22efc8d3022a229a2e2c8ff0702237a2aec3cb078a24522aad019123e1c84492454186fe217a20cc41920b5149616c884e89a72d5c427837110a90e961b1806f02ae12041d2441780de1a34429436380de0d8c20b868b0d020fa220bc41705c60d8c0e8806f10920f3e21584290dba0f3a20bc85f06fe2e32209c2e310ad0e9e33785eb0d310dfe171872510ad0d8e037801d0022005c00d8e571cb6414c42e84ed10b50c76096889685c7) (ReplayFast.packedGroup 6 0x32c7fb8099027a3ecc12781bf16d502ae186801104fe1acc14f801d05ba0064083860d042601bc0368473015606045ab8e4b01963fdc04c813d1f66093c0df40ab80de120400e80aa837f0ddc48281bf11dd0c3600c82dd020e183c037806d04fe10ac214830d05de155436e8b8c861b01bc23980110302392c06581490131041e0ff827f0d660a7c7d4830105ba1204215801d084e041c3094301885610947f3427f85ba179c0378481003a005c23c8333011e0c0472582e104fe0454057800915650c060378333061a1acc1f083010e4e1ca419e801886670c3418087270e5200640378425084e0ccc3458463067b01ac1f4433987060dbc44841898312249219bc8f512120e9448d43338e521acc23f8473084a10a437484d10a890c361808303885610a436e430183fe0b74359801900de1204215801d084e0c0417e806d06060e8c18686e30d120d84309430d885610a436c43038d660a7c03784810856007400884270dca1b9c34586890c2626a461d808f04fe27947a88c4086032e3400c806f05da155403782e1090210ac212801d0852109c23180c30b2e1b6429f8f510fdd0bf6820801885f701bc17cc425084e0b8e035846285bb0064037902b03fe07b450c8b888593120400e903c84cb01bc240801d0d722254170827e821b0994493810d11e10996132890107022382132c38904c907a61cb81e8856f01bc39e873b083a3f1211dc47f085211e42138fe284430c7c1918fc4843f11fc239854b113e365412341f78aaa1d0c5c641e9873202620c9c8c903ea22e20c8c06f0e261c62086c2fd071e0992083cc3b04f102ae1728278812706f47804075814a09e200cc075125e006448c8725171a024c3a087430d0210ac21486dd0cd21ae436a8907074a23cc6778094812702ac00c8075125e24643928b8d01261d1449b842b084a10a408382210d0616ec82588bf192e179c2fe81df066a241c49984d5043639743df41078156024c00c8075125e24643928b8d0e8a24dc215801d002210a421389310cea043445f83350bee041c0c88933187623941e38c7f120e325c343869b0475064649888bf0bee01bc24084790b8e166410d86151dd207a446b82e10d522392086c0930156006403a892f12321c945c6874500de043449985e9020e0b944728f5d0c5e201c4088654820f10ac214842703022fa45ef8b0b0d3619a429486f717c902ae049801900ea24bc48c8725171a1d14215842905960b6c16a88bf11ca0f9c0c082c90dea19a43428eb71255024e00c891900ea24bc3928b8d0e4e24d419c842b003a00442148017003640b436e86890d1a024c49888f31d4e2084414879d195219f446b83a5120e09cc47282d5195e30f41c188ad022a17ca00cc075125e0064055810680d301a403740e185ce0ada055c72b205a2e34340872112690066037801900d30b9c0c84019815624dc06781070852109c00c86fb09c5006649b80cf020e0064472872f126a109c2158c3b126617bc034821f0c2e0c62034c1811f39006649b80cf020e1cbc1ee8075125e01bc00c8ad11fb9006649b80cf020e1cbc03a892f08163f740558937019e041c397893500ea11cc1ee892f08fe109c0778dcb01c201a44958543003222fc812852111e60b4c10c8bdd176e07ac120803f086d0646180806e815724dc06781070e5e01d4055406980de0bbc03481c1047d041e03a8939125e03a4496855108fe11e42b3806f09ea161c43981c1177502ae800892e80eb01d40558935020e064419c833f0666246443988f3101e006449580e109de24b20c8c93512721c3c5c682dd00de064448c82ef038e1cdc1a589370cda1ab434c881f104233343f38ce311ca0f6420a836d0d99064649a89390e1e2e3416e83eb0e7a064440f8829100e1ec465481f705c6241c35c8193053e23ca0c9c2e3120e1ae41b6893909020074008801708f2006c1c183810be6235c29f82731b3e19044728931032618cc499429f885610a414f42e386de0dc447986d111ad07de1e5870f07e20b5416c88e511ae09cc6c48906820f01d4055893505ba07dc38487290e6224dc48c866d06721a6441088290f3a32a417182f9020e0d141a888f310e60e146ae42f980de00740088017003606f40d985f3115a0e2c1f942e380de0b2c17582e511ae23941c48e1c85bb10ac21385e70bde32e4499410780ea02ac49a81f70e6224640378481085611e421382e300d2041c65c8a251266087c2f7863f11ca0b543178bea820f0b8c03a80ab126a07dc39489370e62246433683390e12179c34c882105ba20a465487e700de01a4213810711ae0e2416c831507f22f7c53e87f71f49041e03781fb020d0b7649a866d0672179c34c8827102a0b72171c0ab126a01d40fb873112320ce439489370cda1c24171892b05f2179c34c8827102a0b74055893500ea07dc39489370cda1cc448c83390e12179c34c8829195210ac214868f192e241c26a82d911ae098c35142f9926e19b42158425084e32e449985ef0d32207c41388070fe60be461f893085f3109c2158cb912663d7461988e503be3f22171c87309fa24d216ec42b084e179c3088c3b0326239431382d50ca907de0378b8d0e46246417781c70696329a055c0ab12721cb406781ff126d02ae03a8353015624dc3998c62815701d408689330c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc0e3823f00da2254699809500de01ac18287390032071c23f8473024a152c2c88895020e17fc34a8d9500d6107403783050e72071c0c0801b056e3544190851d030608ea083c09500de01ac1828739003204942398011038e225404c823f00da060423f854b0bce12042158425003a11e40d9863b0b86041c3358115044204247ce9032822b0254037806b060a1ce409281c70e1211fc00d836d072e064c090821f1eae07d44108903120223d43f385f8821301bc04a81c700d6164424084790c7610541108177064202c411d8f9d02b2042419788ed0a4e239a084cbd915fd041e035847f08e604942a580fd9fca2d6a04ac01900de0be404a40af913e21ac27e8896812b01ac23f84730a8602541f440ab864235c204ac06b060a109421390410156025434d8460812b01ac820806f00da0254057834f090211fc20e8415112a2634239801103d102be037801d00220bb405f808b07fa084c141807b159502ae182806f08fe006c05e840b037606c408e812d063a408c27d886a812b120423f86871aa21b141ca89a081270b6c1fa40758c120062035c09300ea01ac04a84191719025600c809300ea01ac0fb806f208202bc36a80aa80d701ac04a806f0376006403682ef047d01ae037809503760ec407e82cb08361cd403a8093003208fc037806b10e103f604a83b100de06ec03a809300321204215801d002211e4213806908361cd444a823f0302023c07e8107082a0c7c1a1820b06022c1c5e18a191c7e07945a8410783be0c0479e828281fb01bc03581f708fe10a423c8427064a0f6c2b584eb0f4d03e644582d31119025603a84250852025481d89e4812b00640378425084e0b8c03a80930129032627b8898815701ac04a40758126006423f842b084a005c00d842700ea1a341f28ff901560ecc0648107061e0c4c18f8205053e1ae436a812101f206240c08463036603f42f28109063903e608380751ff202ac1d9868d062611cc69e847f0036041c03a80191ff202ac1d9868d07ca0bec14f86b90242032436a83cf01f20c72083c0751ff202ac03781bd011e099414f40c980ea3fe405583b319662e3403a8ff901260d0c80f40ab8032024c03a80ab00360bec00883e5196a11cc04c847f203e2e34064829f0d721b54090831d025a03e643584fd113d032603a8cb50126407c1818b8c815701d4346853f076a120400e836280eb0064212842708c601d429f806f037a006417d809308fe10ac212801b084e0154036846120a6165c2c885e70e121cdc399830302a6055c4da8fa9015602c4091823b0d720c9c6a883010cd6184c14185e5021221d44a0891b11821fe416d8a3281570064037806d00ea14fc0de84250b2e0c0c4da8fa90e6e10ac08a8fe7020d01d600c82fb084a109c05580c900ea1ae441d8897111e224c435867f06720cb46a187a30e9a410402a80f909e22224743889880eb032403a8473002206740df8b8d0dae1b540968099051e2c9c5ab813116b506fe00c80ab0126120423c901f0c923b44301863b1715067606480750ca62e3436b86d503172ccc5b5813116fd03260558093015e032482b4107803a004410881bf05062d22064c1070156024c00c842b085203246a886dd0d161b6c19b904119b204262408479084e042471f8e54819302bc0838019085610942148427033a0c9c1918d510dba1a2436d846300ea024c00c801b19b203240c5823b0b210326037806d0e12062405e81b3025a38ac064419d8856109c2f280af033a1a246a8419d83660062083c07501260064240842b003a11e421380af020e2e340ce864104f20e8c1b583231aa2179434481b380de1094213846108c601b4309419d885610a41ef86dd06d506260378425084e030c2314107815e02ac049901e80eb02ac049847f0036048435c80af00ea067482b407580360064037847f023a06cc04980ab02421ae403a82730746041c05781ed047e01ac03684731a7a0c04561901f143219ac064806f0366109c74385911e76153c4e38b6b03120e0c48183d311c507b644a806e820f02bc037848108e600441758dc31d1a407c1808b8d019206740bb40c99432223c44f888b113a22347538cad044d01d623f801b02421ae4057806f023a06cc2408473085600740088429084e026406480751aa21b7434486db042609e46d1817705ca30e42f6889d0c262d4203ac4730022026423f801b023a01bc240801d00e9032623f801b02421ae405780ab0126415a03ac075019102be3408d50815701bc240847f003a006c0e38737015e02ac090839b04f20b9c20d40ab80de071c39b80ab015f0ebc23340ab80de071c2b7801908e610940088427013222541778fa906020a0c055808b08c502ae0378895084e01ec083409380de11cc00e8011002e11e421386b3053e0b742f3827f015615bc3948c450126071c16f80991ea207b444a821305de0b9c14180af0012041e5648a9915722b040ad8ffc812702ac622872904fe1acc14f801b01260db40df86e7188214fc3754093803202ac0ff87290d6609fc16e829f00de1204212801d084e2dac083868901260ee4751827908c601b431b409381561ca404941078d660a7c2158429192e3d547874093812601ba055c27f05ba1acc14f801900de11cc00e8011020e01b43068213061a02ac16581811c96) (q (ReplayFast.packedGroup 6 0x2aec41a865b096202ba00dc06900d6004438c80750d361094214801b01520074057c4d1118102a600d80110132246a00ec01b00d201ac008871900ea1a6c21284290152134400e40a9866a02bc06c842b00d6004438c806900ea1a6c21480a90e82325c00c86030e12354435580e101d20dd406784d50cea3d0a067c3c9002e01ac00887190e12254c067895a81d30f2403580110e321c244b280cf12ad03861e480d900d6004438c8709121a243c067c19907e902be034806b00221c6403a8429084e02bc271842b0d3602a43a08c97002e24744a788c31292242c16d83c9066a31fa057c01100d61c64054874100d201d434d86f71aa102a600d806900d6004438c80750d36179c38484250852109c39680190c060bec82080551aa202bc35583d50152138c2a785890de2132c42088c1003a246c49f878f066a36ba054c06b00221c6403a872d00d2033c00c860305f6410402a80af07aa179c384891d1186252c0548876819f01ac008871900ea1cb423f847902b2135c2b6856f00d2120421380192082336430182fb00aa18ec0578557180e308458c86311df60aa2057c0690bce01ac00887190e1224a44668967110e0f24054c2db0436065c35b401b8152006c049c06b00221c6403a872d0ade10a421384c10126138c2c48019208233646028b151bfa0aa2049c4c3097e130403a8069002e01ac00887190e12253c4a489510d5a00643658603106a1c2c4a5401b815212f40ac806900d6004438c80750d3611cc384847f085610a400d842700321d042a18603192e048c2608b9f1aa21bdc2718c13123a230c4a5816102ba059404940a9898212c425e815900d201ac008871900ea1a6c00b80a90e5a006430182fb1aa21aac27884c310da2204443887f015718b40e440a989ae01ac239847f08f2109c2a18569180a1364609409980d201ac008871900ea1a6c083409585f6006203ac01900d6004438c87450e7a40bc17d856f00ea025404c82a90fbe1f1c73b8430813301a403a8095002e184c2e3806b00221c643a2856f0002123c1548ec5088d025600c806b00221c643a2873d205e0bec2b7806f084e2a0c66c8b11092a0e1c3ef87dd0f8e31340558e770862336c0008adb18c202fc16a8bde80eb109c00c84250485005e21580170d1e10a403a8c97084a01a42f3806b00221c64213801905f6118c30686090bfe01543a2902f012a02ac0548099119102ae0088f3a81530b6c2c9409580d6038203ac06900d6004438c80750e79007616d891a802f005c131842b00d6004438c80690032182439e8429002e1a44164401780d60064008871900d218243a2873d205e0bec2ff860d06ae025400e8017015209cc0868b6a802f01ac008871900d2006430685ff0c121d1439e82fb205e0d5c04a801d07c6006c2f38425002e109c2c4856308c603b402a8329042e09cc24f89431282230446c82d7048100761f18481003a005c23c801b0c7e08b464c8e2881530f8c35f806b205e0044037848108f21c1c31f80a9079a0f0a054c01905f6005c00d80ed12dd025604a806b00221c6403480190c121d140378481003a2dac1dd83bd011e06f444a82e113090256008806b015101a6212842708c20062008c06b012a01a423f8473084a00442a484cc80231204035806902121a3c04a80af01d2033c07c873b07ba01bc00e801110060074008806f0376120475a806f084e2b440558cc10f4d004603781bb00220bb41d6808f1c4a26a2084c069020f109421484d081f3411c03440e9812a01a4035848108fe0074008847912ae03e44b48685069e00646a98f4113b21cbc35380af12ca232c074896d0ace18ec3048901042208f4316895f03d62f4207cc06b012a255c2148427020e253c32280f8820f025403584f312ad03e627f8884819310a4213856509c502be23f84731cbe152482e4099a072230a04ac069101e01ac03489b900321094213806f08c601b417d8095019e1ecc38487310132240c43788b911fe1ab408f84f7103e23dc6668539082e0f54454409980d601a44dc8019084a109c037846108c601540368095019e1cc42f380af071e026416582e705da233c46f88b704320902057c0cf0e121ecc17d80af12d6220c3568d5d0e9e20e436640af819e1c24212842708c2179c75388210fce133428f83f8813301ac03489b90032109c037809505f6071c1b68391071e02ac660809900de227c46f808f1129026621284cd0a7a03244354095884a109c17d89b9085225a444284f7129e40bc2718981060901a6035809507ba026403480af0e62071481780cf01c3253c4b484f7110902be04c83e90032275c0374099812a01ac0378481003a038439780cf12860d3c1ee806f032234fc44284fb12ad02562128427003211840358305012a1ce400c806f038e01a411f806d0302225404c82fb0ade12040088479084e03e41ec80af011e041c24f8589029e08845b584151f3a0d0c31d8d470bfe0a0c1148bcf17522f2c1f68b08820f236446082d716b903e60358305012a1ce400c806f038e01a411f806d112a02642f387091ef6023c44588a31142223407c864b0c62195204cc09500de01ac18281c708fe11cc092854b013210248218176813311fc0358473024a152c04a806f038e004444a80990b22041c708832507b608ea083c0950032) (ReplayFast.packedGroup 6 0x3d47b3805b15c608bc0bf82650df6184c31e86a11b250996574859707de261c1484263828601cc079818115a9085e28d8e7281fb117c07e41f3828601cc0798aac82ef03d422940f3968603cc5bf848f02ee3b22079cd5515f901667d287e10eaa1f743e787df0f8e160401f80f3004a28fc7c2843300b213147e540b183022fe2039c14300e62acc0588b891e8e2e4464640b1816207cc5c48b4314e22dcc12d8fa50fbe1f1c67f85a5098210ba0f9c0b11686306c58a8a890c9a2f8405f84110f2e1f7423b8c4d14ad02c65a18fc716e501ce0a180b1042e01cc0f98ae5006e16dc1318a5c83e72d0c0f981430162085c01f8fa50fba1f3c31c8aae80e7050c058821700e502e605c8f2080e701cc56a41f3828602c410b8adf04ba07ca10bc21709122954132827104f2283454842799e8e09ce3268a7c84e3099410b8c251e8e2a4a132cb4304ca3e943ee87cf1ece2e1210bc265168609c410b8b7284e309c41028c0084e309c45da8fa484e33f1c5fe426597020974132426388be010c12d80fd94f601dc6808f5f1ad502c60a18ab3049e02c45ff8a55063102c65a18587049e12a424780fd04e2122413184af14fe1f8c0588ea11a52010c3c38b9b02b238540958e7884e309c47a38a7084e3283453f40fd968603d45b985b714aa03f47d287e10eaa345a132c64d17c1098e2448bf8849f2d0c7e38204847f12ac0e2423d8956121c11f414380ce2aca039c21715cd019e0a1806700e5047e28a81c480cf08f45a18263047a122c5a18b5300ce307c58e8e7f023e2a42033c24f16e62bf42558066823f02c408f8ee6845708ac53f424f9686093c11e8263808239a45c2425983022bf2127ce8315f9090e05f8da68483028c689423f8a1e071211ec48b045318840d841f784523e62039c14309162d0c0398b8b16a608cc74481f714e108ce3268b5c845b08b453841f7804607da114cecd1b7901ce5a9822904662bf411e8b73006a29c4058807308be2e2211ec48b04773b9c5384233840a2bf2114c24b1685085e12e8180840b336410281808287050c5594091817e02420d0ccd915dd050e5bf8217168608a40a181a1091208b67448b5c83432094244864d034230945d181bf0e050686244848f08be28dc4f485ad0b6612f4119823b034204dc116423b88be122451b85ad0b6608cc326823a846716044f484bd047a19340ee8232847b36f474c8d4084671224119423b89122e2c0df8b8484672e941128ba082872dfc119822881230a6c0a1809084672d4c8098b7284532dfc10b822904662c74058808b00862fa467a8ea484672d0c2c08afd08be00b40588043135616440bf8cf0845b327c5b5422996fe085c113848f04523eec115cb0f01162f6a114c229030e358458742298c9a2c7c66c8c00844f2c2466c8bc8844b129c0e2819d0969088e23289ac8443326c0a180cb18f5085e5a1821714e1087e5248af4842f092c5a9421382b23c8c65d8eb084233f1c538420f9492298a106ca63040b097454940f3807e00942e88f8500b203cc21941ff947e319c7cf875083ef09647e7875083eb0b0c13c41f3959a193456f41f1894e06720f6c48f140107ae2bb8cd483d3129c247808719aa1d742b78fd283cb129c0e2413b827610ea008c0110c51076600889fc81b7004406d40eb802203aa0e4c0110c6907160088d34837f004463541b380221ad20d8c0111dfd06760088e96833300440f941978022121200fc011003d064e2db82c48323168431f41898c8e00220c3c02b1de9060e26485b3136105de3ee8c4d1b2d059662687dd1efd05862bd8d751efd057e31081e682af1b242bf8cf9070d053e3288bbc8037058c00d40a78d8609f2039c011008601cc6788d7b01b609c40534123898215ec79341218022367424384ab087a10ec2d88a0b0a5e061a08fc2950159045614d82c0821b1f445e387d6821311a44f441079f9e1f7207cc07f004600fc24784230fbe1f743f08c4d0f9e1d546298eb11f0a3c8c02c821d07a2036411b874b0f5a1dec40685cf0b3611bc79b850b02cd03b62878ee281d316dc2ee40e197e23c8a067cd55191903263268bbe815f08cc50140ab8df63512054c647168102862cb847a81333b1c7b94067802212240338d350a26144468d8dbb099226c204ac20f041a0764349866881271a4c1a2831080eb1a3c6c1406f816607c2036c011044a08ac00f406b80220f9c111406980221af435d8704803b00844f04019826a313a00bc15f0141004682c801100de0bf403680188023006403782f9002201ac38c80170e8201a403a869b0852109c6a886f709c602643d0401b8ae63ff200bc01b00d201ac008871900ea1a6c34b8481084a10a423c84270ade1cb400b84bd0996162400c904119b2180c31d87fb095e1f7c3ee87e10f8e31343e984310a02000404e8b1109b22c6200bc09500d6004438c80750e5a00740348017012621cc442888710fe21d430186ad0cee12fc0558880812701ac008871900ea1cb42b7801b00d2120423c84270126251400c86032082336431d893f0c5a2c7c7fe8c0c812713c4049401d8036109c452801d1d0e230c04c88c100320bec278886c803b01ac4658017118a19d400d88a5002222f4034871900ea1a6c384842b084a10a400c87410c06325c06488c71176230c2cc86af06ea))) (q (q (ReplayFast.packedGroup 6 0x1b542a4407380e62d4c53881f316b901ce00d80b9028a026c63d80cb0082122c221807316a629c45ae8b851bfe319a039c1410362162c0b780e519cd01be0588b148037006c5bf4059818204f470b401b80de0424041848f00b2336400d8b4300e63b243ee8c4d0f9e2bf424780ce80b301645b9401b821201bc05e801b027a37e2037c05916e63c9453840598106016403780731686042424480ad091e160425787dd0f9e3134067c04118c205ec1508d4f171501be65f806e80b3042404180cf0532199402c8a55091e0a643328b430b0212bc3ee87cf08863c44225818a819f0424107801b02ee033c5224217817e1e5a107c1090172020c0398177827a3a3a084c20f02ee0424141420f82ee099410741778212123c0bb822d042e083c14f8b431d921f7c3e38fa3043d085e1168177021202e4041848f04762d0c0398ec915de022c10b422d82ee042410786510355085e1168a66841f02e404180730f96042457e4177821205dc5a98217041e0ade0458afc841f123c05c82b716863b243f08755191e083a15bc13d018231ea10bc17702120adc57e8d61042d0ade5a98177091e0a7c5a18ec90fc21d54647865114d10a7e08480b90f962bf211dc7cb15dd05de05c8109010601cc09e8c7b018232fc3e5848f1ed205fa084cb7f010604240398b43008202e42478c491d9239a432387dd0f9e0e345c5815909ae05dc5c2422d94a62d2a084cb7f0212123c1168fbb16a508b605c813d018231ec5b942178ca23ee2084cb5d1f7a2ebc31380b9031e04241168489037e085c5bf422d82122dfc108cf2516e50426084847108ee2d7405c8653149a1f740fecb7f171a3dcc6f18b84821302e47318a7081fb367430e85b7199e110205cc0b9166503a626b80ec817307f4074810901fa01bc245822d017236f43b687550f5e323c0bd8b531e222e2a0fbc64715fd03a6084818f0106050c0fb81fd1f1202fc07441fd81fa2d720fbc06f021207dc245818f0106050c3cb80bf04222dca0fbc0fd035607dc08441ab90862c2a084cb4300de052c07e848b1ab22d7207ec1090476015407e829f0356191c5c582cb019d06ae02a80e980de382c5b5803508862d0c2458b33171203a42db84410b0e06ac6b78b8481fb01bc14f823b0212122c07e82cb03f903f60198055059603f211dc23b16650a7e084806684770a7c084806f0916019c149823b15f9019e041865100cd0a7e0848b431b7a1dbc69d815b00de020c32881431c160b1c5b5429d89ae29cc6d58a6c82132ccc037814b0916042469e87eb1b52122c57e8a7116a60a8c2868b8b052308a45c2424b897a00e4789410980de052c2458d3d059604240fec18116e5042657e806f1b5204245388b5303e70a8c5c5410980de36a4245848f0c4206c45388b7316a62e1401282351b7101be5bf801b810601bc00d824b168601cc4fd82910212123c76487dd189a07f43238f1103e50426037801b0496123c2218b431d921f7c3f6808300e6179c2c089fb02110a4605a89e306b9092e00d8df700dd006e00d8b7283fb29941258b248317172452f415f97ca057c5f641498b022d0a059c1491ca102b65068afc80df2d74328806f015a020c039801b16e62bf40598d8a815b2ccc00d8b730a1612245c485b703fa12f40b081251afa062a037c01b01060a440378b4300e602b414e8b5915e212247838ff31dcd0a76041865100e502b62478ec90fc21d543288b47191e29a2037cb5d0522006c3268b7315fa2e2c24480b300de02b2148c23302ca01045ae8b331716194c71a829085370b4c717401b80362dfa0d0ca7119b22bf200dc01b010601cc323801b1686123c76482950fbe1fb42c081a119b232f457541a18106006c03981a11686123c7648a53052a297c6aa8a72852b209459941a196fe020c00d80731686123c76487df14a61f1c7d18b2514ce20940d041879626022c543415794ce022c577401b96fe006c24781871ede030470b812500662e5c5b5829914e22ccc66c82530a162bf40ab8ed31719061e792818685232e340af8b84830f006c599818114e202f414e8b6b093e061a00dc01b16fd0a0e5248af880373c9400d40b994922bf200dc44300362dfc21684cd018202e4016808b172e127c5b581871726404c58141878a1604c40b08afc817310b423184c1134d006e0c38b3300362dfc692848f01723eec57740b9a0262d4a00dcb7f0036060405c8afa8037006c8098b4e84ff060452f42798ca22df20c3ca89030e299a084cd41097a0422138c577182509963288be083ff28ec0ff42638ca6300a05ccf730fba1f3c24780b8842f3dfc29480f9179d05fe5858a6318ce2c22074c0331c1605fc6ce80e883e72bfc6de8b3482ff05fc01982551c1636fc69985b50b5e2684187831f0bca118c30b417f8066122c37e80fd81960df2079c02f0b6e096c07e4073828601cc0798ab280b3050c03980f300b22d0c0f98a5d0082123c7d28ecb1d9e39a43ee81590f9e3c8c26b8abf15c605de253821680b3050c03980f315622d0c0f9848f1d92050c03980f3152e1f843e987dd0f9e2d0c0f98581028601cc079862703be05fc12a8a5d1f0a01642e38ad51b6e16dc23b861303fa1a5c0bb417f8fc61e1c3f087550fba1f3c5a181f3028601cc079848f019a098c2db8a5d159e3c8c7c284d70b8e) (ReplayFast.packedGroup 6 0xaa451e856f01762f3c76c8bd681f3123c3ae87610f9e1d543e48a2b1b42290c6e9832b04360cec2cc867b1dd1033e00e8029091e019c01f810d0fca111415484f509da389a033c01d009627cc5384063840a2a3c6ec8a94803b2d4c0138063003a019c2478ec3182d019e0138b4300ce0a240678c170a522da45c18cd11ac604fc59840cf80ce0a241408b43004e012c07c80fd02ee0484067817502f6358c203813f1fe22c020bdc0271bf505d67d58b0c819f2c5c0678b66824329847d58a8c81fb05dc6658a9081f32c4c5f980cf81763ca2033c04b004e033c0f680871b32019c7098c1103d23062067c1ed1eda061a00ec06302ea2dcc00e80b196fe009c083401d80962d0c00e80fd016203e47bf40b185020a24058802716d614a47bf8a8f0fbe04fc6cc8120816309840618b6b080e033c178401d9686012c058828902f62a24144802716d614a46fd840718260214092817f1836188400e417f8082123c7e786490ea21f7460e8057095e163407784f50426072a0bdc2610062117c06183fb16d502c65a1802700960b2c0bd817f010e1d746268eb10f9e366470980b11515041e7cd8edc803b129c7f6822f003903e608380f882eb018c025818d15fa06c47b682810512160c5a180bb02e906c64fb8ccb16863eac60941219ac629da031c0631686009c09082890362399c5b58f990fba313475881591a1e2cca0d8c04b00c62d0c4fb818d856e29c2090c06302422d0a031c0631711062e6f48ddf1be505de0458b1c80c705dc0258b73031604741448b6b090e018c5c586491719018e203858f00c60ea41eb86df0a2609d43a08f830e0d062e02582cb004e123c0438cd502f605fc3ae8fcf189a1f3c758838d02b2154c14e417f8082009c043818d1c761d747e78237046231346298eb107a203546d6417b8096009c16580870eca1d747e78789189a1f3c6298eb11e6a0e3415083d1043a03646f7840716d60a9c3ca880b0e9630ac2e782ff03a607ba022c031008905de0258afd06f202ec7b68281051205d67948b6a82df00a477a404b96ba012c05c41439e422b7a057ca390ec21d543ae87cf198e1d2433d80af1b41012e0b7804b028605d46cd82cf05ae314c3b687551b4229e20bac14300960604584416f809610b40b7817502ee089c00d87c5103a0b3c6298c4d0fba0aa429187f082ef012c0b78175085a366c113417580520a146cd842d00df123c790806e82df19340258143085a2f5411380411b361f140fc84bd0c42194c5eb81e7039e2f3c0b2ce691685050e02582851b3609620a0c5871685048601381088097012c5ae4109891e0ac2025c64d00962e2a07ec02703d9030634984ce8097012c07e80c117b604840a08be90062117c084414194fa332c7fa8be482432d1c2478121004e394c5a18587095e1f7c5f0813b9b323b72090ca7d004e27dc6658f6d1bf62d0c1448be516ae2f8409f8dc51729030607e80c1161503f602580fd091e2d4c0138285024204ec6f38d990fbe0a1471b8027091e019c51e8cd50b0e2d0c6968a8e8213121c255843b021210f2090cb53050a38dc013848f024204ee66a85871ca62d0a090c48f19aa15ec54441098b6616b466740fd81822c3c02580c1091e110c07e810915de009c6f382851b321f7c0338a3d163a00c4243845f164204ec58c41099612379c3b0875502fd03f65778027050a123c66a857b1629019e24781ea8097030400d8ad50096006c552404b8886050c00d81411ca6019c2438acb021203f4679861f0a1e3f5c2c581c9142a012c6608c4309cd042600d816514b9019e0a181411ca6019c084812082cb13642478c671c323c8a0a0c01b1535048600d848f14ba2a6c5718c6702ea1d4432987cf15d23f54515410980362b7452e809918cd03060608109023a2f6c0908b431f321f7c6cc81408243048428784a70b1620cc3ae81419bce2f22090c52916e10476294848705210426060801b15aa14a4243822901fb006c55740e58a5218846c78a8e8183030405c8be100361fc45e68529004e07a460940c196ba030405c40cf8542059462940c196a633446f340b980362aca05ac4750a2e36ec51b40b1891e33540f4838d0aa62a12051cf7f01071f7c3f08d990eaa347416b8d1080cf2b2c00dc01b00ce020c01980c08107019c00d848b01ca090c06780fd0212083408480fd0162020c07280cf028602e45a180670036123c3238a5303ee30bc05a80a3200e2e1a084c0fd0162020c07280cf0286019c00d848b0486191c5398647004a39b45aa40fd8036122c03380e5001d02c607280cf0162019c08480fd04ba300207ec1090036019c05880e5019e020c0a180b901fa07da084c01b00ce02c407280cf0106050c05c80fd04822c3a07ec515091603f4084876d1d62056408e800d1d1904263d7817b16e903f6245800f801e3a32072c01b028a02e2067c0671b62006a060c299049202e2058c01b00ce00d42458e910171019e0338b5c80e712ac039812080cf006c05c8145091634f405c808300ce1f2c328814280cf019c57e407381fa11a2033c01b017205142458d3d003601cc6d4808302862d0c05c848b00ce07745f281bf1f71019e00d80731b52019a039c01b091602e40a28d3d00e6123c5a98b7314e22d7463381ff1db501ce00d80b9028a122c69e8072815b)) (q (ReplayFast.packedGroup 6 0x3cca057c0831e65027e04f80b900de00847d8806f091e02e47708b430a3e00fc0978b5d1666020c32981fc813f01bc24780b91dc22d0c0798afd025e35cc0b58b3280e7121c039406f803629c2031c2d7059e36843b48c5280af02e401f800903be123c3ae87611b3231343e7875518a628ac68882d30be2027a025c0b91a3a008401f800903be123c3ee87e1189a1d546298eb11a22015c166821901aa0f443c5833b0636191c137404196e602e4025809b00f601bc025804116b9012e0378063059603e405c800900962dac03d813310362d0a031c04b00de02e40578d9900c628e2057c48f0ea61f443ef80e11485018e5b582870355012e05c806f0012018c03d804b0f9a1d6c7e38da1168608bc67d404b815e01bc16580f9024a02e40048297009601ec19585a5060e0344154856f049e02ec2038a29173a073417b8245022d034605780b900de002403d848f14a63f1c5c58b89168639247da40af817201ec0378009057202bc3e6875b1f8e36845a1822f017633f2057c0b9009601ec15c84ab00de0b2c07c812500120a5c2478dd3097a02bc154856f1d3e36dc2e382b5145602ec3eb8b430eb6042a057c06f017201ec2478a531f8e2e242068b4280c702e4025806f007e00240ef818103561944057865305ae020c0318b211b420aa409286df0ea615bc2a387c71b2101be068801b017201bc04d807b01b209cc54940d9817201bc04d807b0096006c53e80b91b360a0400d8009091e1f143298287059e12f454a8b6b03ae188413e8a2d039e0d6453b810f168501be05c801b001209fc03d80ff041a2a4c32380d91521012e025811d00de2fe402080b9013601ec5f04041808202e43e280831b360aa416b8f9f201501be108811c809704245fc810915ea02e4037811d01e6123c7708b430212048405d812f024a12bc7b9856f021a101c02581cd02d62e62090c06f023a123c05c8ee1168600fc00487e10eaa34441178fee823b0344084c10916fd042e0cd8a4281f302e400481df1e3e3afc07c406f80de2dca084c16f017103ce7db80b881a3006c535406381723c7c3b087550012077c01f8ebf1a220b5c07c401b8012034400d8b9100c5034605c80630116082200dc01b016f191c5c4406396ba193400dcb8b01fe006a021ccab1501006e5c58b5d0086006c08e8062811314a45c240638112006c004802f0172018c068408996ba006c044800908d61a72044c043003602dc05c8b6b050e02246cc87df001204242db845f04b603cc2a689a10c3104263288f7f182d02de00d8009005e018e0c9869c80872d745c5801b01720024247804308d6018c5b58287021204cc5a180b715f904260448d990ca21f7c58e84af016e0502021c01b01720024247806316d60a1c08480890216366407987df00863ccc58a410996d61b8409c8108821702e41438009091e02246cc87df0ca2305c58e80b71d922d0a084c0b71629018e0048f4915f9006e08581091802006c5878bdb0a522fec03182628037002405c801b091e02dc5a18bdb1e922dac5f78a5a8213311c12c8b5d0172366c004825b005e0422085c10b16e5043609c8b6082172d7405c8009188e096c017806f1b36042614382cf16d6314c3b587c71bb901be05c802900dd03fe788800881cb194457240d984aa3fba034c00d077d019e3d280690c75018e3dc80ed02b2135c7608eb08013006c5598b530012123c0318c8f0eaa1f84799800900c608e42478c8f0ea21f3c51585ef0b961d543f084af1e46193c01f807d004e108c62687591d7e3af4144865113ee332c26d84f500ce037c62983d1186e1e543cc87930e961df43dd8167062a042c0f1834080cf110c0318009091e191c75e8239191e1d443aa87e1095e01542f3846905020a243e78f231456171c03389f71686332c2b784d70012179c5b5840701b2368c7f681db04d60d4c79589ca81b3306c58f8cf31841019e2f3826902da03fc3418a1d09ea26fa031c48f0012194401380631d8603640c6806681b3191c7bf85290fbe1f746cc8c4d0f9e358c6298eb11e6a0e3406c83d10b960a9c7b5816680c7002403380631512022c58a86470a52306c60980cf8c420abc684864f1839018e0338063004e0024327815f019e0104072810d1686399c734810905122dac7cc87dd0f9e3cd42e38120821b009c061810d05020a247ca8b6a821b030c247808719aa07a43ae856f189a1f3c6298eb11e6a0e3415081590aa6171c611818b0c79033e2478009004e04345a181090b0e0a242578b6b0fbe033c70d410d80120adc086415f948a0022067c2b7021a2d0c51a827a80cf00243288a7d00ce193c5af80cf161614a40af40cf801219440338bed004e179c22184ab02ea2d0c08482810c42033a0bac0090ca2019c7298bec80cf191c0044063801205dc32781751f46169c03d87c900ce022c03187e1011905d600486510c8e05d432781770456300c2948dd917f505de3288bdb0356191c7d18de502ea28445f2417595262fb474e8c00824331cc51a84a7174104362f3844314c6013605d804c81fb28d45b540cf858606440fa40678012179c221807b083e022c05d8222809b35cc68a8f19009a12ac0b58015092d012e05d8ed6803b19245744009817200740338fc7003a012c16580cf00ce03e478f81250012123c5a187e51996) (ReplayFast.packedGroup 6 0x104041848b0146303c32680671851028e00080831e5e2e14000807f010619342c7814b091601040048491014602b40128a3b147e12f44f38e9f017a08d401c8bd4817b037c06c8163054237445d240ad891600e454940a38b1e2a0c6068a3b049628fa043c2d10cd1020e5c2800100fe021c54a8ae9007a020c04640879c96021c0828b6a810f12440518025010e2aca051ca5d050e381a020c4910146348424580410c9a194401c8c2481473484725817f16d619445488ae5004a021e01e8287010e38ec3ae82d3201901fe34e8063007d0106004804080cf128c2ea862100cd01de12d8a9e8003001c5b9800116fd015e51d8fd08003060457e8001170a40445a1402996863b745594001970a12440c08057005201dc051842100fe3dcc3ef87dd1e6e313430d8f910002199c4c440778302124403b80a39ede298a03bcf730fbe1f1c6f5901314f100a60c08b85092203247b987df0f8e3e446f5802880af2e140c0807700ae2bf405e8509098205840928df880af2e1402b8b5280ef2e142488181000e02b405180c9009200bc2b98651019a096c22e8c5100ee070c0e084cd093e290416d8a1e819b372457240a38012028a056c181170a124405680c99efa2a6a056c0571b922b2a051cf7d15b5023e0048b6c808319446054007800e00fe0048b78800f001c02080630912116c6748f630d1e00fc0248035030e2ec42cf8e0b1d1e0514047816d1afe11546e685e08083001c01a8489170a010434e8459030627a4263816702ee028c2bb80cb18f63aa429e818512fa03240ae900281471164511848913d2131c0b3814b0c9a02b46144041800e1a7422c89e902ce349c0af80410c9a2a4c5ea809f163d01065448b15179a0a8c60d4019813e2d42003c00700c60104003c019019a03940518019090e2e143288ea5029e2a442518007023e2e8a051c019014603363268459090e05e45c540a38032121c3288ea50072309a01dc5730af22ee200cc01900c600ea037c64d15cd018e78b8fbc8077010400ccb850922064c34e845900c6033400c8add0a12305462687ab1062065200cc063019a1a7422c8193170a193400c8c1b13aa035200cc45909221424037801909461cfc60485d509ae00ec0308dd10c760a8437685590fea1ff46cc877113122c1476f8a628033193424880c9163e2a4c010801880df1424326849115b220c406480e11525018e34e84590c9a018c52e8add15ce27540b38a9b1f16027c565406380c62dac0c98b8509220a1c0378393151101be5b5849119a63802031c64d0d3a064c5c2849100c6031c0378a5d15ba2a6c57381671be2027c2db8aca80df2e14248806f15122c5401e8083095d01be32680a31526059c6f885b700de29e2051c64d08b2124401080a301d6102c66a82d9134503ae0378bd68147116401b85b7087e059c0518b1e80c7116456c8ae7152603ac010806317a906565638a5d1ee22a6a0c9c5771709061e01a84891ec6116c0c38c5c832300245bb418d80c206d20c5c0091555061e02484b709660cc400f417f8b1e0534205817f039e38cc0e8417b88e23d8a069c489052634f40de89de80db38a41de404181a6116c02480311b4a11c42288d0519ca01b402084b302f629ea020c25f008105fe2c786df089105ee33085bc807f12247b18f8713be376c06081fb007d038e071801e815b163c08680ad1b7505de252810d02ed03ae22c875f01d634aa0bcc7c302ce37b2082c58f029a102c36f8c8103a21d141aa810482ef359c0cb416f88be05bc76a8175191638c422a84710bfa28da0bac0311ec610fc2388de11a0905be024845f190e18147868a36812725cc049807681a7116c0248031105a33946e6845508a211c423e843d087616742dc8c7918ee12dc3348d0b064e0da4069416d8092322c25c81991da905ae22e8c5082cf11642ea84a319121cfa0afc459144627a43af85ad02bd028e01e80a281d700dc075415f8b7e01d20a0cd671e2903ae0eb80ea8073128c01c81c480fb01f462687a90c5634ba05ac519016904f6093877e809b371c026404588be0112053c483014d04be28b8e7a824300dc101411d890e168a08bc02f040d043e2c38570821b116421c40c1886a2a72034c0c100d1042e0dd81c70a9100a60148a588213135c2ba40ff8e3616a207cc9f913e227d2079c995035a0dd41c2899281c305e476f40d9807a1274717876918c103560658591023626aa068c9df19d604f406540bb8bb218ea05cc04f1a2901be248806e810304bc2858080813f12547998ec71a9502666688dc4803300f400c4089813231b201fcf17007d006e51a801a80e7009c1448cd480df009c031c28519a9015e0158fac809736146518d3680833b54133832109c900fe22d8df51bb6014c62d401b9ac63b745914009807e0104004803700e616dc29984c7090e123c03780b90036015c6ea8021009612bc0ca8b431a3a018c140812501122d7466e8255147a025436a8b8c80e702bc0048f1100de02e400d80571a3a018c5ae403f807e2dfa00dc009013e01cc00d806f01722e2c5ae8afd04ba19247248f6d04aa2e341408ed2813f006c05740739f7a006e01f804100360024221803716fe01cc57e403f8082002401f8b91013e02be05b8b8a807f2d7405c806f007e123c057409f80de123c04f80570096)))) (q (q (ReplayFast.packedGroup 6 0x28202dcb15182e00f402d8c13011a1f843aa8c6d00fb3c445e6405b819e305a009c4870a2a08fa008c4871a99003611c82891c75001e5b9803f000e00a45bf8013002201f46e3800d013a020425787df1b3237543f087550b2a0c2402d805f04f6058204ec4931ee901f6009807c8023284c0098ffb002205640be807d013a2f545df8c25174a08e4093810e813b0564054859504f6021e0b88dd480fb156c573401380a212940868f151b8e0ab47fd86251de611642ca81011716274c31889c0802309446ce80370a1e121c25282ad1ff60a2c08e8d47033a35a46a4817d157a0e7c1d0809c801b00dc02782ad1ff6371c0eb80e31a91001e01f80070052003458a805101a90036014800715662dfc0068487004212840288c25149e04745df8f8d0022049473e8bd4801b00341458011018a004a008c28b1b3a01442878487094235a408e801300223e340d38ca100f900360288c5f015201442878487094235a40ce858b023a150c7428441001a04bc3248086816f191c60b40a3949e2ee2009cd9d15c200dc2878487094235a405180118a1e121c250811d00221374009812e8147075c61a8ca104160bc4518827680fb12846e18d490906188c26e8ce70ada1634751405188b2121c250811d033a10ec1b9800d025e36ea003c05100122c440038009180d001e0048b7b0316001c324800900fa303a028c02900a101f6010808d0aee0362028c0a301c2001c02880ad003a01f42c280a18aee308a03ec0a1080e05340108cd5095e0a043ee87e1189a1d5468c80d700f9007600e8ae680a3121c5598051021a0f5c04080a080a3008400380d500a2335414080b681c3001c60d864901c2307205bc0b7095d038656e802118262c54138808d01b3335414080b6815b2c7c3248b208147028c243800715662dac05685e705d2064c0108cd5095e0a243ee87e11fb22c22056cb6b090e001c05680a5006e03540288d9d095e00843f087551c5e08bc3ee8c4d1a320a8477b828b03ae02dc6a48fe1095a351c17a86e502164072028c0510c8e15dc61040d5963e191c58e40b78fc21d543ee8c4d0042346471782a1045e0bcc55082f4815b00840038d3105121d8466a875500a2191c636803d163d02962468bd481472dac60d8add1826191c60b8b91179a06bc69840a1804216542ed8afc813b346c2a540818aee161c5dd407d807a3314502403b8076304a028c577183d00a65ae802914e1005e4f580508027004c22b4005820e001400b402996e602040148a4916e60204014803f0132160401f80290132371c28f807d048e3fec0ac8dc10fc61e1c6bb407d807e00a459b807c8133371c5a1407d807e00a46e3851f0b22046c249807d0202165443d88791ff602944e18fc31b3202643158f3681332abc76f8b3e80fb00fc0148dc70a3e164408d81010b2a25c203ac9ef0c3100a60148afc80a312840284029807e00a403a8df704420a545a14075816e37dc313845913d212f451185ad0b661224174803d006a147c1478e8d024a2d0c74d807d0942067403a81010626054c4f5805188a2113c716801500a237847c782ab06520d5c20780a080fb197c5e74029956600a4249807d01aa2bca03ec0d916d500a603e803f0052156c54d851f01c22b2c32f8ac680532bf403e8cd1005101f605b803f15662bf401e802108b2101c249864900fa028c04c857b1efe176c3ef87dd01de36646268dc51baa02745d381250159026604c8ba0814704fc5c2407d8a1215cc3248021080e063c2498f7f0bb61f7407880f7189a01f469782a5122d022632f80a28103022404080eb02e62d1476f8d990fbe3ebc799408196e6020404440df81ea067c3c087830eee1d54648811081030ae4075814913aa013c6898081158e2b940728cf702b208e406f8ae302fa2afc095810e81bf30bc06f87e081030ae40758149009e344c01487610ec63f7c3aa8d3b1e2233dc0ac89d5029e15ec28f877300420574040811f02c3276c5de415d823e2c8a0a7c02119ee05f45dd8581026a047a014c021005105265a181490012053c5248ada829f0ae401081351dbe04e63b087550ec634ec08fc0f51b1a08040cf40eb809a01fe6e3807e809b1034026408996e62bf40448b8a81c30ba423b83170b6e095422c8f8b08e20a5c4cb8c950b7e11443498d8281130224788803f00c2038401e8f7f0fc21d546368b5281c3008424a8b510af63dfc66a87df051236645b58dc5146a2e8a030c06101d50226004803d01c2047c56d8ae31e222b2c04480eb15c9047e004803d01c22b6c0308ae51efe1f843aa8c6d01c9018625384590e7e175427084dd00c218ec3d28701049a36ec30a40eb88b220640c640e59e222b2a070cdf701c22d0c4128afc81c32ccc0048b7916862bf45c580e501c22e22072cc9b16d604dc01e8f610fba1f843f18c4d0eaa1e1c4c48c6d05422d4c14c80f50afa016c1f5900e81c3116451185ad13d2122439f816703e201d206fc755171d036609c8cd11ba9035609c8fcd1ba9033622d80491a0a115415e817a819312840ce40078922001a05ec28716d502b60ac8d80814700245a640838ca22c7203fc00916f5019e03f8b5c808300247c88b10800f125458d40038ae614247938003102d00060038b7303022bf403f8001170a29c401e8164800301fc0048b850002) (q (ReplayFast.packedGroup 6 0x33463b8c35023229ea00cce6b0516094c018801383ae351c06d89fe8023116c05f8a23018227a2007c04908b6380a006c45b0092341c05a84a108a2137427081030d4218642d98dbb1ace0da437b86c50e861b5c2b08e4280170a2c003c00108b60124250845109c2341400382531cd6002c2ce85b70d3e1782005c45b0092128422884dd006229ec2df8094800f116c02484a108a213746828489144627a42ce868f033a19a2000c03f14e2004400382cb0016003c00984890002075c1498d3d01a2277c06580b301a6069c053801f03ae128406485691ad2137409040018016004c00c8011000e003400084890022001c250850f038a3a92006c011000e003c00680198022001c009801900a2000200cc00b002600d424484591446349c0078011000e007c2d985ad08b210ec112864d163e2f5404f8c1a801f0044003800f0002194c3288ea50ffe309a007c00b002200645b98035001d0066005815f0025002e008800700161a72006c0830ca2006413c400b8022001c165800b0136031c0008b730042110c0288add0c9a2b9c04f800d159500860128021007900960108d1d0eba1d8462687550075002e008800b16e6275457e400b95fa002c0098011000e000422c8d2b0ba6175c3af8011000e0b2c77e84dd09c20aec329864d18521b7420286a11652157c39e401380222dca005c011000e0b2c009862116e627540058459018e000458a8b6b0baa02ac4d98b208027004400380010026004400380510df1004e009801f8022000400340139f5e004400382cb004a075c37c84590b6e30c401b801315363bf402782bf0ebe007c26e84e1042a01a2009c0bd0025009600880070596039c037801380423354326857b183500465388033002201340098057004a0004287848b0071009602580250051004e00880130001008e0118adc802700440268a3b147e12f41658181001200940098041180a361c0258ada802700cc008804d147628fc25e80571b0e016c1658e4b0ca62e34250858b0f7203b437d81050025016e0258ae680af004402b804c80030b2c3298000809b0134008401389ba004a019c03314e10136165825880971d1c012803d892a0b3c16b8d231a5d00ee14d8d1880671934008401380661b6c36a80128067151c39d8741069e06a2008cb5d006629240038011006600ec01e8ab3170a30bc3ef8d991e3e04cc5b5805f04f500f604c803e807700245bc803b00663fec0ac817d156609ec043403b806600245a18a1316f100ce57e80071c9a0044019828f1686122c0a58096807307940128a4f168900ce003807b156500a65278ac6802719a46ad80ba802300445248afd000e2fd45bf4011800e0044559802900f6013403d82b9168604d40094029801201ec60280b9005200e42488c12805301ec0048c0501722ee415c8cf702fa1dcc00940239f222a6a00bc1310245004600b8007004600a4012801100fe40245df40298012306c6028493005200cc01ccbb9007612bc3ef8d9916ca3c7a019cbb9166e016a014c0091b8e3012011c017000e008c0088ab480472b7c0118ac50926009420187df0f8e044a011c0091b8e2b5a00bc00700f6005c00380251336050a00bc0070312001c556801189263dba007c459094a121c21e843b0b66131c0074007800e2d72007c10d0281002e24387c308b2002c21d8d6f02cd003631385e708b21cfc2ea82e90b6e187426e89af135a16642e688090fb616ac33586690e02340a003ca710052001c006808f001e00245248af6801f00440c8400d801a001c0148b731a1a005c01a811518fa1224251828f1c12188400781c51b0a363c02e851104ea14c471e810113621a0c192826c802f01f40118df7009500360038a49000e00a4006808f0322002457b801198fa2d0c01a8115091200440a28d5f011100460048b2d16c604a424a8009165a161c00b400d800e00a40068010802f03d40ad8e6f1d2500465b78af51b662cec00880330532092424a8f990fba25dc59540119b662cec52780231695003600680351a3e04040578035022a347c24484591a4e060c5b58595144627a418984c708b227140088081139a14ec29e89d1072226f2008c4590942143c0cb8dbb03661b044e8837b139100365c080b7091211646938a2313d2306c58a8bcd0b6612f4249803d004637dc5dc858701ea36340f08cdf0eae304c0ad87d909422e7c1478503033a326c26b81010626005a003c011011e00345598011000e0ae405c8bb3002604cc0938b6b146a2e6a008c00900222de2009c587004204e46ea40118052001c559800d009a0ae467b801117a60ae467b8011010212bc3ef8d991baa00e4009813301f9004e0098bb8807309ec5a1401182b205f401c846d168608f4008408781ea021a008c0210ee600445cf4039807208f402dc773141100e611e8bb88023161c06f400d96e6001c0148ab3007e0184008805b001a2c1458e80f5013a00e4144878516d61d4c51a8d99011a2c0a04ec0f50b0e008468e8cd50ec212443aa87d3163235e432785fb164203a4282408d824e3752006c011018a0084030808d149e3c4401e8ba9001a193c5b58bc10812283a046ca4f1779016e010804b81462c52008c06100b6004457e40399e222c22008c06100222e2424384a30072008404682810095023624a8cd50c9e) (ReplayFast.packedGroup 5 0x440038ab2804b0a341af8d8480433c44002401180020014745801100c2062a008c00500220084000808b15ba2b945638a9b1f32002432787dd15b62ba422d84a31bb23d945714021800a0004061802118aa01142518d050bb2373c23a8df508b601240298c4b07fe00c455380fb05662ec46b28e051bb60044007802502aa04b407c8b6a804b05a41b38f4c801f32143738dd9001d00860008e8b031500460028f11000a000400880199e2e007a008c487000200247448ada800b2e2c0048005001b019c000400596f2000400284871ec63e1c06080c31686000400284871ec63e1c06080c308b60124008808b001a006400fc4871b4900360008005090e3d8c7c380c10186022c23582611daa03bc324802100a20204006830916d62d4c06e876315fa2e1469d8e70801b000400284871ec63e1c06080c308b60124028808104c23b54077803108d6024c2638dbb0b5a022c00f8025184600340564025890e3e1c7b184c708b601246dd86d5006211ac04985ad0992102425d816f0cc614d429e806c803f1b64146814706ca0f02003c0bf14a1001601f8b8b04662dfc003801f004200145df8001011604d4024845b163e30843b384bd1ec611c40848450800b00a401080010116001c00f800501aa000404580110092116c00c8647014a307c013813b1f2d001601081350b0200040458007003e012422d80551e96098468380ef000a2c640ab80271dba1edc3b180ad0d8e34ec63781a31c460fac25e81750b221d12006c13d174d001600f8001000e0084324845b009209846838591000a003c2d9825f099e05ec71840058002116c02482611a0e3d2c0b786170bae00142388f63097a1d9c5c2400580020124228800509be308c2008aa30205002e0138b52800f002c60d800b003e2efc00f800b001a00040458b1f004a001c1408f5a804b0004045800b163e12540068a6f17a90036000801115cd002e00f8025001600345dc400b8002022c00f800a801b009401980010022007c05b800108b60124250845109c2341404582610bae2f3458a8d07004e161c0778b650c92021460e87630802003469d8bf7173d00ce000801115b900960128029803e2d0a012c00108b60124250845109c2341400f864700523e3c68380250002116c02484a11a0a008432380291f1e192422884dd0b6636ec2fe800108b601246838581094211442708011003e040c1a68347171a1bdc006873d02a21b1c36b8ac316d601941408e0d0ec631bc2958b32805300045c4845b14f60124250845104c201d2012c69f18ed008600080111565007e000845b009200c403387d5018620f46ed83250646))) (q (q (ReplayFast.packedGroup 4 0x8a00bc00d0032000400a8cd9003e005c58290131751007e000801f185a2ee200cc001002a336454d8acb092a00ac7908018803b101c0008a0f051a0074769826102fd005e559801f00022dac5a98f77002a00ac00b8b32803f00046d48b7e802f142c00b401b805a2e5a00ccb7f00022d0c6d48ab2802b00145b94013805e01dc7f582530516004a007c0bf0f2e11c414c8eb904a600b45cb8059001e094c00a8c95041616d402140118532094c05f802d04ae01e474a81d8801f11d4553807101f606e40db81a505e2406c2b484b900d5001e00080bf0f2e0a6475c8253005a00145cb811708c201246eb8aa7037206dc0d2800718d20bc41f3901a801702fc2458796800f07547768ce115a500160008067005200840088005000e12540058ec2800b0064002800f000e00445d480271efe1f7c6cc801a8033000401f845b000a003c00380110a3e1b845b580010092373426b84a31e2e12542bd80190aea2e2424a864f1d86009c5e78dd917ad00660398ba8801f004428f8001000a00c402280c3007e116c02484a318aa37d441e8aa707fe00941858b6b001e03cc1f18d3680230084000808b000a004458a800900322c42008c011000e0014000803f1e2e007c5dc80b1179900a615b8000802300040028045007e007c5bf40078002) (ReplayFast.packedGroup 3 0x2acc0488b32800b000c0078f610fc61e1c3f087d30fbe1f1c5b581370b0200040068049001612540038253002a001455980bf0532375c26680ef093e260c4c581a30a0e10bc07f852c801f002c5bf400d800e000c0c78001000a062c230801080170004003800b1565001e5ae80150002336403d8b5d0006000400a8cd915fa3e6400487df0f8e2de400a800115662d4c01680bf0056387c0238b888007000400a8cd9001a01ec006801715662d0c02c8001042e122c75c8125002a015424f800716fe068459980031709001e000800f000d005e0068001002e006400d8b428033000400a8cd9158e2b2c061802b003a)) (q (ReplayFast.packedGroup 1 0x1a74001cb5d002a000466c807b0002005466c8afd0002001c0048003000a02fc0b58b78800b000400380030026062a001c00b0002000c0028b7f104a) (ReplayFast.packedGroup 0 0x3f000a00040318002800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24926 : (runProg 6 (evenMask 217) (s24926,get4 s24926 0) p24926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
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
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h54 h56 h74 h85 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6221 u10 10) u54 54) u74 74) u118 118)
  have u89 := (R (R (R (R Z6222 u10 10) u54 54) u74 74) u118 118)
  have u59 := (R (R (R (R Z6223 u10 10) u54 54) u74 74) u118 118)
  have u123 := (R (R (R (R Z6224 u10 10) u54 54) u74 74) u118 118)
  have u40 := (R (R (R (R (R Z7269 u10 10) u54 54) u74 74) u104 104) u118 118)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s24926 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3776,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z925,Z5199,Z925,Z925⟩,⟨Z1641,(R (R Z7766 u54 54) u118 118),Z1641,Z1641⟩,Z2677⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4104,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1095,Z6852,Z1095,Z1095⟩,(R u101 Z1899 101),(R u121 Z2973 121)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4464,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1329 u25 25),Z7064,(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R u44 (R Z2244 u36 36) 44),Z3251⟩,⟨⟨Z770,(R (R Z4789 u8 8) u36 36),Z770,Z770⟩,⟨Z1511,(R (R Z7281 u10 10) u74 74),Z1511,Z1511⟩,(R u40 Z2450 40),Z3470⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z971 91),Z5387,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7846 u54 54) u118 118),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z324 u8 8),Z4184,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1148,(R (R Z6902 u10 10) u74 74),Z1148,Z1148⟩,(R u101 Z1995 101),Z3096⟩,⟨⟨(R Z669 u69 69),Z4532,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1381 91),(R (R Z7171 u54 54) u118 118),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2341,(R u56 Z3281 56)⟩,⟨⟨(R Z801 u8 8),(R Z4847 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1533,(R (R Z7389 u54 54) u118 118),Z1533,Z1533⟩,(R u121 Z2529 121),Z3568⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3883,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1014,Z5718,Z1014,Z1014⟩,Z1763,(R Z2856 u120 120)⟩,⟨⟨Z393,Z4280,Z393,Z393⟩,⟨(R u85 Z1189 85),Z6932,(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u44 Z2128 44),(R u121 Z3149 121)⟩,⟨⟨Z701,Z4612,Z701,Z701⟩,⟨Z1420,(R (R Z7198 u10 10) u74 74),Z1420,Z1420⟩,Z2374,(R Z3314 u120 120)⟩,⟨⟨Z820,(R Z4969 u36 36),Z820,Z820⟩,⟨Z1551,(R (R Z7487 u54 54) u118 118),Z1551,Z1551⟩,Z2591,Z3619⟩⟩,⟨⟨⟨Z176,(R Z4028 u8 8),Z176,Z176⟩,⟨Z1034,Z6744,Z1034,Z1034⟩,(R (R Z1865 u104 104) u108 108),(R u121 Z2933 121)⟩,⟨⟨(R u91 Z548 91),Z4364,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1230,Z7027,Z1230,Z1230⟩,Z2214,Z3203⟩,⟨⟨Z737,Z4692,Z737,Z737⟩,⟨(R u85 Z1481 85),(R (R Z7238 u10 10) u74 74),(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2415,Z3375⟩,⟨⟨Z884,Z5082,Z884,Z884⟩,⟨(R u91 Z1591 91),(R (R Z7675 u54 54) u118 118),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2642 u123 123),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z929,(R Z5274 u36 36),Z929,Z929⟩,⟨Z1647,Z7789,Z1647,Z1647⟩,Z2687⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4124,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1112,(R (R Z6871 u54 54) u118 118),Z1112,Z1112⟩,(R u101 Z1938 101),(R u121 Z2977 121)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4480,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1351,(R (R Z7092 u54 54) u118 118),Z1351,Z1351⟩,(R u37 Z2278 37),Z3264⟩,⟨⟨Z774,(R Z4800 u8 8),Z774,Z774⟩,⟨Z1515,(R (R (R (R Z7287 u10 10) u54 54) u74 74) u118 118),Z1515,Z1515⟩,Z2464,Z3495⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z980 91),Z5431,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7852 u54 54) u118 118),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u56 Z2808 56)⟩,⟨⟨(R Z348 u69 69),Z4204,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1175 85),(R (R Z6907 u10 10) u74 74),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u101 Z1999 101),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z674,Z4552,Z674,Z674⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7177 u10 10) u74 74),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R Z2351 u38 38),Z3293⟩,⟨⟨Z806,(R (R Z4860 u8 8) u36 36),Z806,Z806⟩,⟨Z1538,(R (R Z7408 u54 54) u118 118),Z1538,Z1538⟩,(R Z2563 u54 54),Z3575⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3980 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1019,(R Z5771 u36 36),Z1019,Z1019⟩,Z1799,(R u56 (R u40 Z2867 40) 56)⟩,⟨⟨(R Z403 u104 104),Z4304,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1199,Z6950,Z1199,Z1199⟩,Z2160,Z3174⟩,⟨⟨Z711,Z4628,Z711,Z711⟩,⟨(R u91 Z1424 91),(R (R Z7204 u10 10) u74 74),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2379,Z3322⟩,⟨⟨Z825,(R Z4992 u36 36),Z825,Z825⟩,⟨(R u27 Z1559 27),(R (R Z7528 u54 54) u118 118),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2600,Z3635⟩⟩,⟨⟨⟨Z184,(R Z4048 u8 8),Z184,Z184⟩,⟨Z1038,(R (R Z6752 u10 10) u74 74),Z1038,Z1038⟩,(R (R Z1869 u104 104) u108 108),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u91 Z557 91),Z4400,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1238,(R (R Z7035 u54 54) u118 118),Z1238,Z1238⟩,(R (R Z2221 u108 108) u123 123),(R Z3209 u118 118)⟩,⟨⟨Z751,Z4724,Z751,Z751⟩,⟨(R u85 Z1493 85),(R (R Z7244 u10 10) u74 74),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2430,Z3382⟩,⟨⟨Z896,Z5090,Z896,Z896⟩,⟨(R u91 Z1598 91),(R (R Z7682 u54 54) u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u56 Z2648 56),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,Z5354,Z933,Z933⟩,⟨Z1651,Z7833,Z1651,Z1651⟩,(R Z2694 u120 120)⟩,⟨⟨(R Z294 u69 69),Z4144,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1126 85),(R (R Z6878 u54 54) u118 118),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u40 (R u37 Z1960 37) 40),(R u121 Z2981 121)⟩,⟨⟨Z640,Z4504,Z640,Z640⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z7142 u54 54) u118 118),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u101 Z2307 101),Z3270⟩,⟨⟨Z778,(R Z4811 u8 8),Z778,Z778⟩,⟨Z1519,Z7301,Z1519,Z1519⟩,(R (R Z2483 u104 104) u108 108),Z3512⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,(R Z5542 u36 36),Z992,Z992⟩,(R (R Z1734 u36 36) u38 38),(R u56 Z2815 56)⟩,⟨⟨Z380,Z4244,Z380,Z380⟩,⟨Z1180,(R (R Z6913 u10 10) u74 74),Z1180,Z1180⟩,(R u57 Z2067 57),(R u57 Z3118 57)⟩,⟨⟨Z681,(R Z4568 u36 36),Z681,Z681⟩,⟨(R u27 Z1397 27),(R (R Z7184 u10 10) u74 74),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2359,Z3300⟩,⟨⟨Z811,(R (R Z4865 u8 8) u36 36),Z811,Z811⟩,⟨Z1542,(R (R Z7441 u54 54) u118 118),Z1542,Z1542⟩,Z2577,Z3589⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3996 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1026,Z5789,Z1026,Z1026⟩,Z1813,(R u56 (R u40 Z2878 40) 56)⟩,⟨⟨(R u65 Z450 65),Z4320,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1206,Z6986,Z1206,Z1206⟩,(R (R Z2167 u74 74) u108 108),(R Z3182 u54 54)⟩,⟨⟨(R Z719 u74 74),Z4648,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1428 91),(R (R Z7211 u10 10) u74 74),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2388,Z3351⟩,⟨⟨Z829,(R Z5019 u36 36),Z829,Z829⟩,⟨(R u27 Z1570 27),Z7559,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2621,Z3644⟩⟩,⟨⟨⟨Z188,Z4080,Z188,Z188⟩,⟨(R u85 Z1069 85),(R (R (R (R Z6761 u10 10) u54 54) u74 74) u118 118),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z1889 101),(R u57 Z2949 57)⟩,⟨⟨(R u44 Z574 44),Z4428,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1248,(R (R Z7041 u10 10) u74 74),Z1248,Z1248⟩,(R u44 Z2227 44),(R Z3234 u59 59)⟩,⟨⟨Z755,(R Z4744 u8 8),Z755,Z755⟩,⟨Z1502,(R (R Z7252 u10 10) u74 74),Z1502,Z1502⟩,(R u44 Z2436 44),Z3390⟩,⟨⟨Z911,(R Z5117 u36 36),Z911,Z911⟩,⟨Z1628,Z7701,Z1628,Z1628⟩,(R u56 Z2654 56),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z941 27),(R Z5377 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1655,Z7838,Z1655,Z1655⟩,(R Z2699 u120 120)⟩,⟨⟨(R Z298 u69 69),Z4160,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1133,Z6887,Z1133,Z1133⟩,(R u37 Z1970 37),(R Z3074 u59 59)⟩,⟨⟨Z660,(R Z4516 u36 36),Z660,Z660⟩,⟨(R u27 Z1371 27),(R (R Z7164 u54 54) u118 118),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u101 Z2316 101),Z3276⟩,⟨⟨Z787,(R Z4838 u8 8),Z787,Z787⟩,⟨Z1529,Z7357,Z1529,Z1529⟩,(R u57 Z2490 57),Z3542⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3879,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1005,(R Z5665 u36 36),Z1005,Z1005⟩,Z1759,Z2852⟩,⟨⟨Z385,Z4264,Z385,Z385⟩,⟨Z1184,Z6918,Z1184,Z1184⟩,(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨⟨Z691,(R Z4588 u36 36),Z691,Z691⟩,⟨(R u27 Z1401 27),(R (R Z7191 u10 10) u74 74),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2366,Z3309⟩,⟨⟨Z816,(R Z4887 u8 8),Z816,Z816⟩,⟨Z1547,(R (R Z7476 u54 54) u118 118),Z1547,Z1547⟩,Z2587,Z3613⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4012 u8 8) u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1030,(R (R Z6714 u10 10) u74 74),Z1030,Z1030⟩,Z1847,(R u57 Z2923 57)⟩,⟨⟨(R u27 Z531 27),Z4336,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u56 Z1216 56),Z7005,(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u44 Z2175 44),Z3194⟩,⟨⟨Z724,Z4672,Z724,Z724⟩,⟨Z1447,(R (R Z7228 u10 10) u74 74),Z1447,Z1447⟩,Z2403,Z3357⟩,⟨⟨(R u65 Z866 65),Z5026,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),(R (R Z7640 u54 54) u118 118),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2632,Z3661⟩⟩,⟨⟨⟨Z192,Z4093,Z192,Z192⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z6803 u54 54) u118 118),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u101 Z1894 101),(R u57 Z2953 57)⟩,⟨⟨(R Z586 u10 10),Z4444,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R Z1252 u120 120),(R (R Z7047 u10 10) u74 74),(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u44 Z2235 44),Z3241⟩,⟨⟨Z761,(R Z4765 u8 8),Z761,Z761⟩,⟨Z1506,(R (R (R (R Z7262 u10 10) u54 54) u74 74) u118 118),Z1506,Z1506⟩,(R u40 Z2444 40),Z3456⟩,⟨⟨Z921,(R Z5155 u36 36),Z921,Z921⟩,⟨Z1632,(R (R Z7756 u54 54) u118 118),Z1632,Z1632⟩,Z2662,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z5201,Z926,Z926⟩,⟨Z1642,(R (R Z7767 u54 54) u118 118),Z1642,Z1642⟩,Z2681⟩,⟨⟨Z247,Z4112,Z247,Z247⟩,⟨Z1106,(R (R Z6853 u54 54) u118 118),Z1106,Z1106⟩,(R u101 Z1901 101),(R u121 Z2974 121)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4468,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z7065 u54 54) u118 118),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,(R u44 (R Z2245 u36 36) 44),(R Z3259 u123 123)⟩,⟨⟨Z771,(R Z4790 u8 8),Z771,Z771⟩,⟨Z1512,(R (R Z7283 u10 10) u74 74),Z1512,Z1512⟩,Z2451,Z3471⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z973 91),Z5390,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7847 u54 54) u118 118),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z331,Z4188,Z331,Z331⟩,⟨Z1158,(R (R Z6903 u10 10) u74 74),Z1158,Z1158⟩,(R u101 Z1996 101),(R Z3100 u123 123)⟩,⟨⟨(R Z670 u69 69),Z4536,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1387 91),(R (R Z7173 u10 10) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2342,(R u56 Z3282 56)⟩,⟨⟨(R Z803 u8 8),(R (R Z4849 u8 8) u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1535,(R (R Z7392 u54 54) u118 118),Z1535,Z1535⟩,Z2537,Z3569⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1015,(R Z5761 u36 36),Z1015,Z1015⟩,Z1765,(R Z2857 u120 120)⟩,⟨⟨Z396,Z4284,Z396,Z396⟩,⟨(R u85 Z1190 85),Z6935,(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u44 Z2131 44),(R u121 Z3150 121)⟩,⟨⟨Z705,Z4616,Z705,Z705⟩,⟨(R u91 Z1421 91),(R (R (R (R Z7199 u10 10) u54 54) u74 74) u118 118),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2376,(R Z3315 u120 120)⟩,⟨⟨Z821,Z4972,Z821,Z821⟩,⟨Z1552,Z7503,Z1552,Z1552⟩,(R Z2592 u118 118),Z3620⟩⟩,⟨⟨⟨Z179,(R Z4032 u8 8),Z179,Z179⟩,⟨Z1035,(R (R Z6745 u54 54) u118 118),Z1035,Z1035⟩,(R (R Z1866 u104 104) u108 108),(R u121 Z2939 121)⟩,⟨⟨(R u91 Z550 91),Z4372,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1232,(R (R Z7028 u54 54) u118 118),Z1232,Z1232⟩,(R (R Z2217 u108 108) u123 123),(R Z3205 u118 118)⟩,⟨⟨Z739,Z4700,Z739,Z739⟩,⟨(R u85 Z1482 85),(R (R Z7239 u10 10) u74 74),(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2418,Z3376⟩,⟨⟨Z888,Z5083,Z888,Z888⟩,⟨(R u91 Z1592 91),Z7676,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2644 u123 123),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3787,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z930,Z5282,Z930,Z930⟩,⟨Z1648,(R (R Z7791 u54 54) u118 118),Z1648,Z1648⟩,Z2688⟩,⟨⟨(R Z272 u38 38),Z4128,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1122 85),Z6872,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u101 Z1940 101),(R u121 Z2978 121)⟩,⟨⟨Z619,Z4484,Z619,Z619⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z7115 u54 54) u118 118),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u37 Z2285 37),Z3265⟩,⟨⟨Z775,(R Z4804 u8 8),Z775,Z775⟩,⟨Z1516,(R (R (R (R Z7290 u10 10) u54 54) u74 74) u118 118),Z1516,Z1516⟩,Z2465,Z3508⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z982 91),Z5432,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 (R u65 Z1704 65) 101),(R u56 Z2810 56)⟩,⟨⟨(R Z349 u69 69),Z4212,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1176 85),(R (R Z6908 u10 10) u74 74),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u101 Z2000 101),Z3105⟩,⟨⟨Z675,(R Z4556 u36 36),Z675,Z675⟩,⟨Z1394,(R (R Z7178 u10 10) u74 74),Z1394,Z1394⟩,(R Z2353 u38 38),Z3294⟩,⟨⟨Z807,(R (R Z4861 u8 8) u36 36),Z807,Z807⟩,⟨Z1539,Z7425,Z1539,Z1539⟩,Z2565,Z3577⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3984 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1021,(R Z5774 u36 36),Z1021,Z1021⟩,Z1801,(R u56 Z2868 56)⟩,⟨⟨(R Z404 u104 104),Z4308,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1201,(R (R Z6956 u54 54) u118 118),Z1201,Z1201⟩,(R Z2164 u108 108),(R Z3179 u54 54)⟩,⟨⟨Z712,Z4632,Z712,Z712⟩,⟨(R u91 Z1425 91),(R (R Z7205 u10 10) u74 74),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2380,Z3327⟩,⟨⟨Z826,(R Z5013 u36 36),Z826,Z826⟩,⟨(R u27 Z1560 27),(R (R Z7536 u54 54) u118 118),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2604,Z3637⟩⟩,⟨⟨⟨Z185,Z4052,Z185,Z185⟩,⟨Z1039,(R (R Z6754 u10 10) u74 74),Z1039,Z1039⟩,(R (R Z1870 u104 104) u108 108),Z2946⟩,⟨⟨(R u91 Z558 91),Z4412,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1239,(R (R Z7037 u10 10) u74 74),Z1239,Z1239⟩,(R Z2222 u123 123),(R Z3210 u118 118)⟩,⟨⟨Z752,Z4728,Z752,Z752⟩,⟨(R Z1496 u89 89),(R (R (R (R Z7245 u10 10) u54 54) u74 74) u118 118),(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2432,Z3384⟩,⟨⟨Z898,Z5091,Z898,Z898⟩,⟨Z1606,Z7683,Z1606,Z1606⟩,Z2649,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,(R Z5363 u36 36),Z934,Z934⟩,⟨Z1652,(R (R Z7834 u54 54) u118 118),Z1652,Z1652⟩,(R Z2695 u120 120)⟩,⟨⟨(R Z295 u69 69),Z4148,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1127 85),(R (R Z6881 u54 54) u118 118),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u40 (R u37 Z1961 37) 40),(R u121 Z2982 121)⟩,⟨⟨Z642,Z4508,Z642,Z642⟩,⟨(R (R Z1358 u74 74) u89 89),Z7159,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R u101 Z2310 101),(R u56 Z3272 56)⟩,⟨⟨Z780,(R Z4826 u8 8),Z780,Z780⟩,⟨Z1521,(R (R Z7317 u54 54) u118 118),Z1521,Z1521⟩,(R Z2485 u104 104),Z3536⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z995,(R Z5543 u36 36),Z995,Z995⟩,(R (R Z1735 u36 36) u38 38),Z2824⟩,⟨⟨Z381,Z4248,Z381,Z381⟩,⟨Z1181,(R (R (R (R Z6914 u10 10) u54 54) u74 74) u118 118),Z1181,Z1181⟩,(R u121 Z2093 121),(R u121 Z3132 121)⟩,⟨⟨Z685,(R Z4572 u36 36),Z685,Z685⟩,⟨(R u27 Z1398 27),(R (R (R (R Z7185 u10 10) u54 54) u74 74) u118 118),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2361,Z3302⟩,⟨⟨Z812,(R (R Z4866 u8 8) u36 36),Z812,Z812⟩,⟨Z1544,(R (R Z7450 u54 54) u118 118),Z1544,Z1544⟩,Z2581,Z3595⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4000 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1027,Z5793,Z1027,Z1027⟩,Z1814,(R u56 (R u40 Z2879 40) 56)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4324,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u56 Z1208 56),(R (R Z6989 u54 54) u118 118),(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R Z2168 u74 74),(R Z3184 u54 54)⟩,⟨⟨(R Z720 u74 74),Z4652,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1429 91),(R (R (R (R Z7212 u10 10) u54 54) u74 74) u118 118),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2389,Z3352⟩,⟨⟨(R u1 Z840 1),(R Z5020 u36 36),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1571 27),(R (R Z7561 u54 54) u118 118),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2623,Z3645⟩⟩,⟨⟨⟨Z189,(R Z4084 u36 36),Z189,Z189⟩,⟨(R u85 Z1070 85),(R (R Z6762 u10 10) u74 74),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u101 Z1890 101),(R u57 Z2950 57)⟩,⟨⟨Z582,(R Z4432 u36 36),Z582,Z582⟩,⟨(R Z1249 u120 120),(R (R Z7042 u10 10) u74 74),(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u44 Z2229 44),(R Z3236 u59 59)⟩,⟨⟨Z758,(R Z4753 u8 8),Z758,Z758⟩,⟨Z1503,(R (R (R (R Z7254 u10 10) u54 54) u74 74) u118 118),Z1503,Z1503⟩,(R u40 Z2437 40),Z3437⟩,⟨⟨Z913,Z5127,Z913,Z913⟩,⟨Z1629,Z7719,Z1629,Z1629⟩,Z2656,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z945 27),(R Z5379 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1656,(R (R Z7840 u54 54) u118 118),Z1656,Z1656⟩,Z2700⟩,⟨⟨Z300,Z4164,Z300,Z300⟩,⟨Z1135,(R (R Z6898 u54 54) u118 118),Z1135,Z1135⟩,(R u37 Z1971 37),Z3089⟩,⟨⟨(R Z665 u69 69),Z4520,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7165,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u101 Z2317 101),Z3277⟩,⟨⟨Z790,(R Z4840 u8 8),Z790,Z790⟩,⟨Z1530,(R (R Z7359 u54 54) u118 118),Z1530,Z1530⟩,(R u57 Z2499 57),Z3563⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨Z1011,Z5677,Z1011,Z1011⟩,Z1760,(R Z2853 u120 120)⟩,⟨⟨Z387,Z4268,Z387,Z387⟩,⟨(R u85 Z1186 85),Z6921,(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2112,(R u121 Z3142 121)⟩,⟨⟨(R Z694 u10 10),Z4592,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1402 27),(R (R Z7192 u10 10) u74 74),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2367,(R Z3311 u120 120)⟩,⟨⟨Z817,(R Z4901 u8 8),Z817,Z817⟩,⟨Z1548,(R (R Z7480 u54 54) u118 118),Z1548,Z1548⟩,(R Z2588 u118 118),Z3614⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4016 u8 8),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1031,Z6716,Z1031,Z1031⟩,Z1848,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u91 Z541 91),Z4344,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u56 Z1219 56),(R (R Z7006 u54 54) u118 118),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u44 Z2179 44),Z3196⟩,⟨⟨Z726,Z4676,Z726,Z726⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z7232 u10 10) u74 74),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2404,Z3359⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5029,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1585 91),(R (R Z7649 u54 54) u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2633,Z3663⟩⟩,⟨⟨⟨Z193,Z4095,Z193,Z193⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6824,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u101 Z1895 101),(R u57 Z2954 57)⟩,⟨⟨Z596,Z4448,Z596,Z596⟩,⟨(R Z1253 u120 120),(R (R Z7048 u10 10) u74 74),(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u44 Z2236 44),Z3245⟩,⟨⟨Z764,(R Z4766 u8 8),Z764,Z764⟩,⟨Z1507,(R (R Z7263 u10 10) u74 74),Z1507,Z1507⟩,(R u44 (R u40 Z2446 40) 44),Z3463⟩,⟨⟨Z922,Z5178,Z922,Z922⟩,⟨Z1634,(R (R Z7760 u54 54) u118 118),Z1634,Z1634⟩,(R u56 Z2665 56),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3783,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z927,(R Z5269 u36 36),Z927,Z927⟩,⟨Z1645,(R (R Z7784 u54 54) u118 118),Z1645,Z1645⟩,Z2682⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4116,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1107,Z6869,Z1107,Z1107⟩,(R u101 (R Z1904 u69 69) 101),(R u121 Z2975 121)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4472,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R Z7079 u54 54) u118 118),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,(R u44 (R Z2248 u36 36) 44),(R Z3260 u123 123)⟩,⟨⟨Z772,(R Z4794 u8 8),Z772,Z772⟩,⟨Z1513,(R (R (R (R Z7284 u10 10) u54 54) u74 74) u118 118),Z1513,Z1513⟩,(R u44 (R u40 Z2452 40) 44),Z3472⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z977 91),Z5394,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7849 u54 54) u118 118),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z334,Z4192,Z334,Z334⟩,⟨Z1167,(R (R Z6905 u10 10) u74 74),Z1167,Z1167⟩,(R u101 Z1997 101),(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z671,Z4544,Z671,Z671⟩,⟨(R u91 Z1388 91),(R (R Z7174 u10 10) u74 74),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2345,(R u56 Z3284 56)⟩,⟨⟨Z804,(R Z4857 u8 8),Z804,Z804⟩,⟨Z1536,(R (R Z7395 u54 54) u118 118),Z1536,Z1536⟩,Z2541,Z3570⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1016,(R Z5762 u36 36),Z1016,Z1016⟩,(R Z1787 u36 36),Z2858⟩,⟨⟨(R Z401 u104 104),Z4292,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1193,Z6940,Z1193,Z1193⟩,Z2134,Z3155⟩,⟨⟨Z706,Z4620,Z706,Z706⟩,⟨(R u91 Z1422 91),(R (R Z7200 u10 10) u74 74),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2377,(R Z3316 u120 120)⟩,⟨⟨Z822,(R Z4981 u36 36),Z822,Z822⟩,⟨(R u27 Z1554 27),(R (R Z7509 u54 54) u118 118),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2593 u118 118),Z3632⟩⟩,⟨⟨⟨Z180,(R Z4040 u8 8),Z180,Z180⟩,⟨Z1036,(R (R Z6748 u10 10) u74 74),Z1036,Z1036⟩,(R Z1867 u104 104),(R u121 Z2940 121)⟩,⟨⟨(R u91 Z554 91),(R Z4384 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1233,(R (R Z7031 u54 54) u118 118),Z1233,Z1233⟩,(R (R Z2219 u108 108) u123 123),(R Z3206 u118 118)⟩,⟨⟨Z740,Z4704,Z740,Z740⟩,⟨Z1483,(R (R Z7242 u10 10) u74 74),Z1483,Z1483⟩,Z2427,Z3378⟩,⟨⟨Z890,Z5085,Z890,Z890⟩,⟨(R u91 Z1596 91),(R (R Z7679 u54 54) u118 118),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2646 u123 123),Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,Z5292,Z931,Z931⟩,⟨Z1649,(R (R Z7794 u54 54) u118 118),Z1649,Z1649⟩,Z2689⟩,⟨⟨Z285,Z4136,Z285,Z285⟩,⟨(R u85 Z1123 85),Z6874,(R u85 Z1123 85),(R u85 Z1123 85)⟩,Z1958,(R u121 Z2979 121)⟩,⟨⟨Z621,Z4488,Z621,Z621⟩,⟨(R Z1355 u89 89),Z7124,(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u37 Z2291 37),(R u56 Z3266 56)⟩,⟨⟨Z776,(R Z4806 u8 8),Z776,Z776⟩,⟨Z1517,(R (R (R (R Z7291 u10 10) u54 54) u74 74) u118 118),Z1517,Z1517⟩,Z2471,Z3509⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z985,Z5443,Z985,Z985⟩,Z1712,(R u56 Z2811 56)⟩,⟨⟨(R Z350 u69 69),(R Z4216 u36 36),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1177 85),(R (R Z6911 u10 10) u74 74),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u56 (R u40 Z2019 40) 56),(R u57 Z3106 57)⟩,⟨⟨Z679,(R Z4560 u36 36),Z679,Z679⟩,⟨(R u27 Z1395 27),(R (R Z7179 u10 10) u74 74),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2355 u38 38),Z3296⟩,⟨⟨Z809,(R (R Z4862 u8 8) u36 36),Z809,Z809⟩,⟨Z1540,Z7429,Z1540,Z1540⟩,Z2570,Z3579⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3988 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1022,(R Z5776 u36 36),Z1022,Z1022⟩,Z1811,(R u56 (R u40 Z2869 40) 56)⟩,⟨⟨(R Z405 u104 104),Z4312,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1202,Z6976,Z1202,Z1202⟩,(R (R Z2165 u74 74) u108 108),(R Z3180 u54 54)⟩,⟨⟨Z713,Z4640,Z713,Z713⟩,⟨(R u91 Z1426 91),(R (R Z7206 u10 10) u74 74),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2381,Z3337⟩,⟨⟨Z827,(R Z5014 u36 36),Z827,Z827⟩,⟨(R u27 Z1565 27),(R (R Z7554 u54 54) u118 118),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2615 u59 59),Z3641⟩⟩,⟨⟨⟨Z186,Z4060,Z186,Z186⟩,⟨Z1040,(R (R Z6759 u10 10) u74 74),Z1040,Z1040⟩,(R u37 Z1879 37),(R u57 Z2947 57)⟩,⟨⟨Z560,Z4416,Z560,Z560⟩,⟨Z1241,(R (R Z7038 u10 10) u74 74),Z1241,Z1241⟩,(R u44 Z2224 44),Z3211⟩,⟨⟨Z753,Z4732,Z753,Z753⟩,⟨Z1500,(R (R Z7248 u10 10) u74 74),Z1500,Z1500⟩,Z2434,Z3385⟩,⟨⟨Z901,Z5115,Z901,Z901⟩,⟨Z1620,(R (R Z7685 u54 54) u118 118),Z1620,Z1620⟩,Z2651,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R Z5374 u36 36),Z935,Z935⟩,⟨Z1653,Z7836,Z1653,Z1653⟩,(R Z2696 u120 120)⟩,⟨⟨(R Z296 u69 69),(R Z4152 u36 36),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1129 85),(R (R Z6882 u54 54) u118 118),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u40 (R u37 Z1962 37) 40),Z2998⟩,⟨⟨Z647,Z4512,Z647,Z647⟩,⟨(R u27 Z1363 27),(R (R Z7160 u54 54) u118 118),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u101 Z2311 101),(R u56 Z3273 56)⟩,⟨⟨Z781,(R Z4827 u8 8),Z781,Z781⟩,⟨Z1527,(R (R Z7340 u54 54) u118 118),Z1527,Z1527⟩,(R (R Z2486 u104 104) u108 108),Z3539⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1001,(R Z5548 u36 36),Z1001,Z1001⟩,Z1752,Z2847⟩,⟨⟨Z382,Z4252,Z382,Z382⟩,⟨Z1182,(R (R Z6915 u10 10) u74 74),Z1182,Z1182⟩,(R u121 Z2096 121),(R u121 Z3136 121)⟩,⟨⟨Z686,(R Z4580 u36 36),Z686,Z686⟩,⟨(R u27 Z1399 27),(R (R Z7186 u10 10) u74 74),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2362,Z3303⟩,⟨⟨Z813,(R Z4869 u8 8),Z813,Z813⟩,⟨Z1545,Z7457,Z1545,Z1545⟩,Z2582,Z3596⟩⟩,⟨⟨⟨Z141,(R Z4004 u8 8),Z141,Z141⟩,⟨Z1028,Z5799,Z1028,Z1028⟩,Z1815,(R u56 (R Z2881 u54 54) 56)⟩,⟨⟨(R u27 Z518 27),Z4328,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u56 Z1210 56),(R (R Z6998 u54 54) u118 118),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R (R Z2169 u74 74) u108 108),Z3187⟩,⟨⟨(R Z722 u74 74),Z4664,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1430 91),(R (R Z7213 u10 10) u74 74),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2392,Z3353⟩,⟨⟨(R u65 Z859 65),Z5021,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1572 27),(R (R Z7564 u54 54) u118 118),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2626,Z3647⟩⟩,⟨⟨⟨Z190,Z4088,Z190,Z190⟩,⟨(R u85 Z1073 85),Z6767,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u101 Z1891 101),(R u57 Z2951 57)⟩,⟨⟨(R u44 Z583 44),Z4436,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1250 u120 120),(R (R Z7043 u10 10) u74 74),(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R u44 Z2230 44),Z3239⟩,⟨⟨Z759,(R Z4759 u8 8),Z759,Z759⟩,⟨Z1504,(R (R Z7255 u10 10) u74 74),Z1504,Z1504⟩,Z2439,Z3441⟩,⟨⟨Z918,(R Z5138 u36 36),Z918,Z918⟩,⟨Z1630,(R (R Z7727 u54 54) u118 118),Z1630,Z1630⟩,(R u56 Z2658 56),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z954 27),Z5382,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1657,(R (R Z7841 u54 54) u118 118),Z1657,Z1657⟩,(R u101 Z2738 101)⟩,⟨⟨(R Z322 u8 8),Z4168,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1138,Z6899,Z1138,Z1138⟩,(R u37 Z1973 37),Z3091⟩,⟨⟨(R Z666 u69 69),Z4524,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1379 91),(R (R Z7167 u54 54) u118 118),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u101 Z2322 101),(R u56 Z3278 56)⟩,⟨⟨Z796,(R Z4842 u8 8),Z796,Z796⟩,⟨Z1531,(R (R Z7367 u54 54) u118 118),Z1531,Z1531⟩,(R u121 Z2516 121),Z3564⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1012,(R Z5711 u36 36),Z1012,Z1012⟩,Z1761,(R Z2854 u120 120)⟩,⟨⟨Z390,Z4272,Z390,Z390⟩,⟨(R u85 Z1187 85),Z6926,(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2117,(R u121 Z3143 121)⟩,⟨⟨Z699,Z4596,Z699,Z699⟩,⟨(R u27 Z1403 27),(R (R Z7196 u10 10) u74 74),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2368,(R Z3312 u120 120)⟩,⟨⟨Z818,(R Z4911 u36 36),Z818,Z818⟩,⟨Z1549,(R (R Z7483 u54 54) u118 118),Z1549,Z1549⟩,(R Z2589 u118 118),Z3615⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4020 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1032,(R (R Z6728 u54 54) u118 118),Z1032,Z1032⟩,Z1854,(R u121 Z2931 121)⟩,⟨⟨(R u91 Z544 91),Z4348,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1228,(R (R Z7024 u54 54) u118 118),Z1228,Z1228⟩,Z2207,Z3197⟩,⟨⟨Z728,Z4684,Z728,Z728⟩,⟨(R Z1470 u25 25),(R (R (R (R Z7235 u10 10) u54 54) u74 74) u118 118),(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2406,Z3372⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5033,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1586 91),Z7654,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2639,Z3689⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4096,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z6826 u54 54) u118 118),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u101 Z1896 101),(R u57 Z2955 57)⟩,⟨⟨Z608,Z4452,Z608,Z608⟩,⟨Z1307,(R (R (R (R Z7050 u10 10) u54 54) u74 74) u118 118),Z1307,Z1307⟩,(R u44 Z2239 44),Z3246⟩,⟨⟨Z765,(R Z4777 u8 8),Z765,Z765⟩,⟨Z1508,(R (R Z7279 u10 10) u74 74),Z1508,Z1508⟩,(R u44 Z2448 44),Z3465⟩,⟨⟨Z923,Z5180,Z923,Z923⟩,⟨Z1635,Z7761,Z1635,Z1635⟩,Z2675,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3784,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z928,(R Z5270 u36 36),Z928,Z928⟩,⟨Z1646,(R (R Z7788 u54 54) u118 118),Z1646,Z1646⟩,Z2683⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4120,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1109,Z6870,Z1109,Z1109⟩,(R u101 Z1936 101),(R u121 Z2976 121)⟩,⟨⟨(R Z616 u108 108),(R Z4476 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1344,Z7083,Z1344,Z1344⟩,(R u44 (R Z2249 u36 36) 44),(R Z3263 u123 123)⟩,⟨⟨Z773,(R Z4796 u8 8),Z773,Z773⟩,⟨Z1514,(R (R Z7285 u10 10) u74 74),Z1514,Z1514⟩,(R u44 (R u40 Z2453 40) 44),Z3475⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z979 91),Z5400,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7850 u54 54) u118 118),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2806⟩,⟨⟨(R Z347 u69 69),Z4196,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1170 u21 21),(R (R Z6906 u10 10) u74 74),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u101 Z1998 101),(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z673,Z4548,Z673,Z673⟩,⟨(R u91 Z1390 91),(R (R Z7176 u10 10) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2348,Z3291⟩,⟨⟨Z805,(R (R Z4859 u8 8) u36 36),Z805,Z805⟩,⟨Z1537,(R (R Z7396 u54 54) u118 118),Z1537,Z1537⟩,Z2557,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3976 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1018,(R Z5765 u36 36),Z1018,Z1018⟩,(R Z1788 u36 36),(R u56 (R u40 Z2865 40) 56)⟩,⟨⟨(R Z402 u104 104),Z4296,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1194,(R (R Z6943 u54 54) u118 118),Z1194,Z1194⟩,Z2148,Z3158⟩,⟨⟨Z707,Z4624,Z707,Z707⟩,⟨(R u91 Z1423 91),(R (R Z7203 u10 10) u74 74),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2378,Z3317⟩,⟨⟨Z823,Z4988,Z823,Z823⟩,⟨(R u27 Z1558 27),(R (R Z7519 u54 54) u118 118),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2594,Z3633⟩⟩,⟨⟨⟨Z182,(R Z4044 u8 8),Z182,Z182⟩,⟨Z1037,(R (R Z6750 u10 10) u74 74),Z1037,Z1037⟩,(R Z1868 u108 108),(R u121 Z2942 121)⟩,⟨⟨(R u91 Z555 91),Z4388,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1235,(R (R Z7034 u54 54) u118 118),Z1235,Z1235⟩,(R (R Z2220 u108 108) u123 123),(R Z3208 u118 118)⟩,⟨⟨Z747,Z4708,Z747,Z747⟩,⟨(R u85 Z1487 85),(R (R Z7243 u10 10) u74 74),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2429,Z3380⟩,⟨⟨Z894,Z5089,Z894,Z894⟩,⟨(R u91 Z1597 91),Z7680,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2647,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,Z5329,Z932,Z932⟩,⟨Z1650,(R (R Z7795 u54 54) u118 118),Z1650,Z1650⟩,Z2693⟩,⟨⟨Z287,Z4140,Z287,Z287⟩,⟨(R u85 Z1124 85),(R (R Z6875 u54 54) u118 118),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u40 (R u37 Z1959 37) 40),(R u121 Z2980 121)⟩,⟨⟨Z639,Z4496,Z639,Z639⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z7134 u54 54) u118 118),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u101 Z2304 101),(R u56 Z3269 56)⟩,⟨⟨Z777,(R Z4810 u8 8),Z777,Z777⟩,⟨Z1518,Z7296,Z1518,Z1518⟩,Z2477,Z3510⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,(R Z5532 u36 36),Z989,Z989⟩,(R (R Z1733 u36 36) u38 38),(R u56 Z2813 56)⟩,⟨⟨(R Z352 u69 69),Z4220,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1178 85),(R (R Z6912 u10 10) u74 74),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R u57 Z3112 57)⟩,⟨⟨Z680,(R Z4564 u36 36),Z680,Z680⟩,⟨(R u27 Z1396 27),(R (R Z7182 u10 10) u74 74),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2356,Z3297⟩,⟨⟨Z810,(R (R Z4863 u8 8) u36 36),Z810,Z810⟩,⟨Z1541,Z7438,Z1541,Z1541⟩,Z2571,Z3586⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3992 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1025,(R Z5780 u36 36),Z1025,Z1025⟩,Z1812,(R u56 (R u40 Z2876 40) 56)⟩,⟨⟨(R u65 Z443 65),Z4316,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u56 Z1205 56),(R (R Z6979 u54 54) u118 118),(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R (R Z2166 u74 74) u108 108),Z3181⟩,⟨⟨Z717,Z4644,Z717,Z717⟩,⟨(R u91 Z1427 91),(R (R Z7210 u10 10) u74 74),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2382,Z3339⟩,⟨⟨Z828,(R Z5018 u36 36),Z828,Z828⟩,⟨(R u27 Z1566 27),(R (R Z7558 u54 54) u118 118),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2616 u59 59),Z3642⟩⟩,⟨⟨⟨Z187,Z4072,Z187,Z187⟩,⟨Z1041,(R (R Z6760 u10 10) u74 74),Z1041,Z1041⟩,(R (R u37 Z1888 37) u38 38),(R u57 Z2948 57)⟩,⟨⟨Z565,Z4424,Z565,Z565⟩,⟨Z1244,(R (R Z7039 u10 10) u74 74),Z1244,Z1244⟩,(R u44 Z2226 44),(R Z3233 u59 59)⟩,⟨⟨Z754,(R Z4736 u8 8),Z754,Z754⟩,⟨Z1501,(R (R Z7251 u10 10) u74 74),Z1501,Z1501⟩,Z2435,Z3386⟩,⟨⟨Z908,Z5116,Z908,Z908⟩,⟨Z1626,(R (R Z7694 u54 54) u118 118),Z1626,Z1626⟩,(R u56 Z2652 56),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,(R Z5376 u36 36),Z936,Z936⟩,⟨Z1654,(R (R Z7837 u54 54) u118 118),Z1654,Z1654⟩,(R Z2698 u120 120)⟩,⟨⟨(R Z297 u69 69),Z4156,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1132,(R (R Z6884 u10 10) u74 74),Z1132,Z1132⟩,(R u37 Z1969 37),Z3052⟩,⟨⟨Z656,(R Z4515 u36 36),Z656,Z656⟩,⟨(R u27 Z1364 27),Z7163,(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u101 Z2313 101),(R u56 Z3275 56)⟩,⟨⟨Z783,(R Z4836 u8 8),Z783,Z783⟩,⟨Z1528,Z7347,Z1528,Z1528⟩,(R (R Z2487 u104 104) u108 108),Z3540⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1003,Z5587,Z1003,Z1003⟩,Z1758,Z2850⟩,⟨⟨Z384,Z4256,Z384,Z384⟩,⟨Z1183,Z6917,Z1183,Z1183⟩,(R u121 Z2100 121),(R u121 Z3137 121)⟩,⟨⟨Z687,(R Z4584 u36 36),Z687,Z687⟩,⟨(R u27 Z1400 27),(R (R Z7188 u10 10) u74 74),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2365,Z3306⟩,⟨⟨Z815,(R Z4874 u8 8),Z815,Z815⟩,⟨Z1546,Z7474,Z1546,Z1546⟩,Z2583,Z3602⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4008 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1029,Z5820,Z1029,Z1029⟩,Z1817,(R u57 Z2915 57)⟩,⟨⟨(R u27 Z522 27),(R Z4332 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u56 Z1214 56),Z7003,(R u56 Z1214 56),(R u56 Z1214 56)⟩,Z2170,Z3188⟩,⟨⟨(R Z723 u74 74),Z4668,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1446,(R (R Z7227 u10 10) u74 74),Z1446,Z1446⟩,Z2401,Z3355⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5022,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1580 91),(R (R Z7565 u54 54) u118 118),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2630,Z3651⟩⟩,⟨⟨⟨Z191,Z4092,Z191,Z191⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z6776 u54 54) u118 118),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u101 Z1892 101),(R u57 Z2952 57)⟩,⟨⟨(R u44 Z585 44),Z4440,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1251 u120 120),(R (R Z7044 u10 10) u74 74),(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u44 Z2233 44),Z3240⟩,⟨⟨Z760,(R Z4761 u8 8),Z760,Z760⟩,⟨Z1505,(R (R Z7259 u10 10) u74 74),Z1505,Z1505⟩,(R u44 (R u40 Z2440 40) 44),Z3443⟩,⟨⟨Z920,(R Z5150 u36 36),Z920,Z920⟩,⟨Z1631,(R (R Z7730 u54 54) u118 118),Z1631,Z1631⟩,(R u56 Z2660 56),Z3753⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3858,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z967 91),Z5383,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1658,(R (R Z7843 u54 54) u118 118),Z1658,Z1658⟩,(R u101 Z2740 101)⟩,⟨⟨(R Z323 u8 8),Z4180,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1147 u118 118),(R (R Z6901 u10 10) u74 74),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u37 Z1974 37),Z3093⟩,⟨⟨(R Z668 u69 69),Z4528,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1380 91),(R (R Z7170 u54 54) u118 118),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2329,(R u56 Z3279 56)⟩,⟨⟨(R Z799 u8 8),(R Z4846 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1532,(R (R Z7385 u54 54) u118 118),Z1532,Z1532⟩,(R u121 Z2523 121),Z3566⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1013,(R Z5714 u36 36),Z1013,Z1013⟩,Z1762,(R Z2855 u120 120)⟩,⟨⟨Z391,(R Z4276 u36 36),Z391,Z391⟩,⟨(R u85 Z1188 85),(R (R Z6929 u54 54) u118 118),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u44 Z2119 44),(R u121 Z3144 121)⟩,⟨⟨Z700,Z4604,Z700,Z700⟩,⟨(R u27 Z1404 27),(R (R Z7197 u10 10) u74 74),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2371,Z3313⟩,⟨⟨Z819,(R Z4942 u36 36),Z819,Z819⟩,⟨Z1550,(R (R Z7486 u54 54) u118 118),Z1550,Z1550⟩,(R Z2590 u118 118),Z3616⟩⟩,⟨⟨⟨Z172,(R Z4024 u8 8),Z172,Z172⟩,⟨Z1033,(R (R Z6731 u10 10) u74 74),Z1033,Z1033⟩,Z1860,(R u121 Z2932 121)⟩,⟨⟨(R u91 Z546 91),Z4360,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1229,Z7025,Z1229,Z1229⟩,Z2211,Z3200⟩,⟨⟨Z733,Z4688,Z733,Z733⟩,⟨(R u85 Z1475 85),(R (R Z7237 u10 10) u74 74),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2414,Z3373⟩,⟨⟨Z883,Z5039,Z883,Z883⟩,⟨(R u91 Z1590 91),(R (R Z7657 u54 54) u118 118),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2641 u123 123),Z3690⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4100,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z6845 u54 54) u118 118),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u101 Z1898 101),(R u57 Z2956 57)⟩,⟨⟨(R Z612 u74 74),Z4460,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1318,(R (R Z7051 u10 10) u74 74),Z1318,Z1318⟩,(R u44 Z2242 44),Z3247⟩,⟨⟨Z768,(R Z4781 u8 8),Z768,Z768⟩,⟨Z1510,(R (R (R (R Z7280 u10 10) u54 54) u74 74) u118 118),Z1510,Z1510⟩,(R u40 Z2449 40),Z3469⟩,⟨⟨Z924,Z5184,Z924,Z924⟩,⟨Z1640,(R (R Z7763 u54 54) u118 118),Z1640,Z1640⟩,Z2676,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24926 ok24926)
