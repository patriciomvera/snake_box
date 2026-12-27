import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s38256 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326229) (lf 6493992582353198022670) (lf 57349)) (node (lf 1417261) (lf 1026919680415924276) (lf 8781442902787499622436) (lf 1417261)) (node (lf 57729796874309) (lf 1144037459110920232) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 1112485875990003748) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2214715405) (lf 3260747) (lf 6493947549655459119124) (lf 2214715405)) (node (lf 1532083) (lf 1026943869671735392) (lf 129757136912476) (lf 1532083)) (node (lf 12396644407632502292552) (lf 9298113871936450363438) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16040943791) (lf 1112510067527876678) (lf 16040943791) (lf 16040943791))) (node (node (lf 85232590957988797898440714) (lf 3473789) (lf 9445777882225291624468) (lf 85232590957988797898440714)) (node (lf 138001528627387) (lf 1135001672419213340) (lf 1071984262045827140) (lf 138001528627387)) (node (lf 14832853203) (lf 8486466154184659615816) (lf 14832853203) (lf 14832853203)) (node (lf 974951) (lf 8707556834106585333772) (lf 974951) (lf 974951))) (node (node (lf 2214846493) (lf 1035935127282958366) (lf 108862389141536) (lf 2214846493)) (node (lf 17114325151) (lf 7895981169550786134046) (lf 17114325151) (lf 17114325151)) (node (lf 53332689952801) (lf 1112518859728715788) (lf 53332689952801) (lf 53332689952801)) (node (lf 2089087) (lf 8117459182130410602508) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3408169) (lf 122055320911886) (lf 1335443)) (node (lf 130304007577741) (lf 1144021520219095098) (lf 8191345250811324891172) (lf 130304007577741)) (node (lf 1794253) (lf 9297969755648862617644) (lf 1794253) (lf 1794253)) (node (lf 128108608659657) (lf 1153057305299779620) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14161191059) (lf 3162463) (lf 8781370836397368541204) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 1117019164512288870) (lf 1071953475719954480) (lf 6936804533563976614036)) (node (lf 134705007206549) (lf 9371909858729212428340) (lf 134705007206549) (lf 134705007206549)) (node (lf 140753462198504) (lf 1044956071842349148) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 33537051025421) (lf 878307490654584856) (lf 738675006653104154) (lf 33537051025421)) (node (lf 68723570860077) (lf 1135006070465789980) (lf 8781713137456840015942) (lf 68723570860077)) (node (lf 105181121531399715726983244) (lf 9298185950421209350228) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8523849851) (lf 90169349013516) (lf 8523849851) (lf 8523849851))) (node (node (lf 123156108132504) (lf 117660831105064) (lf 7305757417884556427296) (lf 123156108132504)) (node (lf 141300197744801) (lf 9298275992726942973982) (lf 141300197744801) (lf 141300197744801)) (node (lf 140752589668572) (lf 1044933529370951694) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023841345) (lf 9445723834631716569100) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10134610055) (lf 3359031) (lf 8117414147233648443406) (lf 10134610055)) (node (lf 91277957943850287122137102) (lf 963880284506996808) (lf 130853695766576) (lf 91277957943850287122137102)) (node (lf 7315529805) (lf 8412616112101741101100) (lf 7315529805) (lf 7315529805)) (node (lf 16846266603) (lf 15973376110) (lf 16846266603) (lf 16846266603))) (node (node (lf 98966248267922) (lf 3539303) (lf 792714902841458708) (lf 98966248267922)) (node (lf 1466519) (lf 9150593950447406153752) (lf 8707908134668730171440) (lf 1466519)) (node (lf 1108007568553853078) (lf 8412724206189379584058) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023603) (lf 7305550241306580729868) (lf 2023603) (lf 2023603))) (node (node (lf 1302559) (lf 107214463729692) (lf 8117414153830718210074) (lf 1302559)) (node (lf 139100906021045) (lf 1117002666804314140) (lf 9445732885811436437596) (lf 139100906021045)) (node (lf 69825498701911) (lf 9371981942711529554020) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889492573) (lf 9395896332) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 55528894341157) (lf 864785695783780396) (lf 990879885126402080) (lf 55528894341157)) (node (lf 1597507) (lf 1008901980485435432) (lf 1597507) (lf 1597507)) (node (lf 59930430971941) (lf 1112519959777230868) (lf 59930430971941) (lf 59930430971941)) (node (lf 17249067201) (lf 6936642382528994508814) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1269899) (lf 3473729) (lf 990869989521752078) (lf 1269899)) (node (lf 3288719405) (lf 1117009265149542484) (lf 15838576708) (lf 3288719405)) (node (lf 5436465167) (lf 9298167914032467279916) (lf 5436465167) (lf 5436465167)) (node (lf 16980484325) (lf 108863664209988) (lf 16980484325) (lf 16980484325))) (node (node (lf 14429642887) (lf 3391859) (lf 8117459186528457113620) (lf 14429642887)) (node (lf 3825541145) (lf 123151745089564) (lf 1044943972181000260) (lf 3825541145)) (node (lf 8120868889) (lf 9298113881832055013440) (lf 8120868889) (lf 8120868889)) (node (lf 7852564565) (lf 666609716033650700) (lf 7852564565) (lf 7852564565))) (node (node (lf 105014166282383) (lf 136352529055772) (lf 9445795899922336022554) (lf 105014166282383)) (node (lf 8523358271) (lf 1144037459110920220) (lf 8523358271) (lf 8523358271)) (node (lf 140202699579551) (lf 1112485874379390988) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224719085) (lf 846753700323491852) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6912598055) (lf 878307492130979886) (lf 103365099356196) (lf 6912598055)) (node (lf 98531217785703672605851654) (lf 1144019866924613672) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008066820260004) (lf 1112492472791433248) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3547567) (lf 8191048001141289992206) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 90119) (lf 3195163) (lf 738668409583337486) (lf 90119)) (node (lf 33538393350157) (lf 1135014320561684532) (lf 90165322743844) (lf 33538393350157)) (node (lf 15570903238) (lf 1117019159478976552) (lf 15570903238) (lf 15570903238)) (node (lf 57731273498665) (lf 891811143516471332) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5436088335) (lf 3211601) (lf 8117261028144852451348) (lf 5436088335)) (node (lf 33538930286629) (lf 1117015865977405536) (lf 129757271130206) (lf 33538930286629)) (node (lf 14698586323) (lf 7084387492795500675124) (lf 14698586323) (lf 14698586323)) (node (lf 17114718383) (lf 1112519963132674118) (lf 17114718383) (lf 17114718383))) (node (node (lf 837756402512576650) (lf 3408255) (lf 87971265249306) (lf 837756402512576650)) (node (lf 9224227824150620029082) (lf 900815587817930780) (lf 1044943972181082182) (lf 9224227824150620029082)) (node (lf 16846151899) (lf 9150593976835685220424) (lf 16846151899) (lf 16846151899)) (node (lf 2023655) (lf 87970325725196) (lf 2023655) (lf 2023655))) (node (node (lf 2214830105) (lf 1144021518340046878) (lf 127554087092256) (lf 2214830105)) (node (lf 70922862469153) (lf 9297933719155262193694) (lf 70922862469153) (lf 70922862469153)) (node (lf 70925010313297) (lf 1153057303689166860) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358887647) (lf 8781541968785162420236) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1409392645) (lf 3522857) (lf 140747018862606) (lf 1409392645)) (node (lf 130304812884109) (lf 1008911878976176192) (lf 8707863092075386617892) (lf 130304812884109)) (node (lf 1794255) (lf 7896044227642150830124) (lf 1794255) (lf 1794255)) (node (lf 15638241481) (lf 1466436) (lf 15638241481) (lf 15638241481))) (node (node (lf 1220629) (lf 3318163) (lf 738671708118220820) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1135043458626453624) (lf 8707755012281399296048) (lf 9002857884217955877012)) (node (lf 134154714497172) (lf 9298023806540972556346) (lf 134154714497172) (lf 134154714497172)) (node (lf 140753327947952) (lf 1112519964743286878) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 33537319477269) (lf 1008913529116033048) (lf 96767358402586) (lf 33537319477269)) (node (lf 68723839311925) (lf 1008908577555300380) (lf 1062970465587003472) (lf 68723839311925)) (node (lf 105181121531399715324264476) (lf 8412724221582542372950) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16980599019) (lf 7305649320498383061004) (lf 16980599019) (lf 16980599019))) (node (node (lf 1335331) (lf 125357412614184) (lf 8781496943784004911136) (lf 1335331)) (node (lf 141300197728433) (lf 900814488306286632) (lf 141300197728433) (lf 141300197728433)) (node (lf 140752589668512) (lf 1112477078823108628) (lf 140752589668512) (lf 140752589668512)) (node (lf 70926889590881) (lf 9445732841830971326476) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13356032135) (lf 3506487) (lf 78070694838286) (lf 13356032135)) (node (lf 131404458762415) (lf 1117002668079775816) (lf 12617121852) (lf 131404458762415)) (node (lf 5167947789) (lf 9371846803936382615596) (lf 5167947789) (lf 5167947789)) (node (lf 1941613) (lf 98418102403120) (lf 1941613) (lf 1941613))) (node (node (lf 116560313385109) (lf 3539307) (lf 8191147083631627206676) (lf 116560313385109)) (node (lf 1368215) (lf 954849988058529820) (lf 1153024867290349628) (lf 1368215)) (node (lf 8120885333) (lf 9371954898024021098554) (lf 8120885333) (lf 8120885333)) (node (lf 1859795) (lf 8559928838321111941132) (lf 1859795) (lf 1859795))) (node (node (lf 17044242358287) (lf 109960491499548) (lf 1044919782925172762) (lf 17044242358287)) (node (lf 139101174472877) (lf 1026937269984591900) (lf 9445795936206219739228) (lf 139101174472877)) (node (lf 69825364418591) (lf 1112467182681440268) (lf 69825364418591) (lf 69825364418591)) (node (lf 68726792364093) (lf 129751768203276) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88255274414894044227608580) (lf 1008900883859898412) (lf 1071944679627030560) (lf 88255274414894044227608580)) (node (lf 1728707) (lf 1144009971319816232) (lf 1728707) (lf 1728707)) (node (lf 107598678076773038304280644) (lf 98416626008090) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304224751809) (lf 8117234003248553295886) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 11543879818) (lf 3195205) (lf 1071934784022380558) (lf 11543879818)) (node (lf 35737416605737) (lf 1144030866671910996) (lf 120959567364166) (lf 35737416605737)) (node (lf 7449862223) (lf 9298185928430976794668) (lf 7449862223) (lf 7449862223)) (node (lf 16980484269) (lf 16576544836) (lf 16980484269) (lf 16980484269))) (node (node (lf 10330428900450345598996) (lf 3375481) (lf 999880487445594132) (lf 10330428900450345598996)) (node (lf 12416622745) (lf 138546786926620) (lf 122052099571780) (lf 12416622745)) (node (lf 8120770585) (lf 9371954901322555981888) (lf 8120770585) (lf 8120770585)) (node (lf 16712114405) (lf 8707529812508821061644) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014032031887) (lf 107212987236382) (lf 738678304382681120) (lf 105014032031887)) (node (lf 4228243487) (lf 1144039658134208540) (lf 4228243487) (lf 4228243487)) (node (lf 9371954918371161129118) (lf 135799081828364) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224653501) (lf 8707709956493916209164) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15503581351) (lf 1026916381881040942) (lf 120957285662756) (lf 15503581351)) (node (lf 127008023044231) (lf 1135017065582231592) (lf 127008023044231) (lf 127008023044231)) (node (lf 61029808365639) (lf 98417028759584) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244301) (lf 87970459942926) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 8707601871202370748430) (lf 77978150488493595035746308)) (node (lf 59927477723173) (lf 954870335869190202) (lf 8117459195324550135844) (lf 59927477723173)) (node (lf 647235) (lf 1144052852273938472) (lf 647235) (lf 647235)) (node (lf 66527500738633) (lf 135800692539428) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436219405) (lf 3211609) (lf 6051252713483388846100) (lf 5436219405)) (node (lf 93091568007182266614972436) (lf 1144037463741677664) (lf 846773491532791856) (lf 93091568007182266614972436)) (node (lf 14698569875) (lf 8412580087702768582708) (lf 14698569875) (lf 14698569875)) (node (lf 16040960177) (lf 135805256138832) (lf 16040960177) (lf 16040960177))) (node (node (lf 8043618172539877081226) (lf 3277185) (lf 720660608143589402) (lf 8043618172539877081226)) (node (lf 35738222026805) (lf 1116988373152940060) (lf 8191345269503022563398) (lf 35738222026805)) (node (lf 1810525) (lf 9372062992111659581512) (lf 1810525) (lf 1810525)) (node (lf 8658034793) (lf 7305631306099873546252) (lf 8658034793) (lf 8658034793))) (node (node (lf 4362346521) (lf 107214061027368) (lf 792721499911225376) (lf 4362346521)) (node (lf 96718788228421268288176160) (lf 8265096195010743402526) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 6510223393) (lf 806241099852414990) (lf 6510223393) (lf 6510223393)) (node (lf 9445881521099734106334) (lf 1044912086343876620) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 8117360104038119899150) (lf 4630683653)) (node (lf 1062952877965025420) (lf 1035935129564659776) (lf 103365904662576) (lf 1062952877965025420)) (node (lf 1925315) (lf 9297996777246626889772) (lf 1925315) (lf 1925315)) (node (lf 1925227) (lf 2023504) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 3375461) (lf 8781388850795878055956) (lf 46732801187861)) (node (lf 93696104730989123072213014) (lf 1144052856904466556) (lf 1062946276331094064) (lf 93696104730989123072213014)) (node (lf 5839151175) (lf 9371846811632964010042) (lf 5839151175) (lf 5839151175)) (node (lf 2023669) (lf 5460875833932270125068) (lf 2023669) (lf 2023669))) (node (node (lf 51131384602653) (lf 1135014318682636312) (lf 122056126218266) (lf 51131384602653)) (node (lf 33538661785629) (lf 900825483422728220) (lf 1062971565098647632) (lf 33538661785629)) (node (lf 139103322218701) (lf 9298185957018279116896) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114816699) (lf 8560027917512914272268) (lf 17114816699) (lf 17114816699))) (node (node (lf 15235063971) (lf 138551552344104) (lf 1044923081460056096) (lf 15235063971)) (node (lf 141300197695649) (lf 1026915279751708712) (lf 141300197695649) (lf 141300197695649)) (node (lf 15772459235) (lf 846775146168942612) (lf 15772459235) (lf 15772459235)) (node (lf 14167680481138641207360) (lf 8781713105571002810380) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 1638534) (lf 3440955) (lf 1062927584633323534) (lf 1638534)) (node (lf 855780697969049742) (lf 963886881576763476) (lf 129754989428796) (lf 855780697969049742)) (node (lf 15906611405) (lf 9150539918246993887276) (lf 15906611405) (lf 15906611405)) (node (lf 13429788191944845590572) (lf 1112510066051481648) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5838725143) (lf 3260781) (lf 846758098370002964) (lf 5838725143)) (node (lf 1515577) (lf 1116979577059786780) (lf 8560181066288524214332) (lf 1515577)) (node (lf 6510272537) (lf 9371972912422530613306) (lf 6510272537) (lf 6510272537)) (node (lf 2007157) (lf 5682263784414951669772) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572614550798358) (lf 117657073008668) (lf 1044919782925271066) (lf 86441664369572614550798358)) (node (lf 1135012671898730676) (lf 1144030862041055260) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 105785658228184424395685918) (lf 1112473779751305228) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 114852565098911132447113276) (lf 7305703363693911605260) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 98967590576290) (lf 1035935128222482476) (lf 8707854082677108604960) (lf 98967590576290)) (node (lf 97926090784102505085681668) (lf 1026922976333217832) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304034852) (lf 1112510064575086618) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 17249018081) (lf 9445399576558056931342) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2080497671) (lf 3342661) (lf 8707854072781503954958) (lf 2080497671)) (node (lf 106114751783085) (lf 1026938372113596502) (lf 14764703824) (lf 106114751783085)) (node (lf 16040714439) (lf 9372062976718496792620) (lf 16040714439) (lf 16040714439)) (node (lf 9298226494919463764140) (lf 127555362160708) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10805780629) (lf 3473785) (lf 1153002877057892372) (lf 10805780629)) (node (lf 16711622809) (lf 837764092583575580) (lf 140746078945348) (lf 16711622809)) (node (lf 12691900407449651839000) (lf 9372081002112122585152) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 16980549845) (lf 6051225687487578062860) (lf 16980549845) (lf 16980549845))) (node (node (lf 7010483411371519295630) (lf 878307491057238046) (lf 8191093047033168429088) (lf 7010483411371519295630)) (node (lf 12953575599) (lf 1144050653250650140) (lf 12953575599) (lf 12953575599)) (node (lf 6510338141) (lf 76973800554508) (lf 6510338141) (lf 6510338141)) (node (lf 139104664395965) (lf 76971183210508) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 57727649128485) (lf 1135014320159031342) (lf 130852890460196) (lf 57727649128485)) (node (lf 1646665) (lf 1026937269984591912) (lf 1646665) (lf 1646665)) (node (lf 131407277777095) (lf 1112511164489383968) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162383) (lf 7305631307199385174030) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 9530015758) (lf 1597575)) (node (lf 97318390243469) (lf 1035935129162006586) (lf 1044925280483409956) (lf 97318390243469)) (node (lf 876635) (lf 9297942734051098345516) (lf 876635) (lf 876635)) (node (lf 13282196222757368004680) (lf 1112518861339328548) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1204243) (lf 3195229) (lf 720657309608706068) (lf 1204243)) (node (lf 103915996881045) (lf 1135032459752079460) (lf 990888681219326000) (lf 103915996881045)) (node (lf 6241820693) (lf 8412616116499787612212) (lf 6241820693) (lf 6241820693)) (node (lf 17248919785) (lf 140749501890640) (lf 17248919785) (lf 17248919785))) (node (node (lf 51129505521691) (lf 107212584583192) (lf 9445453626350655242266) (lf 51129505521691)) (node (lf 33539064504365) (lf 864790088797028380) (lf 9445723866517553774662) (lf 33539064504365)) (node (lf 68725987057749) (lf 8412724220483030745172) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315284664) (lf 8560009903114404757516) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 123705863954585) (lf 107215269134376) (lf 8560081971703559094304) (lf 123705863954585)) (node (lf 106115691421857) (lf 8412724190796216795166) (lf 106115691421857) (lf 106115691421857)) (node (lf 141302345490653) (lf 98415820800014) (lf 141302345490653) (lf 141302345490653)) (node (lf 9408965512754617893054) (lf 8191345237617185357836) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1171591) (lf 3424565) (lf 8781442890692871716878) (lf 1171591)) (node (lf 26941189316623) (lf 1135014321366990912) (lf 120958090969136) (lf 26941189316623)) (node (lf 8634058124478226382986) (lf 9371810775139363586092) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8255299691) (lf 16577708126) (lf 8255299691) (lf 8255299691))) (node (node (lf 83418980840616371454885892) (lf 3359079) (lf 9932767252) (lf 83418980840616371454885892)) (node (lf 1515671) (lf 9150485864056349065240) (lf 8560280138883256778800) (lf 1515671)) (node (lf 122609976533143) (lf 9298113878533520130106) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007219) (lf 78074720927756) (lf 2007219) (lf 2007219))) (node (node (lf 51131384569869) (lf 13086556188) (lf 792718202181648410) (lf 51131384569869)) (node (lf 106115557187765) (lf 954873077803057180) (lf 1071984262045827152) (lf 106115557187765)) (node (lf 1135030266232520908) (lf 9372063005305799114848) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2072701) (lf 96766418878476) (lf 2072701) (lf 2072701))) (node (node (lf 29140078338083) (lf 810742500255236140) (lf 8191246169420499304480) (lf 29140078338083)) (node (lf 9445602264933595545760) (lf 1144008871808172072) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8634112179769926238370) (lf 135799618797588) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304359002305) (lf 5903624714399380570126) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 122891) (lf 3350935) (lf 8191246159524894654478) (lf 122891)) (node (lf 1071961176664227982) (lf 1026937269984591883) (lf 655428) (lf 1071961176664227982)) (node (lf 1695823) (lf 9150548925446248644652) (lf 1695823) (lf 1695823)) (node (lf 13429788191944442740780) (lf 135802303053884) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 14429659287) (lf 3285391) (lf 990873288056537108) (lf 14429659287)) (node (lf 8120639541) (lf 102258474024988) (lf 8560280145480326545468) (lf 8120639541)) (node (lf 6510256201) (lf 7822320312737077985344) (lf 6510256201) (lf 6510256201)) (node (lf 8121131061) (lf 6493920523659648335884) (lf 8121131061) (lf 8121131061))) (node (node (lf 105014166282395) (lf 125353654517788) (lf 8560280126788628873242) (lf 105014166282395)) (node (lf 1564735) (lf 1026943867054456860) (lf 1564735) (lf 1564735)) (node (lf 123710025097375) (lf 1112479277309526028) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304224768189) (lf 8560081960708442816524) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 125356406571173) (lf 1135014320024813612) (lf 9445732852826087604256) (lf 125356406571173)) (node (lf 1630279) (lf 1008911876090232872) (lf 1630279) (lf 1630279)) (node (lf 1099008067021611234) (lf 12013797408) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 9482770506747171569856) (lf 693632412504244238) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 927828394254614662) (lf 3260743) (lf 8707908115977032499214) (lf 927828394254614662)) (node (lf 105564995961004) (lf 1117010368419266646) (lf 15972810832) (lf 105564995961004)) (node (lf 16040714383) (lf 9150422825756193669166) (lf 16040714383) (lf 16040714383)) (node (lf 13503516619794991923246) (lf 140749501890628) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 828750302635278484) (lf 3375485) (lf 8781641052375011262484) (lf 828750302635278484)) (node (lf 11585104751533025091634) (lf 1008900880973791260) (lf 1153042459476590660) (lf 11585104751533025091634)) (node (lf 6376087635) (lf 8486457146985404858440) (lf 6376087635) (lf 6376087635)) (node (lf 16443416757) (lf 693631312992616460) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191210140627843072142) (lf 1008893187278503966) (lf 9445471644047699640352) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 954849988058611742) (lf 12819325087) (lf 12819325087)) (node (lf 6510338129) (lf 1112511163147206668) (lf 6510338129) (lf 6510338129)) (node (lf 9445872513900345000124) (lf 1062926485121695756) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10920940892388331929636) (lf 900827139937992756) (lf 792723699739787300) (lf 10920940892388331929636)) (node (lf 5436416071) (lf 1117010363385823272) (lf 5436416071) (lf 5436416071)) (node (lf 131407143297191) (lf 1112519960582537248) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490065) (lf 8707583856803861233678) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 90117) (lf 3375385) (lf 6936714440123032567822) (lf 90117)) (node (lf 33538393350181) (lf 1026927929504596020) (lf 846766894463025188) (lf 33538393350181)) (node (lf 7047028805) (lf 1117018059967332392) (lf 7047028805) (lf 7047028805)) (node (lf 9076870067985174806694) (lf 846775147242684452) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288457229) (lf 3293515) (lf 6936669407425293664276) (lf 3288457229)) (node (lf 1466531) (lf 1026943873429831776) (lf 130856648556636) (lf 1466531)) (node (lf 1728595) (lf 9150593962542034059310) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 1044943977214443590) (lf 17114718439) (lf 17114718439))) (node (node (lf 102815008776339) (lf 3539325) (lf 8781713109969049321492) (lf 102815008776339)) (node (lf 138001394393243) (lf 1144008871808172060) (lf 1153049056546455620) (lf 138001394393243)) (node (lf 16846135515) (lf 9150548940839411433544) (lf 16846135515) (lf 16846135515)) (node (lf 974935) (lf 8781343810401557757964) (lf 974935) (lf 974935))) (node (node (lf 35736342749213) (lf 1116999920575774750) (lf 10738073632) (lf 35736342749213)) (node (lf 1581121) (lf 8264916051025648255006) (lf 1581121) (lf 1581121)) (node (lf 6510321745) (lf 1071955127001006092) (lf 6510321745) (lf 6510321745)) (node (lf 70927023726687) (lf 8191246158425383026700) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597587) (lf 3424553) (lf 127552879132686) (lf 1597587)) (node (lf 103915460010125) (lf 900827140743299136) (lf 8707854084876131860516) (lf 103915460010125)) (node (lf 1925325) (lf 7084387488397454164012) (lf 1925325) (lf 1925325)) (node (lf 16712016103) (lf 12013928496) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403111059) (lf 3211615) (lf 90169885884436) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 1135033563021803622) (lf 891809488611885104) (lf 9002857885867424759972)) (node (lf 134155184283858) (lf 9298167918430513791028) (lf 134155184283858) (lf 134155184283858)) (node (lf 130857723297968) (lf 1112518865097424988) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 51129237069837) (lf 900827138058944536) (lf 8117306067439661121562) (lf 51129237069837)) (node (lf 68723570860061) (lf 864793387331960860) (lf 9445795924111591833670) (lf 68723570860061)) (node (lf 105180088500219139439820828) (lf 9298194957620464107604) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8389615675) (lf 6493992581253686394892) (lf 8389615675) (lf 8389615675))) (node (node (lf 123158188531870) (lf 123154631229480) (lf 8117414157129253093408) (lf 123158188531870)) (node (lf 106115557171377) (lf 9372062969021915398174) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709958095008) (lf 1071955127135223822) (lf 123709958095008) (lf 123709958095008)) (node (lf 70927023808609) (lf 8560289126291302236172) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11208351879) (lf 3408183) (lf 8560136005003482988558) (lf 11208351879)) (node (lf 97318524477583) (lf 1008916280780783688) (lf 140749300564016) (lf 97318524477583)) (node (lf 5436448781) (lf 8486403088396713525292) (lf 5436448781) (lf 5436448781)) (node (lf 16040943843) (lf 16577839214) (lf 16040943843) (lf 16040943843))) (node (node (lf 116558434312338) (lf 3178857) (lf 7305703368091958116372) (lf 116558434312338)) (node (lf 1564839) (lf 86864103194652) (lf 891816085010546748) (lf 1564839)) (node (lf 9076798001593970114710) (lf 8486511182484352008250) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056419) (lf 639588118269378572) (lf 2056419) (lf 2056419))) (node (node (lf 18144022454287) (lf 107214866432028) (lf 8560136011600552755226) (lf 18144022454287)) (node (lf 139100906021037) (lf 1135017065582231580) (lf 8781695135152958406748) (lf 139100906021037)) (node (lf 53332690001951) (lf 9298276031209849946212) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889492541) (lf 120955675049996) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 88255274414894044227608610) (lf 878307491996762156) (lf 999887084515360800) (lf 88255274414894044227608610)) (node (lf 565315) (lf 1026916379263352872) (lf 565315) (lf 565315)) (node (lf 57731139018789) (lf 1153057304226037780) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358772929) (lf 666610814739972110) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1155085) (lf 3522881) (lf 999877188910710798) (lf 1155085)) (node (lf 35737416622121) (lf 1117009268907638868) (lf 15972810820) (lf 35737416622121)) (node (lf 6375989319) (lf 9371954890327439704108) (lf 6375989319) (lf 6375989319)) (node (lf 15906676941) (lf 135802974158916) (lf 15906676941) (lf 15906676941))) (node (node (lf 7895918115861830975622) (lf 3424627) (lf 8707754996888236507156) (lf 7895918115861830975622)) (node (lf 8120639529) (lf 125351036780572) (lf 1071965570347876420) (lf 8120639529)) (node (lf 8120967241) (lf 9298122889031309770816) (lf 8120967241) (lf 8120967241)) (node (lf 7852564533) (lf 8117234002149041668108) (lf 7852564533) (lf 7852564533))) (node (node (lf 122606352326799) (lf 138547794247708) (lf 90170691190816) (lf 122606352326799)) (node (lf 4228341807) (lf 1035953265466703900) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161194702) (lf 846775145632071692) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224719069) (lf 7305757406889440149516) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745419427) (lf 900827139535339566) (lf 11006410788) (lf 11745419427)) (node (lf 127008023060679) (lf 954873077803057192) (lf 127008023060679) (lf 127008023060679)) (node (lf 1099008067021611172) (lf 135800424005664) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3383707) (lf 8559982882616152113166) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155655) (lf 3244315) (lf 8117306060842591354894) (lf 155655)) (node (lf 59927477755949) (lf 1144021519816441908) (lf 990882084149559332) (lf 59927477755949)) (node (lf 647245) (lf 1135033558256893992) (lf 647245) (lf 647245)) (node (lf 66527500755017) (lf 90165322604580) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5436219407) (lf 3244369) (lf 8559982885914686996500) (lf 5436219407)) (node (lf 33538661720085) (lf 1135030260728823904) (lf 130856782774366) (lf 33538661720085)) (node (lf 14295916691) (lf 8264979113515059462196) (lf 14295916691) (lf 14295916691)) (node (lf 9372022478413690945710) (lf 135804450734160) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 981871590588432522) (lf 3441023) (lf 6493974574551758274586) (lf 981871590588432522)) (node (lf 1126003273486450842) (lf 954858784151683100) (lf 1062958370958999622) (lf 1126003273486450842)) (node (lf 14967070875) (lf 9298167929425630068808) (lf 14967070875) (lf 14967070875)) (node (lf 2023639) (lf 6493974566855176880140) (lf 2023639) (lf 2023639))) (node (node (lf 35736342732825) (lf 94567328481320) (lf 129753110380576) (lf 35736342732825)) (node (lf 96716463925156082222497824) (lf 9371720695450234617886) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 53332555735073) (lf 806225706689396750) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358756543) (lf 9445624755439914237964) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 2483134469) (lf 3359023) (lf 792711604306575374) (lf 2483134469)) (node (lf 846773498580074636) (lf 1008913531800387648) (lf 8781650068370359042084) (lf 846773498580074636)) (node (lf 1925327) (lf 8264979109117012951084) (lf 1925327) (lf 1925327)) (node (lf 136904835899593) (lf 2023492) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 29139004497941) (lf 3342687) (lf 8117306064141126238228) (lf 29139004497941)) (node (lf 516153) (lf 1144050654123114616) (lf 990888681219424304) (lf 516153)) (node (lf 1098999269653364884) (lf 7822320309438543102010) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 958563) (lf 1071986465699643500) (lf 958563) (lf 958563))) (node (node (lf 51129505521685) (lf 1026904287253135384) (lf 103364428267546) (lf 51129505521685)) (node (lf 35738221912093) (lf 1026922976333217820) (lf 1071977664975962192) (lf 35738221912093)) (node (lf 123709890978005) (lf 9150593984532266614870) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599003) (lf 738667310071709708) (lf 16980599003) (lf 16980599003))) (node (node (lf 2617548835) (lf 126456924258344) (lf 891800691847757856) (lf 2617548835)) (node (lf 141300197728417) (lf 954857684640038952) (lf 141300197728417) (lf 141300197728417)) (node (lf 140752589652128) (lf 806234503185203220) (lf 140752589652128) (lf 140752589652128)) (node (lf 70926889590849) (lf 8707908114877520871436) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13490135175) (lf 3522871) (lf 990869989521653774) (lf 13490135175)) (node (lf 131403519221903) (lf 1117002671837872200) (lf 120958896275516) (lf 131403519221903)) (node (lf 7315628109) (lf 7896161321232462676012) (lf 7315628109) (lf 7315628109)) (node (lf 68726792478821) (lf 135801497747504) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1237015) (lf 3178861) (lf 8560081965106489327636) (lf 1237015)) (node (lf 2023591) (lf 963857187447488540) (lf 891816085681651772) (lf 2023591)) (node (lf 5839167513) (lf 8486529196882861523002) (lf 5839167513) (lf 5839167513)) (node (lf 1859763) (lf 8707502790911056789516) (lf 1859763) (lf 1859763))) (node (node (lf 52228882915351) (lf 109964249595932) (lf 891797393983979546) (lf 52228882915351)) (node (lf 139100905971885) (lf 1035944469373550620) (lf 8781713150650979549278) (lf 139100905971885)) (node (lf 105785658228184424664186958) (lf 806225706555179020) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852675792889672658419804) (lf 130851279847436) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 99517413499043) (lf 1008913530458210348) (lf 1153009474127659040) (lf 99517413499043)) (node (lf 1859779) (lf 900822184887795752) (lf 1859779) (lf 1859779)) (node (lf 107598678076773038304280612) (lf 135800021352474) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17249050849) (lf 8191020979543525720078) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13691363466) (lf 3227973) (lf 1152999578523009038) (lf 13691363466)) (node (lf 3288703017) (lf 1008923970718318603) (lf 122059079008326) (lf 3288703017)) (node (lf 6375989263) (lf 9371972904725949218860) (lf 6375989263) (lf 6375989263)) (node (lf 15906480301) (lf 135804450734148) (lf 15906480301) (lf 15906480301))) (node (node (lf 88520954929301) (lf 3408249) (lf 1044916484390387732) (lf 88520954929301)) (node (lf 16711622837) (lf 139646432772124) (lf 127550328799300) (lf 16711622837)) (node (lf 12691900407449786155080) (lf 9298185939426093072448) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 16712114389) (lf 8781316788803793485836) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606218076303) (lf 878296495940796446) (lf 7305649331493499338784) (lf 122606218076303)) (node (lf 8523341871) (lf 1117019159478976540) (lf 8523341871) (lf 8523341871)) (node (lf 9371954918370892693662) (lf 891811141905858572) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224522429) (lf 8781496932788888633356) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15503515783) (lf 1026927929101942830) (lf 122056797306916) (lf 15503515783)) (node (lf 7896134315035445444742) (lf 1144024264971190312) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798886) (lf 87968916832288) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260685) (lf 6493974567954688507918) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 8781388847497343172622) (lf 1138823)) (node (lf 59926403915789) (lf 1008908580441292858) (lf 8781541981979301953572) (lf 59926403915789)) (node (lf 745551) (lf 8264925065921484406828) (lf 745551) (lf 745551)) (node (lf 66527500738601) (lf 990890335318802468) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5436219425) (lf 3227993) (lf 87970862596116) (lf 5436219425)) (node (lf 103916265447589) (lf 1035953271707844708) (lf 7305757426680649449520) (lf 103916265447589)) (node (lf 8043744303020015894674) (lf 9298023803242437673012) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248936169) (lf 129754385449040) (lf 17248936169) (lf 17248936169))) (node (node (lf 18143888236565) (lf 13086556171) (lf 8117288053041151606810) (lf 18143888236565)) (node (lf 35738222026797) (lf 1135002771930857500) (lf 8560280150977884684358) (lf 35738222026797)) (node (lf 68725987057755) (lf 8265105231896812109908) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643749955258445950943288) (lf 720652911562194956) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6509830169) (lf 107214463729704) (lf 792721500716531744) (lf 6509830169)) (node (lf 96718788228421268019740704) (lf 8412670147600688250910) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8657838113) (lf 1112485874513608718) (lf 8657838113) (lf 8657838113)) (node (lf 9445881521099734106302) (lf 1062926485121794060) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630814725) (lf 3309873) (lf 8191147080333092323342) (lf 4630814725)) (node (lf 1062952877763625100) (lf 1116998270033264704) (lf 11811717168) (lf 1062952877763625100)) (node (lf 1925339) (lf 9371783753541599313964) (lf 1925339) (lf 1925339)) (node (lf 7449976939) (lf 14765416540) (lf 7449976939) (lf 7449976939))) (node (node (lf 83417800140907063963435012) (lf 3391845) (lf 96766955749396) (lf 83417800140907063963435012)) (node (lf 1515699) (lf 9298023787849274884120) (lf 1071953475720052784) (lf 1515699)) (node (lf 6376054855) (lf 8265096210403906191418) (lf 6376054855) (lf 6376054855)) (node (lf 2056437) (lf 5682236762817187397644) (lf 2056437) (lf 2056437))) (node (node (lf 33537050976269) (lf 1144021517937393688) (lf 129752707727386) (lf 33537050976269)) (node (lf 68723570810925) (lf 954868679756480540) (lf 1071978764487606352) (lf 68723570810925)) (node (lf 9298167940976811344076) (lf 9150621011627589025888) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16846250171) (lf 8707601870102859120652) (lf 16846250171) (lf 16846250171))) (node (node (lf 15235080355) (lf 139651063988264) (lf 1062937480237973536) (lf 15235080355)) (node (lf 141300197630113) (lf 1035922479140667432) (lf 141300197630113) (lf 141300197630113)) (node (lf 15369789603) (lf 98416223354900) (lf 15369789603) (lf 15369789603)) (node (lf 141304359002361) (lf 9445795892225754628108) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13423018118) (lf 3473723) (lf 1071934784022282254) (lf 13423018118)) (node (lf 1071961176731410598) (lf 1008922871206674443) (lf 130854501072956) (lf 1071961176731410598)) (node (lf 14832738445) (lf 9298113870836938735660) (lf 14832738445) (lf 14832738445)) (node (lf 13429720636300764741676) (lf 1112511165563125808) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10268893331) (lf 3309933) (lf 8117414150532183326740) (lf 10268893331)) (node (lf 4362543157) (lf 1144001175226662940) (lf 8707755018878469062716) (lf 4362543157)) (node (lf 8120885321) (lf 9150620990736868098106) (lf 8120885321) (lf 8120885321)) (node (lf 8389599349) (lf 5903624713299868942348) (lf 8389599349) (lf 8389599349))) (node (node (lf 86441664369572614550765582) (lf 117660831105052) (lf 1062934181703188506) (lf 86441664369572614550765582)) (node (lf 1135012671898730668) (lf 1008923970718318620) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 140202833862875) (lf 806232303625043980) (lf 140202833862875) (lf 140202833862875)) (node (lf 114852675792886373586534460) (lf 792710505600253964) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 125355869642914) (lf 1116987274916986924) (lf 8781641058972081029152) (lf 125355869642914)) (node (lf 97926681079912863791333380) (lf 1035930175722176552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497681061) (lf 1112511164086730778) (lf 130307497681061) (lf 130307497681061)) (node (lf 17249018049) (lf 5903651735997144842254) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 3154370575) (lf 3162439) (lf 9445723835731228196878) (lf 3154370575)) (node (lf 11879702701) (lf 1026938375871692886) (lf 14898937936) (lf 11879702701)) (node (lf 13893165199) (lf 9372080991117006307372) (lf 13893165199) (lf 13893165199)) (node (lf 1957999) (lf 135805256138820) (lf 1957999) (lf 1957999))) (node (node (lf 101715631349909) (lf 3539321) (lf 8191345242015231868948) (lf 101715631349909)) (node (lf 1116998273120764056) (lf 864785690750451740) (lf 999920069864292420) (lf 1116998273120764056)) (node (lf 1794139) (lf 7896161336625625464904) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 84671790792716) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191075032088930599054) (lf 900827138461597726) (lf 8560027928508030550048) (lf 8191075032088930599054)) (node (lf 12953575583) (lf 1144052852273938460) (lf 12953575583) (lf 12953575583)) (node (lf 53332690051153) (lf 135799081926668) (lf 53332690051153) (lf 53332690051153)) (node (lf 139104127525053) (lf 990868890010025996) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 57728185999397) (lf 1144021519413788718) (lf 140748495257636) (lf 57728185999397)) (node (lf 44535120453701) (lf 1117009263874179112) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777063) (lf 1112516662047604768) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326223) (lf 720654011073822734) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 108861181181966) (lf 1204363)) (node (lf 130304007577765) (lf 1116994971498381370) (lf 1062939679261327396) (lf 130304007577765)) (node (lf 99740291233317385855844362) (lf 6862999537914772619308) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 13282128667113555558440) (lf 1071955128611618852) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1812111379) (lf 3244381) (lf 8117288049742616723476) (lf 1812111379)) (node (lf 134702859460773) (lf 1135032463510175844) (lf 999895880608284720) (lf 134702859460773)) (node (lf 5704818709) (lf 8412670159695316156468) (lf 5704818709) (lf 5704818709)) (node (lf 15906709681) (lf 140754065293392) (lf 15906709681) (lf 15906709681))) (node (node (lf 15944730714125) (lf 878296495538143256) (lf 90170288537626) (lf 15944730714125)) (node (lf 33539064504349) (lf 954862082686615580) (lf 8560289158177139441734) (lf 33539064504349)) (node (lf 53332555767837) (lf 9150593983432754987092) (lf 53332555767837) (lf 53332555767837)) (node (lf 1121531563521933496) (lf 8707583855704349605900) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 123708011454623) (lf 109964249595944) (lf 8707655924293503942688) (lf 123708011454623)) (node (lf 141300197744829) (lf 9150593953745941037086) (lf 141300197744829) (lf 141300197744829)) (node (lf 123710025212065) (lf 135799216144398) (lf 123710025212065) (lf 123710025212065)) (node (lf 2105473) (lf 8560280119092047478796) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1237127) (lf 3473717) (lf 9445525677347623534606) (lf 1237127)) (node (lf 61026184060943) (lf 1144019867797536832) (lf 122057602613296) (lf 61026184060943)) (node (lf 1679437) (lf 7822320301741961707564) (lf 1679437) (lf 1679437)) (node (lf 13355992209000642732130) (lf 15570722920) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 83418980840616371656237060) (lf 3408231) (lf 120956211920916) (lf 83418980840616371656237060)) (node (lf 2023609) (lf 8412670144302153367576) (lf 8707854091473201627184) (lf 2023609)) (node (lf 1108007568553951430) (lf 9371900854828492554298) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056439) (lf 6493893502061884063756) (lf 2056439) (lf 2056439))) (node (node (lf 85835946946058649289785356) (lf 94567328481308) (lf 8117360110635189665818) (lf 85835946946058649289785356)) (node (lf 106115557187757) (lf 1008916274136809500) (lf 1071986461069115472) (lf 106115557187757)) (node (lf 1135028616763703500) (lf 9372081019704308629600) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 70926889607277) (lf 103363488743436) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 29140078370853) (lf 878300894926897196) (lf 8707755003485306273824) (lf 29140078370853)) (node (lf 9445602264933595480224) (lf 837765192095219752) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1876069) (lf 990890334245060628) (lf 1876069) (lf 1876069)) (node (lf 17249067257) (lf 6051198666989325418510) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 221195) (lf 3375425) (lf 8707754993589701623822) (lf 221195)) (node (lf 1450033) (lf 1026937272601968724) (lf 14764703812) (lf 1450033)) (node (lf 5436465223) (lf 9371909854331165917228) (lf 5436465223) (lf 5436465223)) (node (lf 15906726117) (lf 1112497972228702268) (lf 15906726117) (lf 15906726117))) (node (node (lf 14429642899) (lf 3309935) (lf 999880487445495828) (lf 14429642899)) (node (lf 4362543145) (lf 105557411561500) (lf 8781641074365243818044) (lf 4362543145)) (node (lf 8120967253) (lf 8412616123096857378880) (lf 8120967253) (lf 8120967253)) (node (lf 8389566565) (lf 6936642381429482881036) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606352326811) (lf 125357412614172) (lf 8707854079378573721626) (lf 122606352326811)) (node (lf 4362592315) (lf 1035951066443415580) (lf 4362592315) (lf 4362592315)) (node (lf 140202833862815) (lf 12013633548) (lf 140202833862815) (lf 140202833862815)) (node (lf 139105067180253) (lf 8707655913298387664908) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1368103) (lf 1144021519279570988) (lf 8707908125872637149216) (lf 1368103)) (node (lf 56630687899719) (lf 1026926274868150312) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041039229092) (lf 16577200160) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3318163) (lf 7305604285601620901902) (lf 3318163) (lf 3318163)))) (node (node (node (lf 927837190347636870) (lf 3293511) (lf 8781695092272004923406) (lf 927837190347636870)) (node (lf 434227) (lf 1135024766928781398) (lf 17180917840) (lf 434227)) (node (lf 1071978770998018190) (lf 7822320302841473335342) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13503584176538449985582) (lf 108863664291910) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1269787) (lf 3391869) (lf 9445723839029763080212) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 1026915279751708700) (lf 1044957166320730180) (lf 94905178124558541550665754)) (node (lf 8255168603) (lf 9150539933640156676168) (lf 8255168603) (lf 8255168603)) (node (lf 9298276040562678857908) (lf 693631313797922828) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191210140077751713934) (lf 1008913529518686238) (lf 96767761055776) (lf 8191210140077751713934)) (node (lf 17114325179) (lf 1008893184392364062) (lf 17114325179) (lf 17114325179)) (node (lf 8657838175) (lf 1044933529236733964) (lf 8657838175) (lf 8657838175)) (node (lf 9445872513899808129212) (lf 1071933684510654476) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10920940896786378440740) (lf 954870335466537012) (lf 8117360116132747804708) (lf 10920940896786378440740)) (node (lf 57729796874311) (lf 1035951066443415592) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394310) (lf 1153057305031344160) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178773) (lf 8781370833098833657870) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3490073) (lf 738668408778031118) (lf 155653)) (node (lf 26941055082509) (lf 1035935128759353396) (lf 846766895268331556) (lf 26941055082509)) (node (lf 7047094345) (lf 1135032458745249832) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 98417297096740) (lf 1908841) (lf 1908841))) (node (node (lf 5435940877) (lf 3342667) (lf 693635711039127572) (lf 5435940877)) (node (lf 1466515) (lf 1035951072684589152) (lf 140752253354076) (lf 1466515)) (node (lf 5839167571) (lf 9298167915131978907694) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 1062958375723958342) (lf 16040911023) (lf 16040911023))) (node (node (lf 120407194820755) (lf 3359103) (lf 9445795896623801139220) (lf 120407194820755)) (node (lf 855787295844221082) (lf 837765192095219740) (lf 990900775847329862) (lf 855787295844221082)) (node (lf 14832853147) (lf 8412724213885960978504) (lf 14832853147) (lf 14832853147)) (node (lf 2040055) (lf 9445426597056309575692) (lf 2040055) (lf 2040055))) (node (node (lf 4362346527) (lf 1135014319085289502) (lf 120957017227296) (lf 4362346527)) (node (lf 70922862567473) (lf 8412490003615593103390) (lf 70922862567473) (lf 70922862567473)) (node (lf 8657838173) (lf 1112519959240359948) (lf 8657838173) (lf 8657838173)) (node (lf 115457138711704186634747966) (lf 8560181039900245147660) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1597603) (lf 3457321) (lf 129751902421006) (lf 1597603)) (node (lf 130304812884133) (lf 954870336271843392) (lf 8781641061171104284708) (lf 130304812884133)) (node (lf 1679499) (lf 7379535393577343860780) (lf 1679499) (lf 1679499)) (node (lf 15638257865) (lf 16577331248) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161240211) (lf 3244383) (lf 6493992585651732906004) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 1144040762276560998) (lf 8117459201921619902512) (lf 9002857885867424759956)) (node (lf 120960574963860) (lf 9298185932829023305780) (lf 120960574963860) (lf 120960574963860)) (node (lf 140753462198448) (lf 1071977669606621276) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 51131384569883) (lf 954870333587488792) (lf 8560027925209495666714) (lf 51131384569883)) (node (lf 35738221977645) (lf 900822184887795740) (lf 999920069864292432) (lf 35738221977645)) (node (lf 105181121531399715726917660) (lf 9298276022413756923988) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8523833403) (lf 6936714439023520940044) (lf 8523833403) (lf 8523833403))) (node (node (lf 1008911880453079192) (lf 123158389325864) (lf 8191201133424225517600) (lf 1008911880453079192)) (node (lf 106115557171361) (lf 783720896249823272) (lf 106115557171361) (lf 106115557171361)) (node (lf 1153045214564941984) (lf 1153019920428040206) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023808577) (lf 8707863078881247084556) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 9445579720543152078862) (lf 13355835527)) (node (lf 131403519221927) (lf 1026930679290298440) (lf 12617023548) (lf 131403519221927)) (node (lf 6241755205) (lf 9150485875051465343020) (lf 6241755205) (lf 6241755205)) (node (lf 16846282987) (lf 17181335680) (lf 16846282987) (lf 16846282987))) (node (node (lf 954862087250813074) (lf 3211625) (lf 792714903646765076) (lf 954862087250813074)) (node (lf 1564823) (lf 774706000279355420) (lf 990895278289092668) (lf 1564823)) (node (lf 6510272597) (lf 9150593969139103825978) (lf 6510272597) (lf 6510272597)) (node (lf 2056403) (lf 8117206980551277395980) (lf 2056403) (lf 2056403))) (node (node (lf 52229017165851) (lf 105562444922908) (lf 84667764604954) (lf 52229017165851)) (node (lf 106115557138605) (lf 1144024264971190300) (lf 9445777921807710224476) (lf 106115557138605)) (node (lf 69825498701855) (lf 9372063007504822370404) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889361469) (lf 122055186694156) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 88255274378863047984037892) (lf 954857688331354156) (lf 1044923081460154400) (lf 88255274378863047984037892)) (node (lf 581699) (lf 1116988373152940072) (lf 581699) (lf 581699)) (node (lf 64328745918533) (lf 1112477079225761818) (lf 64328745918533) (lf 64328745918533)) (node (lf 17249050873) (lf 7305577264003856629774) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 3020136461) (lf 3547567) (lf 1044913185855504398) (lf 3020136461)) (node (lf 3288719401) (lf 1135023663659057236) (lf 17180917828) (lf 3288719401)) (node (lf 7449731143) (lf 8486529189186280128556) (lf 7449731143) (lf 7449731143)) (node (lf 15906676909) (lf 5369266227) (lf 15906676909) (lf 15906676909))) (node (node (lf 1253401) (lf 3539315) (lf 8781541973183208931348) (lf 1253401)) (node (lf 8120639513) (lf 126450682626076) (lf 1153030364848504900) (lf 8120639513)) (node (lf 6510157849) (lf 9150593972437638709312) (lf 6510157849) (lf 6510157849)) (node (lf 7852433461) (lf 8191020978444014092300) (lf 7852433461) (lf 7852433461))) (node (node (lf 122608365609119) (lf 138551552344092) (lf 6493992592248802672672) (lf 122608365609119)) (node (lf 4228341791) (lf 1117018059967332380) (lf 4228341791) (lf 4228341791)) (node (lf 8265145767599913156766) (lf 1112492471449255948) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224719037) (lf 8117414146134136815628) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15503515811) (lf 954870335063883822) (lf 108862657576996) (lf 15503515811)) (node (lf 118210990497927) (lf 1008916274136809512) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 1112497970349654048) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 9445426598155821203470) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286739) (lf 3277083) (lf 8191093037137563779086) (lf 286739)) (node (lf 59926672416781) (lf 878307492936286266) (lf 999889283538518052) (lf 59926672416781)) (node (lf 745549) (lf 1144040757645852712) (lf 745549) (lf 745549)) (node (lf 66527500754985) (lf 98417297195044) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3288604685) (lf 3260753) (lf 8707556838504631844884) (lf 3288604685)) (node (lf 93091568025198314593337380) (lf 1135030264486920288) (lf 130857722298476) (lf 93091568025198314593337380)) (node (lf 14698602707) (lf 9297996781644673400884) (lf 14698602707) (lf 14698602707)) (node (lf 16040960233) (lf 135804584968272) (lf 16040960233) (lf 16040960233))) (node (node (lf 981886983952621706) (lf 3506559) (lf 6936696432321592819738) (lf 981886983952621706)) (node (lf 1126004372998078618) (lf 1008901980485435420) (lf 1071965570347958342) (lf 1126004372998078618)) (node (lf 14698569883) (lf 9298194951023394340936) (lf 14698569883) (lf 14698569883)) (node (lf 2039929) (lf 6936696424625011425292) (lf 2039929) (lf 2039929))) (node (node (lf 4362346525) (lf 107213926793256) (lf 130852622024736) (lf 4362346525)) (node (lf 96718788228421268288241712) (lf 7822257243650597011486) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 70925010313249) (lf 806234502782550030) (lf 70925010313249) (lf 70925010313249)) (node (lf 140204578824415) (lf 990868890010124300) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4630618117) (lf 3408175) (lf 7305703364793423233038) (lf 4630618117)) (node (lf 1062952877965025444) (lf 1026926277485690944) (lf 9445732855025110859812) (lf 1062952877965025444)) (node (lf 1695883) (lf 8486340038001930223660) (lf 1695883) (lf 1695883)) (node (lf 16712016073) (lf 13289021510) (lf 16712016073) (lf 16712016073))) (node (node (lf 46731190542357) (lf 3490145) (lf 8191093040436098662420) (lf 46731190542357)) (node (lf 466983) (lf 1144050657881211000) (lf 999895880608383024) (lf 466983)) (node (lf 134155184283796) (lf 8486403096093294919738) (lf 134155184283796) (lf 134155184283796)) (node (lf 1007715) (lf 1112519965682810988) (lf 1007715) (lf 1007715))) (node (node (lf 33537319477261) (lf 1035935126880305176) (lf 10335322138) (lf 33537319477261)) (node (lf 68723839311917) (lf 1116994970222805020) (lf 1153042459476590672) (lf 68723839311917)) (node (lf 123709890928845) (lf 9298167937122211463254) (lf 123709890928845) (lf 123709890928845)) (node (lf 16980598971) (lf 8117306059743079727116) (lf 16980598971) (lf 16980598971))) (node (node (lf 6644080675) (lf 136348770959400) (lf 87966299488288) (lf 6644080675)) (node (lf 106115288670369) (lf 963864884028997672) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913040483) (lf 1112479277846396948) (lf 6913040483) (lf 6913040483)) (node (lf 70926889394241) (lf 8781695091172493295628) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1245318) (lf 3359035) (lf 999877188910612494) (lf 1245318)) (node (lf 131403384938639) (lf 1135017070347386952) (lf 122058407919676) (lf 131403384938639)) (node (lf 6241755149) (lf 8265096202707324796972) (lf 6241755149) (lf 6241755149)) (node (lf 68726792429613) (lf 98418102501424) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2080579607) (lf 3195245) (lf 8707655917696434176020) (lf 2080579607)) (node (lf 2023575) (lf 1008893184392282140) (lf 8117459208518689669180) (lf 2023575)) (node (lf 6510272585) (lf 9150611983537613340730) (lf 6510272585) (lf 6510272585)) (node (lf 1728691) (lf 8781289767206029213708) (lf 1728691) (lf 1728691))) (node (node (lf 52228882915343) (lf 116557561364508) (lf 990876586591518746) (lf 52228882915343)) (node (lf 864795044787683500) (lf 1117009263874179100) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 105784551419033653416149022) (lf 1112470481216372748) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792889672658419772) (lf 140746884644876) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 125906229436579) (lf 1026915282369413164) (lf 8191345248612301635616) (lf 125906229436579)) (node (lf 55531042054213) (lf 954865381221548072) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598382910851810972958756) (lf 98416626106394) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 17249050817) (lf 8559955861018387841038) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 112161729912970) (lf 3260741) (lf 8191345238716696985614) (lf 112161729912970)) (node (lf 4362477609) (lf 1008923973604081750) (lf 129755660517446) (lf 4362477609)) (node (lf 7449731087) (lf 9150620983040286703660) (lf 7449731087) (lf 7449731087)) (node (lf 139104127590605) (lf 122057803939908) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268893333) (lf 3424633) (lf 1062930883168305172) (lf 10268893333)) (node (lf 12953526425) (lf 783720896249823260) (lf 129749620490308) (lf 12953526425)) (node (lf 12691792315561036808216) (lf 9298276011418640646208) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 16712114357) (lf 9445399575458545303564) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606218043535) (lf 878300893987373086) (lf 738678305187987488) (lf 122606218043535)) (node (lf 8523341855) (lf 1144040757645852700) (lf 8523341855) (lf 8523341855)) (node (lf 9371950412022486253726) (lf 1112497969007476748) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139104664527069) (lf 9445579719443640451084) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1035923583015338118) (lf 1035935128356700206) (lf 127554355527716) (lf 1035923583015338118)) (node (lf 8486430125394151096454) (lf 963886874261880872) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214755541699262988326) (lf 135800424103968) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293453) (lf 6936696425724523053070) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 96766553096206) (lf 1204359)) (node (lf 59927477723149) (lf 1008913531397734458) (lf 990882084149657636) (lf 59927477723149)) (node (lf 876623) (lf 8412499018511429255212) (lf 876623) (lf 876623)) (node (lf 57731139051561) (lf 1112510065246175268) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1225005489071439884) (lf 3277145) (lf 6936696429023057936404) (lf 1225005489071439884)) (node (lf 103916265447573) (lf 1117018061242564708) (lf 891809487940780080) (lf 103916265447573)) (node (lf 1744981) (lf 7822320306140008218676) (lf 1744981) (lf 1744981)) (node (lf 16040927409) (lf 135805524607056) (lf 16040927409) (lf 16040927409))) (node (node (lf 18143888236557) (lf 117660831105035) (lf 8560009910810986151962) (lf 18143888236557)) (node (lf 35738222026781) (lf 1144009971319816220) (lf 8707854103567829532742) (lf 35738222026781)) (node (lf 51133398294557) (lf 8412679184486756958292) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058410315284712) (lf 8117288045344570212364) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6510092321) (lf 107214866432040) (lf 8117360113933724549152) (lf 6510092321)) (node (lf 96718788228420168508112928) (lf 9150539910550412492830) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 70925010214945) (lf 98415820701710) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445881521099733975230) (lf 1071933684510752780) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1105927) (lf 3375413) (lf 8560081961807954444302) (lf 1105927)) (node (lf 8707709976289488437388) (lf 1116999922857476160) (lf 108863462883376) (lf 8707709976289488437388)) (node (lf 1794187) (lf 9150449846254446313516) (lf 1794187) (lf 1794187)) (node (lf 7315742819) (lf 16577691740) (lf 7315742819) (lf 7315742819))) (node (node (lf 83418980732527781374738436) (lf 3457381) (lf 103364025614356) (lf 83418980732527781374738436)) (node (lf 1564857) (lf 7896107267041817853976) (lf 1153018270220681264) (lf 1564857)) (node (lf 52232641470535) (lf 8412670162993851039802) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007267) (lf 5903597691702104670220) (lf 2007267) (lf 2007267))) (node (node (lf 51129237020685) (lf 107212987154460) (lf 130852219371546) (lf 51129237020685)) (node (lf 68723570810909) (lf 1008911876090232860) (lf 1153043558988234832) (lf 68723570810909)) (node (lf 1008927827197329612) (lf 9298194964217533874272) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 16846119099) (lf 8781388846397831544844) (lf 16846119099) (lf 16846119099))) (node (node (lf 1017911383462019235) (lf 783720902490964012) (lf 891800692518862880) (lf 1017911383462019235)) (node (lf 7121298999747529801888) (lf 1116987273641295912) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15772475619) (lf 135799618699284) (lf 15772475619) (lf 15772475619)) (node (lf 17249067261) (lf 9445804899425009385484) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1638552) (lf 3506491) (lf 891790796914212878) (lf 1638552)) (node (lf 1071953480082833550) (lf 1008922874092453972) (lf 140750105870396) (lf 1071953480082833550)) (node (lf 15906480269) (lf 9371900847131911159852) (lf 15906480269) (lf 15906480269)) (node (lf 13429788191944845393964) (lf 1112516663121346608) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10671562903) (lf 3162479) (lf 891794094777991188) (lf 10671562903)) (node (lf 3825639465) (lf 94560953106460) (lf 8781541995173441486908) (lf 3825639465)) (node (lf 5839069209) (lf 9298194943326812946490) (lf 5839069209) (lf 5839069209)) (node (lf 8121131109) (lf 6051198665889813790732) (lf 8121131109) (lf 8121131109))) (node (node (lf 88521357615255) (lf 123154631229468) (lf 1153006175592775706) (lf 88521357615255)) (node (lf 1135011022429913260) (lf 1117010363385823260) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 140202833862871) (lf 1112477078286237708) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224768237) (lf 8117360102938608271372) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 125356406513826) (lf 1116999921515298860) (lf 9445723845626832846880) (lf 125356406513826)) (node (lf 97926681115941660810297348) (lf 1116994970222805032) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307766132901) (lf 806234503990509600) (lf 130307766132901) (lf 130307766132901)) (node (lf 141303956119745) (lf 6493947546356924235790) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 81605370723245044522893318) (lf 3211591) (lf 8560289127390813863950) (lf 81605370723245044522893318)) (node (lf 12953460911) (lf 1035945575126450262) (lf 15570108496) (lf 12953460911)) (node (lf 16040845519) (lf 8264952088618760306734) (lf 16040845519) (lf 16040845519)) (node (lf 69826438324327) (lf 135805524607044) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12416393365) (lf 3187075) (lf 8560280123490093989908) (lf 12416393365)) (node (lf 67624059232283) (lf 900814488306286620) (lf 1044956066809086020) (lf 67624059232283)) (node (lf 6376104027) (lf 8265096218100487585864) (lf 6376104027) (lf 6376104027)) (node (lf 16443547861) (lf 6493947545257412608012) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140627843104918) (lf 954870333990141982) (lf 8707601881097975398432) (lf 8191210140627843104918)) (node (lf 17114341567) (lf 774706000279437342) (lf 17114341567) (lf 17114341567)) (node (lf 70925010329693) (lf 1112510063635562508) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345131228) (lf 999876089398984716) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10920724719606218145828) (lf 878304193998700596) (lf 792723698934480932) (lf 10920724719606218145828)) (node (lf 4899528773) (lf 1135023662652096552) (lf 4899528773) (lf 4899528773)) (node (lf 128108608413863) (lf 1112518861070893088) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440913) (lf 8117288046444081840142) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335435) (lf 3309861) (lf 9530114062) (lf 1335435)) (node (lf 103915728511117) (lf 1116999922454822970) (lf 1071946878650286116) (lf 103915728511117)) (node (lf 1695949) (lf 7084360466799689891884) (lf 1695949) (lf 1695949)) (node (lf 13282196222757233557544) (lf 1112519960850972708) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10134659219) (lf 3277149) (lf 8560009907512451268628) (lf 10134659219)) (node (lf 134702859460757) (lf 1144039659006836836) (lf 1044931877553078320) (lf 134702859460757)) (node (lf 51132995510293) (lf 9298113875234985246772) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248919729) (lf 999920075568562268) (lf 17248919729) (lf 17248919729))) (node (node (lf 33537051025429) (lf 878300893584719896) (lf 6493992588950267789338) (lf 33537051025429)) (node (lf 68723570860085) (lf 1008905279020367900) (lf 8707863110767084290118) (lf 68723570860085)) (node (lf 68725987057693) (lf 9298167936022699835476) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315186360) (lf 8781370831999322030092) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 123708011454617) (lf 116557561364520) (lf 8781442900588476366880) (lf 123708011454617)) (node (lf 106115691323553) (lf 9298167906335885885470) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345490593) (lf 990890333842407438) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023841401) (lf 8707854071681992327180) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1368199) (lf 3506485) (lf 846754799835119630) (lf 1368199)) (node (lf 11142112670088899641358) (lf 1144021520621748288) (lf 127555160834096) (lf 11142112670088899641358)) (node (lf 5436448837) (lf 7896107278036934131756) (lf 5436448837) (lf 5436448837)) (node (lf 16040960235) (lf 15839158380) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190675) (lf 3424615) (lf 129752305074196) (lf 99516071190675)) (node (lf 1564851) (lf 8265105198911463276568) (lf 8560289146082511536176) (lf 1564851)) (node (lf 1108007568553951382) (lf 8265105217603160948794) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023651) (lf 6936615359831718608908) (lf 2023651) (lf 2023651))) (node (node (lf 85837127663781805736280084) (lf 107213926793244) (lf 8707655920994969059354) (lf 85837127663781805736280084)) (node (lf 139101174472891) (lf 1026930672914726940) (lf 8560289170271767347292) (lf 139101174472891)) (node (lf 1135030266232471756) (lf 9150621013826612281444) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 68727732019293) (lf 9395798028) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 55528357437477) (lf 837764098019508268) (lf 8781541979780278698016) (lf 55528357437477)) (node (lf 9445602264933327044768) (lf 900815587817930792) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 59930162520133) (lf 1044933529773604884) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358969537) (lf 81373390077966) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1155211) (lf 3408193) (lf 8781541969884674048014) (lf 1155211)) (node (lf 26941189365801) (lf 1026937276360065108) (lf 14898937924) (lf 26941189365801)) (node (lf 6376005711) (lf 8412724198492798189612) (lf 6376005711) (lf 6376005711)) (node (lf 16980484331) (lf 1112510066856788028) (lf 16980484331) (lf 16980484331))) (node (node (lf 10671546503) (lf 3482023) (lf 1044916484390289428) (lf 10671546503)) (node (lf 4362543129) (lf 109955994943516) (lf 108857020432452) (lf 4362543129)) (node (lf 6510256153) (lf 8265096213702441074752) (lf 6510256153) (lf 6510256153)) (node (lf 8389566549) (lf 666609715228344332) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357582479) (lf 126453166161948) (lf 9445723842328297963546) (lf 88521357582479)) (node (lf 4362592303) (lf 1117015860944044060) (lf 4362592303) (lf 4362592303)) (node (lf 140202699612375) (lf 16577036300) (lf 140202699612375) (lf 140202699612375)) (node (lf 139105067180221) (lf 8781442889593360089100) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3154452519) (lf 878300895061114926) (lf 8781713116566119088160) (lf 3154452519)) (node (lf 98531217821735768226848834) (lf 1035933474257109032) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1062977070778040484) (lf 1112485875721568288) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3326211) (lf 693632413309550606) (lf 3326211) (lf 3326211)))) (node (node (node (lf 927837191354310794) (lf 3162443) (lf 5903651739295679725588) (lf 927837191354310794)) (node (lf 483379) (lf 1144031962425442390) (lf 122060555403356) (lf 483379)) (node (lf 6510223439) (lf 8412616113201252728878) (lf 6510223439) (lf 6510223439)) (node (lf 16040943847) (lf 135802974240838) (lf 16040943847) (lf 16040943847))) (node (node (lf 32437673631771) (lf 3416479) (lf 9445732846229017837588) (lf 32437673631771)) (node (lf 11585104751532957909018) (lf 1035922479140667420) (lf 1071978764487606340) (lf 11585104751532957909018)) (node (lf 6376087579) (lf 9298113886230101524552) (lf 6376087579) (lf 6376087579)) (node (lf 991351) (lf 8117261023746805940236) (lf 991351) (lf 991351))) (node (node (lf 1318945) (lf 1026907585788018718) (lf 103364830920736) (lf 1318945)) (node (lf 12819226783) (lf 1116979577059868702) (lf 12819226783) (lf 12819226783)) (node (lf 6510338081) (lf 1112516660705427468) (lf 6510338081) (lf 6510338081)) (node (lf 9335178535360133824700) (lf 1152998479011282956) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10920940896786848227366) (lf 963877534721294388) (lf 8191147092427720228900) (lf 10920940896786848227366)) (node (lf 7047028807) (lf 1117015860944044072) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 12013830180) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227925) (lf 9445453619753585475598) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 286725) (lf 3162395) (lf 7305649321597894688782) (lf 286725)) (node (lf 59926672416805) (lf 1116999922052169780) (lf 8117414159328276348964) (lf 59926672416805)) (node (lf 15638012103) (lf 1144039658134208552) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755045) (lf 135800692441124) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288604687) (lf 3178833) (lf 693635711844433940) (lf 3288604687)) (node (lf 1482805) (lf 1117015862219309152) (lf 127558247841886) (lf 1482805)) (node (lf 14430150867) (lf 9150611976940543574062) (lf 14430150867) (lf 14430150867)) (node (lf 17114718415) (lf 1112518863621029958) (lf 17114718415) (lf 17114718415))) (node (node (lf 120409073901723) (lf 3383707) (lf 6051252716781923729434) (lf 120409073901723)) (node (lf 1126004373065261234) (lf 864786790262095900) (lf 999907975236288582) (lf 1126004373065261234)) (node (lf 14967070931) (lf 8486511190180933402696) (lf 14967070931) (lf 14967070931)) (node (lf 2089207) (lf 6051252709085342334988) (lf 2089207) (lf 2089207))) (node (node (lf 6509830175) (lf 1144001176099864606) (lf 122056528871456) (lf 6509830175)) (node (lf 70922862567457) (lf 9150359766565317345310) (lf 70922862567457) (lf 70922862567457)) (node (lf 6510321697) (lf 1153019920293822476) (lf 6510321697) (lf 6510321697)) (node (lf 115457138711704186634616894) (lf 8707754992490189996044) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 873787397950750854) (lf 3506473) (lf 130851414065166) (lf 873787397950750854)) (node (lf 130303739076749) (lf 963877535526600768) (lf 9445723847825856102436) (lf 130303739076749)) (node (lf 1695939) (lf 7822257251347178405932) (lf 1695939) (lf 1695939)) (node (lf 16712016101) (lf 12617932860) (lf 16712016101) (lf 16712016101))) (node (node (lf 7748434236364146507923) (lf 3277151) (lf 738671707312914452) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 1135043454868357240) (lf 8191246178216592326704) (lf 9002839869819446395028)) (node (lf 1098999269653364884) (lf 8265006138411358617658) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140753462165680) (lf 1112518865231642718) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 18143888187405) (lf 963877532842246168) (lf 8707601877799440515098) (lf 18143888187405)) (node (lf 35738221977629) (lf 954865381221548060) (lf 1044956066809086032) (lf 35738221977629)) (node (lf 105181121517887267174711324) (lf 9372081013107238862932) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 17114833147) (lf 738667309266403340) (lf 17114833147) (lf 17114833147))) (node (node (lf 123158188531864) (lf 125353654517800) (lf 8560136014899087638560) (lf 123158188531864)) (node (lf 106115557105825) (lf 837764092583575592) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214564941984) (lf 1153057303823384590) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023611969) (lf 8781650055176219508748) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13355901063) (lf 3473719) (lf 891790796243107854) (lf 13355901063)) (node (lf 105015240155279) (lf 1035937878545055816) (lf 108864268189756) (lf 105015240155279)) (node (lf 7315497029) (lf 9298059827641410191404) (lf 7315497029) (lf 7315497029)) (node (lf 1126030764565946594) (lf 17181892736) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 116560313360530) (lf 3309929) (lf 8117360107336654782484) (lf 116560313360530)) (node (lf 2023615) (lf 900806791724777500) (lf 1044938474622844988) (lf 2023615)) (node (lf 5839167561) (lf 9298167921729048674362) (lf 5839167561) (lf 5839167561)) (node (lf 2056371) (lf 8190993956846249820172) (lf 2056371) (lf 2056371))) (node (node (lf 18144022421519) (lf 107215269134364) (lf 990876586591420442) (lf 18144022421519)) (node (lf 139101174472885) (lf 1008922871206674460) (lf 8781713149551467921500) (lf 139101174472885)) (node (lf 69825364451415) (lf 806222408020246540) (lf 69825364451415) (lf 69825364451415)) (node (lf 68727329366077) (lf 127552744914956) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88255274414894044026257412) (lf 954870334929666092) (lf 1062937480238071840) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 1135002771930857512) (lf 1630403) (lf 1630403)) (node (lf 59930162274341) (lf 1112492472388780058) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224751841) (lf 666610815545278478) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 81000834017453136196747268) (lf 3178821) (lf 1062927584633421838) (lf 81000834017453136196747268)) (node (lf 4362477615) (lf 1135023667417153620) (lf 13288210502) (lf 4362477615)) (node (lf 5302181903) (lf 9150611975841031946284) (lf 5302181903) (lf 5302181903)) (node (lf 16980484301) (lf 12013142084) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214797333) (lf 3252619) (lf 990873288056635412) (lf 2214797333)) (node (lf 12953526453) (lf 136347495235612) (lf 120952453726276) (lf 12953526453)) (node (lf 8120967193) (lf 9298167925027583557696) (lf 8120967193) (lf 8120967193)) (node (lf 16980582645) (lf 8559955859918876213260) (lf 16980582645) (lf 16980582645))) (node (node (lf 87421577519247) (lf 139651063988252) (lf 6936714450018637217824) (lf 87421577519247)) (node (lf 8523341883) (lf 1135032458745249820) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161194654) (lf 98415686483980) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224653533) (lf 8560136003903971360780) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11745419399) (lf 1008913530592428078) (lf 11006509092) (lf 11745419399)) (node (lf 127007083520135) (lf 1026930672914726952) (lf 127007083520135) (lf 127007083520135)) (node (lf 61029942616135) (lf 87966299349024) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195149) (lf 6051252710184853962766) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548883) (lf 3326235) (lf 8560027918612425900046) (lf 548883)) (node (lf 33538124849165) (lf 900827140340645946) (lf 891802891542118436) (lf 33538124849165)) (node (lf 876621) (lf 1135043453861691432) (lf 876621) (lf 876621)) (node (lf 57731273269289) (lf 90167940087844) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5436088333) (lf 3293521) (lf 9445426601454356086804) (lf 5436088333)) (node (lf 93091568025198314593337364) (lf 1144037459983581280) (lf 140753461313646) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 8265006135112823734324) (lf 14430134419) (lf 14430134419)) (node (lf 17248936173) (lf 127555362160720) (lf 17248936173) (lf 17248936173))) (node (node (lf 981886983751221386) (lf 3539327) (lf 720660607338283034) (lf 981886983751221386)) (node (lf 1548349) (lf 1026916379263352860) (lf 1153030364848586822) (lf 1548349)) (node (lf 16846119067) (lf 9298276015816687157320) (lf 16846119067) (lf 16846119067)) (node (lf 8121131113) (lf 720652910756888588) (lf 8121131113) (lf 8121131113))) (node (node (lf 6509830173) (lf 95666840125480) (lf 140748226822176) (lf 6509830173)) (node (lf 96718788228421268288241696) (lf 8264979101420431556638) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8657838161) (lf 12013649934) (lf 8657838161) (lf 8657838161)) (node (lf 140203773386943) (lf 999876089399083020) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2483200005) (lf 3440943) (lf 792711605111881742) (lf 2483200005)) (node (lf 1062946280693858444) (lf 1026927930309902400) (lf 8781713118765142343716) (lf 1062946280693858444)) (node (lf 1794243) (lf 9150422824656682041388) (lf 1794243) (lf 1794243)) (node (lf 1117020816129425608) (lf 1466448) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 46732801155093) (lf 3514795) (lf 8707601874500905631764) (lf 46732801155093)) (node (lf 319511) (lf 1144052853146370172) (lf 1044931877553176624) (lf 319511)) (node (lf 1761367) (lf 9150485882748046737466) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 1153057310131617900) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129505521677) (lf 1116999920173121560) (lf 10335420442) (lf 51129505521677)) (node (lf 68723839311901) (lf 1135009369000722460) (lf 1044957166320730192) (lf 68723839311901)) (node (lf 139103322218709) (lf 9150612004428334268512) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816731) (lf 8191093036038052151308) (lf 17114816731) (lf 17114816731))) (node (node (lf 11208532131) (lf 136352529055784) (lf 990879885126303776) (lf 11208532131)) (node (lf 141300197695665) (lf 1008900880973791272) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504023779) (lf 12013699092) (lf 15504023779) (lf 15504023779)) (node (lf 70926620958785) (lf 9445777877827245113356) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13423018118) (lf 3391803) (lf 1044913185855406094) (lf 13423018118)) (node (lf 131404458745999) (lf 1144024269602144328) (lf 127555966140476) (lf 131404458745999)) (node (lf 7315496973) (lf 8412670155297269645356) (lf 7315496973) (lf 7315496973)) (node (lf 13429788191944845590604) (lf 135801497845808) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5838675991) (lf 3244397) (lf 8781442893991406600212) (lf 5838675991)) (node (lf 9076653869361316282518) (lf 1026907583170199580) (lf 8191246184813662093372) (lf 9076653869361316282518)) (node (lf 8120967255) (lf 9298185936127558189114) (lf 8120967255) (lf 8120967255)) (node (lf 9224480056518695862450) (lf 9445372553860781031436) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86440483642843358226989070) (lf 116561319460892) (lf 999883785980477466) (lf 86440483642843358226989070)) (node (lf 9298023808194401697964) (lf 1135023662652096540) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 105785658228184424664121374) (lf 806229005090111500) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672658288700) (lf 792710504794947596) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125906229502117) (lf 1026927928967725100) (lf 8560280130087163756576) (lf 125906229502117)) (node (lf 97926681115943860034904130) (lf 1008908577555300392) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 107598678058756990325784612) (lf 135800021450778) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 141304224555201) (lf 8707529813608332689422) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1171471) (lf 3293509) (lf 8560280120191559106574) (lf 1171471)) (node (lf 11215908654132681343016) (lf 1008923977362178134) (lf 130855172161606) (lf 11215908654132681343016)) (node (lf 14966972615) (lf 9298276000423524368428) (lf 14966972615) (lf 14966972615)) (node (lf 139104127590573) (lf 135804584968260) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10805780631) (lf 3449251) (lf 1071938082557263892) (lf 10805780631)) (node (lf 16711688377) (lf 810742494416699420) (lf 130849266335812) (lf 16711688377)) (node (lf 12691900401952093700120) (lf 9372062987713613070400) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 16980549861) (lf 5903651734897633214476) (lf 16980549861) (lf 16980549861))) (node (node (lf 122608365592719) (lf 837756401438113822) (lf 8117306070738196004896) (lf 122608365592719)) (node (lf 12953575611) (lf 1135043453861691420) (lf 12953575611) (lf 12953575611)) (node (lf 1843297) (lf 98415686582284) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 891789696731480076) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57727112241189) (lf 1116999921649516590) (lf 129753378816036) (lf 57727112241189)) (node (lf 8486466157489704943750) (lf 1008922871206674472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563297027211302) (lf 1112510064977739808) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326221) (lf 720654010268516366) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 103363622961166) (lf 1335431)) (node (lf 103915728511141) (lf 1026922978950807610) (lf 999889283538616356) (lf 103915728511141)) (node (lf 647179) (lf 9150368781461153497132) (lf 647179) (lf 647179)) (node (lf 66527500509225) (lf 1062947929356861476) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1225023082331373582) (lf 3178845) (lf 720657308803399700) (lf 1225023082331373582)) (node (lf 101716973625493) (lf 1117018065000661092) (lf 96762392510512) (lf 101716973625493)) (node (lf 6241820741) (lf 8265042163909842763828) (lf 6241820741) (lf 6241820741)) (node (lf 17248936113) (lf 135805658841168) (lf 17248936113) (lf 17248936113))) (node (node (lf 33537319477275) (lf 107212584484888) (lf 8707583863400931000346) (lf 33537319477275)) (node (lf 68723839311931) (lf 837768490630152220) (lf 8781641079862801956934) (lf 68723839311931)) (node (lf 68725718605853) (lf 9150548947436481200212) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445854497302812360888) (lf 8191075021639542636556) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 106113677910169) (lf 105562444922920) (lf 8191147090228696973344) (lf 106113677910169)) (node (lf 106115691421873) (lf 9298113863140357341214) (lf 106115691421873) (lf 106115691421873)) (node (lf 106390194929471084095471648) (lf 891811142040076302) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445881518900173848766) (lf 1152998479011381260) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4764852231) (lf 3391797) (lf 8707655914397899292686) (lf 4764852231)) (node (lf 1433647) (lf 1135012668542779456) (lf 11811815472) (lf 1433647)) (node (lf 1925259) (lf 9298023798844391161900) (lf 1925259) (lf 1925259)) (node (lf 8255283307) (lf 14899634270) (lf 8255283307) (lf 8255283307))) (node (node (lf 83418980840614172431630340) (lf 3539301) (lf 9932668948) (lf 83418980840614172431630340)) (node (lf 1515687) (lf 8265042148516679974936) (lf 8191345257408394657840) (lf 1515687)) (node (lf 122609976631495) (lf 9150539925943575281722) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007251) (lf 6051171644292049518604) (lf 2007251) (lf 2007251))) (node (node (lf 51131384569877) (lf 9328459804) (lf 7305703371390492999706) (lf 51131384569877)) (node (lf 68723570745373) (lf 1135012667535654940) (lf 1062977062656868432) (lf 68723570745373)) (node (lf 1135030266232520916) (lf 9298276029010826690656) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9372081034554964132026) (lf 9445471633052583362572) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1351717) (lf 878297596391964716) (lf 8117459193125526880288) (lf 1351717)) (node (lf 9445602264933595545776) (lf 1135001672419213352) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007331) (lf 98416223453204) (lf 15504007331) (lf 15504007331)) (node (lf 141304359002337) (lf 5682263785514463297550) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 106507) (lf 3522875) (lf 8117459183229922230286) (lf 106507)) (node (lf 1071961176731410574) (lf 1008922877850550356) (lf 13288128580) (lf 1071961176731410574)) (node (lf 129757137707148) (lf 8265105209906579554348) (lf 129757137707148) (lf 129757137707148)) (node (lf 110016824868412175078228012) (lf 103366106054716) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10268893319) (lf 3260783) (lf 81369229721620) (lf 10268893319)) (node (lf 3825639449) (lf 95660598951964) (lf 9445624781828193304636) (lf 3825639449)) (node (lf 8120885273) (lf 9298276008120105762874) (lf 8120885273) (lf 8120885273)) (node (lf 8121131093) (lf 81373255860236) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521357615247) (lf 123158389325852) (lf 8191345245313766752282) (lf 88521357615247)) (node (lf 1135012671898681516) (lf 1144031961552699420) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 123710025162911) (lf 806234502648332300) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224768221) (lf 8191147079233580695564) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1026919682631049378) (lf 1135001673426501676) (lf 8781650066171335786528) (lf 1026919682631049378)) (node (lf 97926681115943859833552900) (lf 1135009369000722472) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 134706081079461) (lf 1112479278651703328) (lf 134706081079461) (lf 134706081079461)) (node (lf 17248821441) (lf 6936669404126758780942) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 783713206178758790) (lf 3227975) (lf 9445732842930482954254) (lf 783713206178758790)) (node (lf 12953460909) (lf 1117010364661170262) (lf 15838576720) (lf 12953460909)) (node (lf 14966972559) (lf 8264979110216524578862) (lf 14966972559) (lf 14966972559)) (node (lf 69826438291503) (lf 130853897093188) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12416458905) (lf 3219847) (lf 8707854076080038838292) (lf 12416458905)) (node (lf 11584834534455804051482) (lf 954857684640038940) (lf 1062970465587003460) (lf 11584834534455804051482)) (node (lf 6241869851) (lf 8412670170690432434248) (lf 6241869851) (lf 6241869851)) (node (lf 16443547829) (lf 6936669403027247153164) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140627843104910) (lf 963857191004717086) (lf 8781388857392947822624) (lf 8191210140627843104910)) (node (lf 12819325103) (lf 783713199668396062) (lf 12819325103) (lf 12819325103)) (node (lf 53332690051105) (lf 999897532962947084) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445872513900345131196) (lf 1044912086343778316) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 89464347826477860678582308) (lf 878307492533633076) (lf 7305703376888051138596) (lf 89464347826477860678582308)) (node (lf 57729259987013) (lf 1008923970718318632) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526599) (lf 1071955128343183392) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457297) (lf 8560009904213916385294) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597579) (lf 3375401) (lf 120955809267726) (lf 1597579)) (node (lf 130304812916909) (lf 1135014320964337722) (lf 1153011673150914596) (lf 130304812916909)) (node (lf 1679555) (lf 7379508371979579588652) (lf 1679555) (lf 1679555)) (node (lf 15638257893) (lf 1153019921904435236) (lf 15638257893) (lf 15638257893))) (node (node (lf 10403094675) (lf 3293533) (lf 8707583860102396117012) (lf 10403094675)) (node (lf 134702322458773) (lf 1144039662764933220) (lf 1062946276330995760) (lf 134702322458773)) (node (lf 121510330785941) (lf 8265105214304626065460) (lf 121510330785941) (lf 121510330785941)) (node (lf 17248886961) (lf 1112511168515915868) (lf 17248886961) (lf 17248886961))) (node (node (lf 51129237069845) (lf 878304192119652376) (lf 6936714446720102334490) (lf 51129237069845)) (node (lf 33539064438813) (lf 1116991671687872540) (lf 8781650087062056714310) (lf 33539064438813)) (node (lf 68725718556701) (lf 9371954912317672259668) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056315) (lf 9445453618654073847820) (lf 2056315) (lf 2056315))) (node (node (lf 105563922088088) (lf 116561319460904) (lf 846764695439769632) (lf 105563922088088)) (node (lf 141300197744817) (lf 9371954882630858309662) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345474209) (lf 1112511163281424398) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023841377) (lf 8781641047976964751372) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1630343) (lf 3522869) (lf 7305757407988951777294) (lf 1630343)) (node (lf 11142328850567662002214) (lf 954873085252239432) (lf 129754184122416) (lf 11142328850567662002214)) (node (lf 6241787981) (lf 8265042159511796252716) (lf 6241787981) (lf 6241787981)) (node (lf 15906726115) (lf 16577822828) (lf 15906726115) (lf 15906726115))) (node (node (lf 117110136316053) (lf 3457383) (lf 130851816718356) (lf 117110136316053)) (node (lf 1466535) (lf 9150548914451132366872) (lf 8707863098672456384560) (lf 1466535)) (node (lf 1108003719927611542) (lf 9150548933142830039098) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023635) (lf 639588117464072204) (lf 2023635) (lf 2023635))) (node (node (lf 85837127663781805736280076) (lf 107214061027356) (lf 846761396904886298) (lf 85837127663781805736280076)) (node (lf 103916399665325) (lf 1035937872303685660) (lf 8707863122861712195676) (lf 103916399665325)) (node (lf 1826911) (lf 9298194966416557129828) (lf 1826911) (lf 1826911)) (node (lf 68727732019261) (lf 108861046964236) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 55528894308389) (lf 878304193461829676) (lf 9445624766435030515744) (lf 55528894308389)) (node (lf 9445602263833815416992) (lf 954858784151683112) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 59930430971973) (lf 1112518860265586708) (lf 59930430971973) (lf 59930430971973)) (node (lf 17249067233) (lf 6493920524759159963662) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1171595) (lf 3440961) (lf 9445624756539425865742) (lf 1171595)) (node (lf 35737416622125) (lf 1035944475614822484) (lf 15570108484) (lf 35737416622125)) (node (lf 7449747535) (lf 9150593961442522431532) (lf 7449747535) (lf 7449747535)) (node (lf 139104127639781) (lf 1071960077420576828) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14429708439) (lf 3359091) (lf 891794095449096212) (lf 14429708439)) (node (lf 8120705081) (lf 116553870016540) (lf 990900775847247940) (lf 8120705081)) (node (lf 8120868937) (lf 8412670166292385923136) (lf 8120868937) (lf 8120868937)) (node (lf 8389566517) (lf 7305577262904345001996) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606352326807) (lf 136348770959388) (lf 8781713113267584204826) (lf 122606352326807)) (node (lf 4362592287) (lf 1135030259721961500) (lf 4362592287) (lf 4362592287)) (node (lf 122610245099679) (lf 806241099718197260) (lf 122610245099679) (lf 122610245099679)) (node (lf 139105067049149) (lf 9445525676248111906828) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6912548903) (lf 864786795295408174) (lf 96768029491236) (lf 6912548903)) (node (lf 98530627489893313900199942) (lf 1116998268757737512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099005867797004452) (lf 846775146974248992) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3514795) (lf 8117261024846317568014) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7600842271574514024582) (lf 3195211) (lf 84672327663636) (lf 7600842271574514024582)) (node (lf 1482931) (lf 1144031966183538774) (lf 127558113624156) (lf 1482931)) (node (lf 6510223433) (lf 9150485876150976970798) (lf 6510223433) (lf 6510223433)) (node (lf 17114718443) (lf 990900781685899334) (lf 17114718443) (lf 17114718443))) (node (node (lf 85232590831888008332066826) (lf 3441021) (lf 8707908119275567382548) (lf 85232590831888008332066826)) (node (lf 105016045559963) (lf 1116987273641295900) (lf 1153043558988234820) (lf 105016045559963)) (node (lf 14967087323) (lf 8265105225299742343240) (lf 14967087323) (lf 14967087323)) (node (lf 1040503) (lf 8559982881516640485388) (lf 1040503) (lf 1040503))) (node (node (lf 18144022470681) (lf 1026927928028200990) (lf 10737975328) (lf 18144022470681)) (node (lf 17114325167) (lf 7822194193255813709854) (lf 17114325167) (lf 17114325167)) (node (lf 70925010329681) (lf 1062947927746248716) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445872510601273245884) (lf 891789697402585100) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10920940896786848227364) (lf 1008913530995081268) (lf 8707655926492527198244) (lf 10920940896786848227364)) (node (lf 5436416069) (lf 1135030259721961512) (lf 5436416069) (lf 5436416069)) (node (lf 9076843046387410583718) (lf 792723697793630244) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277077) (lf 90169483231246) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p38256 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15a29cbc4ff0f1216642b44fc5a48e082c936406b8f36117422f846108b21054209840b28ce195446888d9113a11f404880931e2251cc82e90591d8240fca38805d20ae149409b81251f8a01ac7ed8421272d51ce22c94649e233fc4a318f10a8e3166c22984ff0ad214d429c878d28df1bc43bb546380ba518aa36c1310a4951ae0309469813e4e6aa33c46108b2416ca32c05f28c700e403c5461813e142c085545fa5ae1e2496a545d88a6017c035545b8e161c1c2b6545988421074a2bc70b0e0e158aa2ac2bf0d9617f2463c8c707a5203646c880ca8a71e242b454518b063b123acc7590eca1b3aa27c21704f1227e32a856b113d51361d083b1059d512e20f842528930a141418026a88f4d7432a54458b0616448e64833915220caa1dc1630ac94f5e9eb943b0af2160c9a0543ba7ae4cb42b89334a7af15ec2c7858526494f0e0ae8161059d4ea60ef85ea955f113c014806726ba194a2b5c8a911a5159e2b584290acd2a9e06d84bc8f2b1c1c1bd93c2860b1c1c3ca42a385020cfc15282a3060a072c04f802694770184140943a946f2a9c5578a370f3a28ea557c7a50f562aba519ca3327ae4ea454354439e16048c8ca54418d8a1acc254543f8b3614e2442c885083550f64348888a8770de4182543986ea0eda38cc7050e3150de382862d0cfd1c76382871ca86b01cc80a543380ba017c80a8f39010a48daa18c013285f0bb4026542d886a10b42b494250ac550ae47b88cca6db1c149b65429a78a0a3aa13c2f126d95096030805f06e6037c0b8542386ea1f041de42fb84fa03f417d542184fa0beaa0fc06100be0ae415a817092df0d6c1b0896f107e261a482c9071209507675d808f205d506e316805094674f5c519541989fa053407f5417858a0ef2434c8f710d14ad643988caa077017c81d805d256a3d7aa0ac0ff26be1f92a09c0df2823121c25f540f8fde216443852b5810a4ad2431c86310ca240a41cc8ef10715036057828e909b241c426540b9f7e43140428ed8a81302147e95407810a46b2a02c1232109500e030834117ed500603280fd1da14ffe84b8edd022a42129fec2611e714fee37786610ee94f7637793dca7f302fc29a53f786ba0e2a9b1c2b126c6207a9f7c1371df920fe1bd93ee8fc31f8441f428f84f60a3a3c8c7070e4e1e429facf111e1e0fcc78953cd8152018402e93cd00c20174093811302563bf29f9c27f068e0b9c37982a4904b237441253f180c2017c2ad8172a7df01849f6c2810e620c329f5cf091e86046477953e98cd21dea9f3c85f11db23bc47653e580be09d49f142a984fe0aa29f1c68904a94f26030828127914f8641288dd11e14f7e13f82e705494f6e18a93daa7bb19843bb53db81fa443283ed07d024242529ecc83711d54f5e9eb8a8b0f5628a29ebc7a90f5e28da9eac9c90f52275a0bbc0d506e605c20b9c173058a05da9e6d3cd026a4f4e08f8eeea76f0e049db53d1a106048c86953cf8de61de29e6c06100ba3c5484d811b22254f2e2d785d8a7930dbc18253b780c2017c06f93b6917f237445f48df8e0a1bb417587168fc71f8c46f86aea78f16bc2ff4be185622f841c553c590ba20de47e8836a7871cc43ca48418fc6210415853c1871607f49dfc85f104723bc41148b9920e22e29dec12f20f94eee36382cea7731bdc15348058246045484d47df8fbe20129dbc56102f54ed614087070e621b3a4dcc9b9037a06ec50049b9939a06fc4dc53b384fe0a8a153c27f054d4ec694f874125314ebe02e8aaba3be48fc1098f38954f2a9c55587a114654eb610a9230a7570d8c39182f984fa0be29d4c7ad154d4e9e117834503a94e9645c8907103d095e393879284ab09541618256a7474e7c05a53a1835e07b29cfc86d0fff23643ff539d890e12a29cdc50502154e660ac8155021e1dfe14083070d760b3a150c27f05411dee3bf86b30ef52fde140872d061526b61408304933b268c4d684db13392f869b1885a8bc71c145fb45dd8e1207942db85fc877f177435a85e287770efc15a83ba97b32f845ec87a317bd4e5e04f810aa72b1bd42ec47c38f860dd43ca539380ba01aa1d7c3af073e0b3a463c86f0c361f6e3ed88c6a7230174113845500d94e3e467938d91ce21aa448c2c3076d20be229806a8cff0bbc38e455d90d223dc448424184820ac441788ef10890fb61e383ec895b1c2c33f8439091a157439784bd058a1e52252c4a50d6e12b29c5c6b30d8a128a9c4c21900d920c646e8830a70f02fc2544bf985e21c725fbc2f10e352fb65f68bf917fa13145f94bed97da2fdc2648bee97db133c26d8beca70b017c03d538383d216bc2fe53818dd21c529bfc4470b7e194a9bec2e707714dee29287eb26f3236444e53778786111c2e3803307a54dd631e8438a6e703c4060537190de2076454881ca6df142c21c536d8dce1c629b5c03303e2170c0e2536985da0ef2439c8f510e54d9e00b8050a6cb0ac441a9363920e21029abc3810e4e4d5a3f8c8f50fe14d8607782cea6bf23d4403535d91a622a43f6481b8fd2239c40d535b8b82194a9acc5190dba1d3a456c8af11594d5e383855b0f6e1e529aac37b0e620c229a9c1e90c052aee26d84e7099e2aea68ac2d304f60704192828c95772aec68a935181b212f29a7c35b06ba31e29a6c2d306220e322f5c5ad0bd5) (ReplayFast.packedGroup 6 0x22a446d54918f0619eaa1dc47709fe166ca1d548d81e252321d6c3ad291f00ec01e82cea91b521c06154898c6619eaa43c0150099520e1e99477a71e194aa3ac085249109363a4852480f7017c021824d00f551ce17382ed018151b60b382cea8c31404367545fa906118c2329332a223039402648d3a22204b446951119e260484888484b85622194425480991ee2022a09d413024a04c48885413a382045c8a6480780be142c0b58806a8234d747868ef702323d929aed35d022a04bc8a0535da346048c8865355841a3cea3f3c8f70fcd4c8e1e48438a63b08049bf52c9a58a1d049645319a632049409b8fb6a6333f2408e8fdea62f0184a30531585024d5296bca2b147a1e8c51a489d913a23644364807900e042a397c72f06094b4e3a486549823303c5ff87a318214b3615a8252a59700e4026430985020de418447ef8fde04b408b81311df91fbe3f78139024a3bba3f7cf150242444a205c4150826102c3a487ee97f31c145fc441185020c22183c281060d01ae035846708b6104480e44bf8e1612fa45ec8ef11791046208806b08c6116ca39816324e5472e0d181a105da0eda72dc59b0345238607a804c882301ac22d841124911fbea3a8654882f2384357441180d6118c22d84150826102c2088417264a4cc48e187490262082c8e5441780d6116c93b87ef082201ac233845b082a104c205820b082e396c83087490262472a8ddc09f018d46de06a837d02e1396e72d845b02d646dc08b8131229946de105845b082a104c20591b70caa234446c889d237649c28dbc74924e1396e105805d08ce116c20a8413081646dc72d90610e92472e32a88d111b222748ddc5870a4946de08b812902624534a3090e6a0bf005c0e94f8b802e0742403c01500f1105e20b806a8fdf01ac231845b100e01ac20887ee902b22bc40a47ef88b6119c3f78459082a102c8e391c11fe6082c3a4805f0caa00e403c814102d63e2a20bc45b230510460358411105e105a72dc45928c5105e233845b10d6116c72d859920be105a469c1171df510460358411105e119c22d8e5b10d6116c20b87ef88b6417a20bc05f082a102c8e391cb1e26082c3a1865511a622a43f68417024204cc88887ef2131105e20b840b00ce00b48d6441180d6116c93b8411105f0174417441180d6119c22d8e5b082221aa72dc46308b6201a208c06b0416102c20a84110caa396c22d8459272e05040b58f8b20bf02347a04f8b9e264444090905e9cb7119422d8e5a882301ac232846708c6116c22c87390822114c7c584110e7201ac231845b236e49ca8dcc5bb0ca546de229846508b611648dc92789f17366c831906909fe521a208c41100d5396e72d8f948823119c22d841110d73b0c0468ff28823118c22d8411100f3e3c04691c28823082c232845b08b2105c20a84130822102c7c58f131f2a3dc49cb814102d61a4c77d8f91022e0fdc2df937f1196233c47a88e7100e21ac07f800507a53e2e105846508b6116472d939702d61a4c04691ad222247140908f8a9cb702348e4407d8b0e148a035c07d25a601ac965845d259e46dc966874125ae396c2ce91baa623148c8dfc8991111396e03e92cb08be117496792d300d646dc966874128be4b5c230903f00be4b5472d84592376058ca4480790ace141ca3b48cd919a23dc44451b780fa4b2c230903f28ba46da8ddc093234146e69cb816d282146de03e92cb01223d8a7c5c417082a102c016937f26ba019a788c70b28251ff647387fc9d0b201c47a88669d0303e473fc2b704a501f69338f8b00d61164230845f08ba3c44a3691b900fa024c8db407da62a017439c816300fa01e402180411cfe1d247438e85264246ec9914e7f82c639fc7409317263246eea26824f0b3a1e243ec81a505e20b3a8dcd3110e924c728dbd1bb0e9246da7f8c03927093c4622e84611f1601ac39c84531e2250fca2e90589e233e2c229845d08be1184031806b0e72116404991bb1fe246f48dc8f110e8605b4a0891bea91700e40285487a72e1e2429994130ac5504627f85990f1214cc2b18fdb8e165042322c6450c861b3a7c5c06b1f163f6c0489486a913058ca2953158e861d1498a5487a6161d24982548580be01f2a36d05b0e92415a7edcf870e923e027c5c06b1fb63e2ca368739287f13fca1f4f8b9f1651b6933845d28d93e2e7ed8f8b290211640b194649f173e2c0488f869f1711847c580911d813e2e035874308be108422c816301223e2ca298f88a9074c7c9868469260d4c7e22f845d263d52067bf808320a951fe0118438a8a71674a29547d8f1e15a2a3dc0f700a951e63968306a8d30f2c367526b85da0ed2035c06b24cd417e20b84130816232c46988f51152201c3f680ff000a019a7edcf3f011a46027e2c0f1009d1fbe0b5946888fb21643f7406b882a102c230845d1f8a01ac82f905b20b240fc32a88d111b2227423e809101263b047f8805d02b63f6ca3c812524d551e602e841308161494935c82f20ad417e035845d20be058c935546d81223e0a82fc0932301226647b889880d7118422f8fc508ba116420a8413081601aca39905d20b6416482f903f272e1e2432a905711a2236444e946d1fe216742b4850b1fb6049423e8524a8db104c205946ca8ef010425f546d8b1651b2a3ac8d128e34de4292546789fe)) (q (ReplayFast.packedGroup 6 0x3fc2ab5c47702de518aab4c445093a538c44e94d2aa4b0b6438954838b7e520a3fdc09b006254949cf87fb081a4d7c07f5567888e0f42ab2c5390a6a1bc439486ceaac71cc41bd8792aac30de408754e38062538aaafc47702d6518a110c22100d953ae40494eaaabb136426283deaab721dc405407d892e01f2aacc5c72a45555601c955511b505a60b381692aaf0b3caaac0f52595554e06f84c0aaa312cc2aec3d10aba13b2aa7c469108d551e01c95472595553604f8027035e0b3c0b4824700ed236e03c88db2709552e204948aaa930ba4152539f893654949cf83d0aa1b5434033550b893e542aaa3c079270a03d407688db86fa236aaa2c48f097d534e2bb94d2aa87027c08747338872043c3998306aa830284a9fc4b7092554f60e68026aa7713f407f553988f201e2a29c46528a551b60b4946caa6f027ca0a853b2a6b043c0b488d4aa6718c421c553186f61cc4183552f81ea523aa96c099016954ae00b81d4aa3f0f1ca8f552589365492a94c0ed059d549e02482ceaa4b039c05a55238c66194aa90c4510eda128429d536f80c24dba2f8c4710be1547e31e9498a9ef1bb4a7b551d8966543aa8dc051002e5412a8cc0c10df2030aa8bc16308ee5192a8ac47900f64f0ca3255138b3e14e2a88c4af0bca0fba9ccc4792731543e23285e707b95436a0783d2aa17190431f86ceaa13030406195078df24eca473c09b0236239aa82c1d103a6175c1525503804202640e88287016d540643b889aa9ff1f6c30e54fd89660f7aa7dd4610d9e190421c46118c222b9aa7cc87d1145532e23294caa9ef0bac38c54f58042074aa79c15700fd53c628686cea6471db43ad946126461b3aa77c37711a952fe08d94bea9c71114a7154ed88f2518aa75c8a30a9953a62399384a9cf126c1e854e58b860f4aa71c49d07a153861bd87310f31537e2d785fca9bb01e402082cea9b7121c25e54d98d36177aa6bc86d0ffe02e2a6ac69b0811040627b8100a9a713d4291536181ee4d82a68c4b901c552c627a94b0a99f53341e854cb8b860fdca6554cd90e6219aa65c3d30bce219c43983e0a9931c4468d48798a9a229c43c54c7843201a20dcc031037153163c48562a987026c08f80fea9831cd418454bf813603faa5ec159021e0c1c46a86c529771acca5cc4a90a7552de229806ca96b005402754b390ce13dc42354b18ae2148a9b7c47526dd52be01f8026a95b0ba49d954ab81ca02d2a54c41d2725529ea47804c8373194c9c79478802302e40dc8010a94b125c1e854a3835e009a487c857121d528609a802900cd51f62fc93a091eb142c47a5479893a0f5a007d35f09ee03fc0078846a8bf13dc04d8100a8a7179c1f0467987c219e4454887aa83300fc0265415813e042a1d6c39d07594ea6078804ca733092c9c2539789fa23da9c4c3ad009903ce07580f3059d4e1e125847929094d36239804500fd4c7e04f80c2955f17cc0f64911804203022f8c5f107d9241e239804500f123f645d88c90e9d231e03093988d0f0f0c46344ad8d0e12b247dc057155d23de014941491eb11d4a2948ef88ea51f2473c05b2831239638093a8900b046c40248e38df24e1a46ec05d271117ae38085ea8bdb1c042f645ef8e0217ba1e8c3c307a10f561e183d487af0f0c1eb43cf87860f3a1e9c3c307a50bf613e82fc85ef09f417b47138dfa1c4a3c3c6ff0f0d1e1637f87848203016c08043dd878a0f721f0c3c507c103fe02d80fe851b09ec146429184f60a4203ac05900e90f7e1e283de91b30d6c9a6406780ae019a46ac28128f122be43f945e900f11dc403487f88b64c7a432c475272d215e432885690532194414485991de21fa421c8ef1085004642c8010901f2164407480190b220023f9c8590fe521f647b887c903323dc40c4811915e20423fcc8af0ff122d646e88b48fef23743fb441791fa105a464c8fd11f522ce47e88b2909f23f4427482b920e20aa409c9071025228646c8910912b236444a489391ce224a43bc8e710ed211e47a8846910723d446a488191ea2282357c8e50d5d21fe47186ae8c77232431d441b9102106a43ec87f08352126441841a908f21f420d42b190920ac2422c8470561210e42282b08fbb210c15840118fba0042a4fc06100be05caa41c447290551569c984210215509e3829426a86f1f4ca1b4aa7891e2a9a12bc70704ad4f1e38493c68f871c1c3e1539b80c24e6a9c0c705270119fe382867ea7071c249c1410d80c20432084c0610211043e030810e8223018408843ef878e0fba03bc05f00ed01fe02f807e861b0a04186430b85020c2a3ccc7070f311e4e38387928217018408544938792124a034c05d00d11c6e382871a8e2f1c1438b47158e0a1c523cbc7070f2d029e14280a6854b09fc15245ff8e1217fa9a9c70926a5180e38486028bf71c242fd4d158dc634522fec7090bf91806384860087d70f1c1f545b9879616e20dac283036901e602f807880db017403653518e164d4225dc70b0975130e38584c2897b1c2c25e44c18e16130203dc47900f51b06360945492df0d7c4b748d78cf6153c46b88a791b2229aa0ac0570236026ca0a8066a93b0b3c079949b852e0302a4cc471087151862819460a92f03dc02648758966106c1ef887f11ee21d2a4ac41d085214d2a49c2432741236e12182ce9153) (q (ReplayFast.packedGroup 6 0x1940398eb8ad4f004c02653c587164f1414656a580be096c133825513d15a8e13589a6ad4301841a18bf692bb1a6438c481b8c1a25720e3c81b038d4f561a2834727a95a7e3b58538ad3b1c943c3569b8e4a15143c3471b8dda1c6ab4cc2eb05491c6e175871aad2f0bac37693b2a7ab4f544e95695935a0c2c15a86b32765295619c93c892c7258c545851f14a95a4e1bb89acad231b143c94a65889e019a4b1c9630a3614745324963929a14644b149778a8215144bb568f878e0f24b1543e581c20f947ed54398f664db23dec2ef0f7a50e2b46c15728aa4e4c00a841d00f15a2e37585e28f171e2c0b28568ad132fe402a47f38fe622aab43c2c904a55a165fc804cad071dc4367568185260742b3fc4310d1559f6111806cacf711cc022890707d60504257854cacf30ba41505677812646cab3ac1b5004d59ce01f80508a7b10fc29e5671806e514ab37c591090159b624c84ecacd746fc29256698c520efab33c431004d59961078066aafb55f42405663813e5054286939b2cc3546425180c2acbf16bc2fd41a581ca15bc0d2565d874e069ab2dc159033d596610e80688147028c0aa810aacaf0a640e8565587560d5ab29c1af03a159462eb85d30d9d235e03c9385028208dc46b564f87560e9c353564d88be117497e564b8e9218cca23564988be10f4acad4e3287a5652b23c2e103e9212e13e8365109559160ef96438b5a17b2b20c3490ef551fe030850f060651fab1fc455045201b22bbc4f7023203fa126c1310aee13d4225824cac7b1124b1dc02d07a157b625795ecac731144219865d0a7558de1e8889d0a4158d606f84bcac67058c483563191364e341e75527808e549ab17d58f052152661e39498ac5b0bb41dc562b81b212faa3fd47f021d58a6062962780420752a95d52b0099578623395e0ac4b1dcc3b885d8ac4714bc3788774a0f3156c1c08796a01f41e4802900f0b7e404283cd6230b86171c83c5623a0a2170482756218dfa0b940668842ac3f0cac198831f1911306e60d8c1d15de0c445794c1d98360c5418d8c1cac2f0854b0b561d888e10f47c94c23897a0fba60dcaf118360c9c611561b84124eb491f5611850209fcb0855f3abe63d42b0cc21323c1585e10791ee9843585c61b8c21062230c2b0bd61718460c7460e5617862e0ca460d561581aa05ea695c0bf1a5509060f082408cb3035c06980268ca3194420786589b37366c6a4808b1ae5366e04180911b35584e3b58536ac230eac3b583509abf351c6af560f8b8e17047bb480d901a2232b06c1f105160722b05c4470b7e10041e95609a81e019ab03cf25010a400a6c8ce8501fd357e7268d91010a357a6a3cd47010602446cc4d479ade022c6a356059ee2022c75f560387a64dc69b881c89e6317dc1f74d2b8df20a9a67fceb101163b82560cabf1eb63b2c0458f92957f2afc9588085206d2afe048808320cd2af679885c71f552ae655c8f91087a3dda55cc44908864baa55bc7212b461d3c46489088e570d7413181dd0e552ad655e8ab5157e2adc2678ab8957f135c2688d08956b2af467f8ab509ce340a55ecac11a562af42718abe9a5713a42728d2a9583133426984d51581580601b846700e957fe0419048abfb11742bc8480abf700c4ae54b1d963a2ca418e8b5eaa4b1b64a9247538dbe0cd414787530fc2240aafcc84d11f157de230902cabeb16fc2e08e048c4318849e355f389663d5aaf8c63308be211aaf7c20d0ca957b60a08564aa5b0394a96453d89ea117443e43e1806e0f8229bc537084214f2af5d3790a5157a608788d50215153e3c1854eabcf087403655e59102219aa23c44f288e019aaf1c4b32bc300dc1ef545fa8be02e4aefc31d0a4d57763a48526a98713dca6155db893252c2aecc47928c9575e44e8526abab1f9403355d387a2227429155d1ab8e529a9c4c0f1073a4e22ae7c07704864d82ae6c455272552f6a5e810aab9710f41e855c988120152ae3c0f5052a0302ae2d4a91fe11cae16d872aab87125c5a3422188aa0882ae0c4791fe156fe01c9398ab7b077c30481faab7707440e995b98c4e237aadbc68503d217f2adac50b02191f0e2aa87c30d8a4d42ad9c0272892078c167472b83fa4efc1c947298e521cac21c55b18cc618a42ec55af8c0e17aaad6c01703ad56ae1278161290917c6203803f0be156a622985348f6f1c9c3db8774ab4f1c94a10441186de1042ad2c6dd0a3e1d3aa74c04529d1568e3908784ab431ed41bf868904ad567e35986b70aaa12f41628304ab3b1a0c3cb559b8d621afc25455998e4e0c12acbc4ff08ea10e243dc5730901186e2f3861b0fb621eaacac5890901144e289864eab2714d429e84f30e72564642388cb0ca9563e412883aaac35584a0a48d586f22352ac6c5992989562e39c8538a98b11d4a62441b883656269bc8520ab0f056ca0a558584264942ac1c3df2aba134405a558188ee058c03c557f82b6068aabec847110d55ee4438480a5271184949538789024b5643b888aa59f13dc43e529388b6117422f91a125aa4a4c81f92cf02c64e1a9b5c0330b864dac9b883d2aadf142c0bc531782d64c5aaacc6f72add21261038633109255620e2d371038955e646d957782da01e2424c56b109155d623b8078aae700cc2e383d6aae34e2c183556f839e4ecaab6d46306fa) (ReplayFast.packedGroup 6 0x1d4c3348a99125628b43d5903b04da269a495c66915321b4c187864928660cec1a28a1714021c8c16c943112561d3447f883911da0a3438981f1134d24ae500895900c2006c02f879d0f522a7454093e52846066c4f4819d12fa24ac060807301fa02ac7db47538c9210d4212879b0ed22a643478a71145a1f5c1a283ab12b214e45408a01279a147416c875297ef0e340bb89cd0fa61a3c5168a71ad4a50ca4e6c013009a29c402849b9939a5a8c1c6805d12b2019479c438d82ee10dc212801d04b6269c7b6867103a61a7434d8bf7061e1dcc3b78715152a0b8c8228a2d04f2568454e83610f4a0e3442f885b107224144dc9403142e5a7429f85a127ae2a024dcc2e3140226e488cc6d9051941164e6805d074e0d1c2d589b912b22a04032818f1e0d2fde00e81d3139a269c030805d00be2fdc50b9045145a296c50089b90632581c902504580c22fdc50b801d03a627344d3805d00be0e0c1898279249225bcad09607153a26e43d2969715293db60bb8061043e086c7b68a990d3a1a6c3488277145a41144b783170652285cb4a8a0092df25bc92450458f421eac54e8a950e2a1c7435982b50f253db6334817694b70b9c52ac6f3276528ee3e482ef26d925be02e805f208a02147b648d980e63fa217bcecb1e3602247c942e1a04a02048c54189a3c2561479d417785ee269c0bb8189145a09b416d82e112fa25bc0c288d914762a6452a830f067e0e2c50b895910b61c8c07e884d284129560bb8189145a28ec54c8185134e0b6c136805d046606dc52a8a17107e5a4c54e89e90f4207741c9885f104607d252ac18500c20c5cb5b910c9477061403096a10696285c9ed895891b30bdc0bb8189145a0b844be818512de269c16d826d00ba007450081d52d4e08cc187838b10be216c42e8839109a232446c8a3b153a295414786d90dbe2a5454c82f1287129565008a2d030a004c0288a550f36296c54c87ab152a29c63168bf894b71e6ca138959152a02c49e687af14b614bc5404a55942e01841a8895901fa4f343b591189477236450b830f2d6e569a46cc30f107e0d0c54e8a9912b21b7c39087a1051e1d3c28893cc85c30bdc030805f05c2285c1bc817101aa5a9a170c05d05ee05dc00e8189145a0b840ea8233061e2804a4f853f283e269c16d826d00c2017c1ad96a701aa46dc0b880f913d20e0405481dd153a28ec46c879b0f4a1e8454a9427153128ee42f885b1072208c482828f03fa5a7436c86050f361c7454a42e1a93e14fc4d382db04da018402f82e1061e0d2c19f8a99142e25641ad818d0716216c48296ad153a4fc49db8381150229c40b884d101aa24aa170c05d1476285c4ac818d062a4ebca3a8f0c8313269c030805d003a017c0c481b703aa0d1452a8231142e096c138827d13d207741b196a912fa50941b9817114e2032c06a870312560b849b19646ad5301ccb5493af80be3fa20c4c06100ba017c117823304e20d1419d839713d2280450b895903ba0d8c0c4897d100701cc0c080fd1fa5062616a827b00c2017ca12817114e2032c06a8703108224ac4018189015603a20bbc06100be5a9c9d796b502ee25f2b5ac9cd2d865ad4b54c18112b14ebe4e696a3003a074c9d796a7145a09e4b5491b712fa0614b5a821323155ad602e8f08a36f018402f91b6ad5300740e9805d00be5aa47838eb701125af2b54c05f22c61c3e0408ffe85ef5aa451696b52d7e1c3c540801d00260bdc10b804d03aa03dc07882a50df25b0217bc2f700ba5afc11996a9145a1c3c5408435084a01844ac81a701ee03c4b5c8ee11df6047c7c685390ed64db47cb87af15295ae65408583086a109402e8f430b1e14e43b58f4c85ef0174b5f8233061e096cb548a2d02fa0bdc0428273134e27a416d835d03ba5ae217bc05d2d7e08ccb54870f061e096c516817d00c25a9c07889592d8e5a841a58a1714020d6c169838b10be216c41c884d05ee0a3c84386d902462a54873876b284d0bde08d82f6ad8f25645408435084a018454c85390a3a453408d90e6ad8b49dc10991e6ad7f2734b5f96c380ca2562b5fc70f15025aecb548a2d2d7a269cb5380f701e25afc69582a72d83296c37684db15295afe4e68a81086a109402e805f140226e419296070b1e160c79b969f1e595af602e8f40ad7700740e956af939a5a8ca1956a9ad5209dcb5756b781fa2562b57c05d003a4e9c118470f80261c3c395c19d00991c3e0be96af145a5adc4f489a7002601340cc80f112fa256403996bb14021c3ca7b8a950e561e943d58a9d15321c9c1a586f30eed1cae030805d00be3f94767811b1fa11c3e16d826706ba05f4030805f0f361f442cf87cb0f7e1cac1c98a9526322a6454e886110ba1c3c39087f711921d3c04a8123026a3edab5dc1dd05b6099c1ae83272d730e2c42d882b04795ade51682732d6b269c1369432ad270184b4956af939a5a8ca1989cd2d4605f402e96a9145a269cb53827905b606644be896f12b20cac032838b10b6213448296af0a7e1674b5a8a9d2d5a2a64a138a950f4a3d32b5ac83f2b42285c54c80fd2d671c8ca1056afad5e2a743df86892d630dfc3cb56afad5e285c39282faad5f01841bb830d0d8a1cb49a88a9914e21524b56c7a12d571c843c356a9939a5a8c02e801d00be074cb5393af032e09d44ac897d13d2)))) (q (q (ReplayFast.packedGroup 6 0x5d7cbac956d2ea95d661e3911300be5d62bafc47328c60504baf955f22f642cc3fd9128aec757f4bb0d43d2d815d7e21e90b32d825d769c6888b2bfa48eabadc4f7023201f2ba7d74f2eaf024c8c55751a87a57f2ba7c473078e444ca31956d087a017cba8974f105e05bcba582b7035e2a64a5380bd00d2075410085bb01265d5c437856b2a464632babc3cf092e4612ba7c4732abe518c0a083c72916101c02f80932e9e21bc2b5918921264424742918508a613fc0368439040218c49bf575188e6518c1e3911300be5d44bab9759813e2a640b4575788e655b4a319755ad7e05d2ba9c58128895d4621e80932e9e4e3444595fd230d5d3eb609092ae935d2479c416f82de0f1c889890700f65d2aba6c45d0b021202ba5c03902da2382ba4c0931e11238647082ce82df05bc127c24f26995c4e2399712a5a7082c9694e7b9cf60fdc74757478072017c1e39448ab2318ccac85745801a02e2ba1c09f00be107c2108027282a06bca365741867e0752424c3c310915cfeaf888868be717cc9d0573d852e0742b9dc56b0cad227e0a284fd0a9909361268749113d5ce642787dca9a704aca695737813e0302a69c49d29a55bc602d96f0ae6b171c1038652a963241ca5894e8ae6749d41fb9266ae633e441fb8f7eae5f0fc4a45572d81263d62441c88311955cae2829542ae53126c8545727893642e2b92c49b21dd4ef609681332131444e02f80392891201640293bd024e04d488953bd900a4ef48445569a30649cc85c956924e15c8e13f828303ad5c8602f83c7008a241ca7484392706157c1f7535d80c61fbc9ae571f841e479aabbc0412aed5c7690a9569242d5c6e14c9719874e0d5ab8bc04311b55c56022890702ba236ab89c7090e1601141f7571182ae0432b1cc4512c7219c2b87d70f027204d484a570fa34604cc84d51d3a35204e48e94487890e128ab86c45f2e17163c24050838936420ab84c1332e0f126cb82c067281e0f4283fc121026641fab7fd6ff23e1530e123816100ed3a16a718e8529855c0ea748247048658cc2398045080e0fb41f580550e124d443669360a62710041f99312ae030e9c1d99254adff083c9294dbb892e126c6dd56fd81e24b2ab7dd4e3281e52828dec45f08b646f28ecc5730b124762b7cd4e9048e090c4838473078e00e402f96bf2596512407a95552d925bde38483eeadeb102402854fb88a253eab79c45f090154d604f953528295bc627e8846addf13dc27a914eaaf311dc01c9578addb162c2c0927cadd745bc091910682cf01e40b388daadd311dc0b58078adcf055c9cd801500f15b9628794f0adc700e47e256e188425b7e2198670adbb1c4427856db88ee058ca4256d9804a0742b6bc5a103455b5623b807eada70a4c0ec442b883a10ac33856d18dee4ecab67c045120e5b36b6483eea9bb4f0ca6e56cb8c7e17f2b64c70b01be0b3ab63c4510ee650faa48c46929215b0e2398408ad83126cafd56bf81da4b2ab25c0d511b5587e06a80f8ac370a640ec41c580660712b06c2152c954e7e017960c94e300c49cf41b9889606e2007c05b001d1e463c88a7093731b6c4dc438d8f560e32af7c44f2bdd3076b0f8c1cabe31104af854cb8066532a3fdc1130ff550c6222943097ef0b645fb478b8b3a1e2aaf1c4672bc55866187961aa75b08349d654d1842a5862023c04729a151e60189478a0770dcc81d511985b24462b56c3612d590f8623383e0ad3b0d9cb4e56458c125912798c4711e615876224961cad7b167cb0955e788a6579aab9c4472ae5569e1b395a6ab5711e4ad554a1889a528247ac15b11e9239630488e4a8ef111ca3b83d2ad73114cb3e4a5b868e296a3e3c7c7284d34ae1748d2aad6f03647ed4aa78e162a9ab5ac5050a715abe0cc939aad531dccb4956a789ea1532286c50d09795a9624b83f52c795a8e37b85d8acb73f140789585075a596ab50c0f1263d5a6e0ac839d03455a5627f859b0a695a4e282853aac8f50f42405569825655a2ac3c2ff02b20422ac2c051007a553e9b08054aa4b056ca7754fd9d3636240428da69b4b3a646d280851b0d53be285810aa98352fc24d880b271a58f2a58c37d04a5528e2ea81d2a93f0bc438c54838bce1a1aa34c0a3059d01f6222807ca8730fcc9bb5431892e52c2a12c0351529507e05e8026a8231f8c47c874ea80710e49f8c3c928d14f961138670a7b71bac38a53d98ab60c129e6c50b2b0d041e08394c0838b07141e953b7892a58f29d7c4870975481627a954ea36f0f0ca41504587f6514a81dc1972c593db61a194ee97ef44649ec9524953b027c0844a99878e0124a514a9588c653f2540c0d901f129c63cb879506ea0d4a516c7230e9d285e371828e9403018402e89e98fde50424e6c6f9017e55224dcc32d0c9a1d324d3c435085a50b40cb856892fb1b54309896f85c61c4a4acc3672d3524ae334823290c7021493d47538dbe0a3a1c6c2df0da60c5c391838f10c61d320bbc177071a24ac51687530d1e29c23a9c753139a2a52495c753152a1f4c4e6475382ee1d4c4958a99071a50cc4ac8a2d00be50c44b7868f04aa27a413289a692df017c1db837506e60dc454e897d13d21e74039902892b3256450b87ab2d4a0c5c347896e92b34f24b498a2d04ce27a2495c38d02ee19a4b574753871a05dc4dc8bf7152a) (ReplayFast.packedGroup 6 0x56cc0d797a10b3e1a92bd0d4952f421bd424584a8af4710f41e183990c6b0ddc0d197110ade1204444888710d25b0434386330c695e7e007951725960394bcd8039292e5454bce805102c2065c9e18199035e5e7abd0c1d303aa0a6c1a5853709520f242458026af3f18b431486a503aa5af43b5829b09521f643628798af3b003ca8b92cb01ca5e6cbcc96110d515e6e21e97131ada35349008d78af33003c96580ef0072525ca8b96f52f2f017c1e3847329d2241c0b093c32b6607a455383eeaf2b1204bc9c8cd0ca15e461b883b6aec3003ca8b8fa5087a5bf4afe97611dd15e36ad5807b2f134d840265787888e0f4c32bd38f0cad5e0e24a9566af0312542ae577d8936437abbdc63308ca211abb7c63308ca21f2ba5c7d7077558a610587492b2157ae1ba8796ab8312ccae0556b895e5702966d4e3093a04ac8bbd5eb10d93a062fc83ee906706c42dc4647804a06c421c87290c8d1fee24a96288d03016c8bb464b8c661952111c41910d222640b7c3cf0c9614820b6c78d0e6d05a620b88bb11c9003e0078e31001e38940498dda801f05a491b81692e5e05bc3fd816d2eda20cc0b6844700720134a4584072b8a088c96680f90d0247248da8465001e3a02340c2230072013496680f9105e55ac340841d00da59f410092492ede49e2ab5c039009a522cab58253057e18a4ba5576f8c6649cc1269270aedb49e447091e6aecf18cc93c556da9d2552a470c6332efd20ce351816d82da238471784792ada01ec41994ec91c320bcab4416da30611e4ab6807b29da5d9c0b680391c5e2382ba4d74921715d9eaaf90b9088e5d262bb912ea9f3016ca7c549b81ea526aba1c1af03a953e627e94f9113d5706073976a8ff705a47a045778136044c5384005800a4d7c2bb416fa4ee05a6b97816f2e925d9c3fd816922f545de27b95f082d31fec21e83c302d257048de92cb01ca5db4bb7916b22e245dcba184b30af257f4319882f01da22242d1916f098229ac29e576f887a4ddcbbf938d0c66222c8ebd5fd23ad5db621e83c32abe20bcbb6977f0c664632bb6d177220e45bc02d858309ee5cfeb9f8480ae8710f48b5917124024242b43d17122ee441c31996f1110e57f2ae0c7fb08f253b403d956d02824b2c07280d51bb20b3c07a976f02d657020b4c7fb087a00e40268169237a571400792cd044603e4740d4a90d0300e4ab6976d04a60afcba1939284470b14b43400f8072017c23b955f2ad655dc7409463105e5df40a082532ca60afc10082232e9616ec8c6910922fa46143199523024a003c46541698072013407294ed01aa1a040b495c1887a461c8c09093240315e48dc4681aa9653b401c804d01aa11e4ab6807b0d0237641674681aabe522ca7681412b8211e401c804d00be03d4174920108a613fc3148680aeef21bc2b586508d030754012868108715dbe4179200a2e7171c2df9172a40346148848e85212505a623c94ed00f605a4bb651b989665daa48ac49714b91fee9658093087a00e41e1805f0ff65dd48dc97872eee20bcbb7977b1112221c07a886926ee47f48fb978923f6480404f84f501da12ccae295b32be2130448a577b887a5e04bb757778072017cae094ed01aa05d4bbb809f01ea5dea8dcd77500725e348dc82c505920354bc151b9aeea5e3421e83c32b8a4b3407c882f2ede2224443942b237255b41be8429282a5dc491d96f1225146e601c805f2efa094cbb891b8a59b0adc9665777887a5ddabc6c43d08f253b403d956d01aa05d40b49777905e5dbcbc688888ff7024c965954b08ee557cab5957728c60504bbb87fb2ee218dc8ef80330b8e51dabc7c5c72eb11fee01c807b0ff603d4bb482ce8ff710f42c887fb08b61204bc0c88910d24ddcb6090a4aeef522c31497772ef25d2e23b8ff128c655dcab5803900be3a04bc0974a9d0311dc7f895772ad63a02bbbd48b0c5211dca3181412abe10f403d85912eee5e34444848108b61fee89b87fb21855e36434978bad8242cabbbc4771fe2518cabb956b0072017cba5977d2eed5e26bba91fd23ee44742c0974d0966221c440889eaf0f52a4ab65785a7c21c4abc1c25300ed5e06bbe81e303a95dfe01985c7040e51dabbec0f5017a5dee9c9841f2b655de613f977785060752bbac45b08ba4a9abb9c22300d15dc63199240aedf1204ba6858b256d5db6ab6817528c55d9ebb3918aaed700c424d855c82d300e40b49769a8964e4abb3c093247d5d9622f845b26415d5e01994e4aeab107c036531d84fe0a0c35c86cb0bb2075204ec0ed013a030a8dcc1af2ca6075410091b891fb1e247ab4833ae9605a4baa4687ad823baa31acee52de23b422f7c0d5059d09be439945281c703b404e80e282df5cbc1ec847302de5d247f8948b080e09bc91f83d908e63fc4a4584072eae09be137917b087a48f42c885ef0c6a4dda31bc20100d117be2c885bf087a17bc31ac86f271a15ac445848100d2105498e45ef887a0f3c24b882f23f509be11b843d012646242df916326ee00cc103868703e221bc9c6947726d615ac419881d0fb6222c20a86350c6e18cc0d5865104de072430e84810bde1eac19486d90b0623f2322c6450d155d7ea1e9376aeb318cca3b574fad824ddc76a4687806607c4343416fae5e5d24ba7948b080e5d7cbac816f0d455d6623994632e9e)) (q (ReplayFast.packedGroup 6 0x4e34b6057b9842602148f355d181e2027cac395d0ae8757540d3969b01ee4d84bcf9742af6700fc204547d848a51f2b8dd249042e5c6abd8c2131ffd57c6b05956720861254b5e45138c665bcc28995f0af474cacb7d90eeaf2f116c1ff84490b06591cb52578b87ea499abaec3ff07ea4152ba0c41d0ac958362039672ac1300b422496a502725822af7d759204d575607881a6aa6f4d84a53550f82725832a08c49724e1011602283ea9c1f125c84d4dcf85325cda27dc5052a6d13bebab943d2de50f7e20e853a801313eca8b800907be13bc1ff84492eba373c27783df07fe5e2a705c08f22c9373eb7e84fa8ff7112401683d32c7a16ec3fd44fb89de002404783df22f513be91b83df89f65e8c93b40b7aa2e4cc474a8e93089200b40db92cb2e5e5e34b7e80e501de4cec876971108d2126ca73930b10ce21b425988730ffe2254a8783df2ed613bc005857b016a02dc0998bf69b9b046cbd695d48a2f43ac8a89397265d13ee27d80092f625e8c1068449005a4b2c078972f07a6145c438847908fa519403381572172046c6e68dcf2f19145e1068449005a0f4c437856b2a4649e227dd72f0b8e002410697b12a2e5e8c2248517242e13ec23c94650282055cb7e9121272e42a227dd5170b8e485c7078e0b0b7a17141068039089200b402b83c3243a18cc23496fd2e5242a4b1e96fb10de219c438856b11525ebc42384fb08fa57bc0ab84f900ce01dc09982372922504228bc009041a5ec401c97a3089200b496580f101de5c4428b847900f656aca3281572172539c438847d00ce046c6e68dcf2f115c4601c94972a2e0f1cb8991132f2d145ebd192672f62545c96580f101ca171c2df8009041a5e8c224802d2f7e58f4433886d10e221cc3ff889508fa019cbd9851721de4ccc2598a952ed613bc005857b17ee02da28bd7a30012083401684492f625efcb1e887108fa019cbd9924910de15ac4338057078618ccbbd95ef09e6145c93885bb0c661124b1e88672a2e0f0cbdc86872e220084ba094f4af67002409997b2af7f126cbd9d7a32f665ec290cd2190be2483abddc41d085211dca4a97bb0a755ef68e385c722d95ec6bd197b12305519e2cd9466af1b00e4bc657bb8ed616a29bfc63326fd5ee693997ad225d577624e84f52bb95bc60b1921702ae118cb789120af6f1414b8857b588c65bc2bd7d21d2f5e4482bd8c08d00115e9e1e581b1004d18e62e385bf243113ee31c84fb108d5e9617382ce838b170c0e257a381220022bb6c20523dd52c61fa92a2a2970fd48a54009ae5e0022a2ec04508e60fb4470d4e903d252c2007c295019100264708009001e5e9cb46912e91c35e9c02d800928ba5ec4bda89072f4653b447084f72eda5e92bd1d7a72f6a241cbd8844728ba016c00483c32ee64924bdb97a325564acc951849709ee04943a4977b112e149abd1d7b700125e9cbb992492f6a241cbd8844728ba0f0c93884f70e925e8abdbd7a729da5ed60a08009001e5e9ca2e92711d0a5eceb7e90b8af63002493b57af8c665eb623496f0a9cf00c4a7357ab8142128abd4c59b09fe23babd3c0091e815e9622383c323f24acc95193772ef6219a470d2152656238495557a3a492016c035820b2b2249e2bd0c63329c64e3c9694009ae5e0022abdc35127160c32898c57321c7538c44e8e349aef4ddc2e382111aed38d627b849d023e148a004c00f001238d4871968d2f42545c21e83c30446160c898928b0d02117cabd57a1ad1a20bcbd0843d078657f4444888710d25b04bd1805b09fa57c494157a3adfa4222bd0c82f2a2e49f2871c82f21c55e76240979ba87a572a871d517087a4a04944887b111221a4b6096fd217938d671a90e2af335d7cafe5761919a120271ad761044620bc719882f007238d4bc65761ab5601ec01c95171c7238dcbc450e3807220bca76814102ba5da4bb0843d2f3215cc22e84811112221c43488812d825a9c259979b0be25bf4871579b887a5e6422e97610ae6120444488692d82221c44096a7096600e4a8b979b2e26525cbcb579b8072438c2048fc4af33545c9445761807201ecad58ea32f11553e38587070acd36ee03d95ab08f209fc17394dc9aef1d24bbb400987fe00222fac47307da241c2fa81612a9d00260048f3890ff1d2409285248447125c2c1843d078657f444488690446572c001853c90f7117443d468782ae4e6a31ac88b2bf9002631a9761001e545c01c94972596039407880ef2f361294bcc8051080e13040049515222635dc6dd8d6b09662942004c43d078621fcbce95fd1112221c43488730d0e5b043198ee31dbe14f40048a94af3b10f47cc8ee50b065d3eb2394e28c6b003cb7e9761001e545c21e86352e9e48069c6888b2bfa3d1231ad761001e545c01c843d25960394bce979900a2101c03592010072545c072979b01de525c02f95152f42519403b8427046218d49b095b32ca653d437b82a48c6b10a421e83c306e218d2bd0c039292e4f0c0cc979f0462594abcfc9cd054a1bcc29b5799801e545c96580e52f365d84bcc86cd0d721b2c8898d4b1af612a42ec849b0b7e2972bcec00f25960394a8b8039087a5e7402884072f3e48066bb8d4b240235aabcfd79d001e00e402884072a2e4b2c072979b01de525cbb0805f2a2a21fcbcf946500ee109c21497a326c2) (q (ReplayFast.packedGroup 6 0x36dc1e9886f10e215ac23e80670c320e9ca7ed249026643c43edc7430ca1186604297b91b6e5efca7e802d08920f4c438847d00ce21b444a886710e621bc3ed856b0c920efc93d86510e8242e408d9271225e54cc2b7859b24e65c9caf1871124ce18642758471007e5442a99c1a70346056c5fc92730e2215ec69754fd805a11241e9886f0ad64dfc93c48a1907e14b44318085005a112403197b92a6636dc1e9887108fa019c4508da5a4aa04846d294fd22aa596cbd993a8914320fc2968863005a112404297b92a6636dc1e9886f0ad622843285533810a49ec01684491b6e0f4c433887310de15acbdc80850ca21d041d392712baa03c42cd92732bc65064933506389ea14826dbc5c70b7e47b2431c86320392cc67ee811b1f8d22863a1924890c720fc296802d0892192480783d3271a222c437856b2f6214c42c790288ab303c42b781a68a63194c20a84808a5b14b42ac85312f711ec613f8281069914c62ac883f10c614b4100855908921a5483188a10a621ec43198b3110de219c436856b0ffe021493887410c9e16ec82f91111b6d2cc60169567010a50423d8c4490f6221b49bc808524e243bcb9287410b0a04d429447b1805a559c04297248a6314b4100855920c60e9c13c82371142583434a8649005a112429885bb0c520f4c437856b115202143d8863308da522432787a100ca2cc2831c21528e9415e20c85208a5b1a542ac852d005a02148f385c720f541563a1802d0892396c438847d00ce04cc80990a89cb7559c9bb97289b7300b42248057078618cc32a88cf271a5e0cac9452d8ab2021441f852d24f5191e01684492e1114b6224802d0ab2021434a852d0c8e492410b88a12f4618ccbac85bb20be01340728db90caa1d049384db99196233c3fe8db7ab5a49c2450d71b01e218a402a4647ac1a00b404286950c8e543c9384647a6565824986452dac1a00b42ac80850d2a192429683a7042e09e411b85310b7618a4bac805501e21ec2298c217074e09e40e996bb03b25c8c0d881af05360964163837d06ee51840d183530b3614c423d86468f634c34b92956710ce1fc443996012bc6050472d93328a5b5834224802d0ab2021434a92490e861ec4078948d00aa013424a86290026006482f956704ee21bcaea856b0b3614ac296865508f654ca3d8c449005a021492487430f6221bc438856b08fa019c099864b21dd1ec6224802d010a49243a183d32ace539c2dd97252efa36e46db863308da00dc32a97c311962344843887311425784af1955d099243a43d8859b07065d0a81fc0f100a9404e2e3977726ed18c63a18133288d15662ac883f2c1a1a54814901d089218c4a1e858f2e1a120422d905c8ff753d4a9246318892404a2acc0f1009a156410082131ffe005c07880550c52074a2acc0f1009a00ec01a801900260054b06802d08921fec2ac80c3092a559c433938d10e6222c34a86312cba15bc2cd88af0902415454a90628c6303040619509056a0b9c0d3819f0b3614ac296817b08f61cca2acc7fb2c1a03c402680630c92115c01a801900260054078883f005a40fc06180c12a32128c13f86bf09124e240d3819f0b4215640b28439291e18c4ae394770b8e400a81fc02d0892415cab39377092e402a3fdc0f1009a00d400c8013002a583402a802d08921a54314971b20be09dc81f95d5018615bc2cd852b0a5a125423d88af2ace10e49c68631111612043fd503faf8e49248209797207d5f1e01684492f8e559c82bc86710e221cc23e905700cd5f1e24b901ea0af048409c8fdf20ae4f3454a906caf8b04cc033571b842e586a3fdc83f20d611243fd886f0ad6195498fc7390e865c6a3fdc02d2ace1fec24a8299263e49247ee97c38e860484a235611a71a222cb865013a9ce3ef241fc83f0d3e5844809573387e259ccb9957c187e259ccbb357bf810a49d2bb3c3ff2e6558461f88051007e0214b9950138d3e20fc20183ff20c93f36a249360907f1a7c34b883f1f9a5ee480955efacba41bcb5e5013805a021431c907a9f9b20fc34b869f0c9200b422480570786403c1e9886f10ce4e342b5888b1f9a080410982152026402480186330a265bcc327900b0ade1ce4b2e853720df34acb8c4fcd805a192441f869f201e1a5caf7483f8d2e1a7c1d9802d08923f348378201042a09e40429249107e49d42df83d310ce21b43ff92712672039407895acabe31af42ec55ad805a112402b83c3217249e4a0881352a0618cc90280b524e6026ca92912ea6730134bd98054a0df00b4042906f0b7e41eebb39476a0df00b404283b3267218cca3b85bb20de492410b827903b220fc14c93272df643aa837c02d089202141d9950f264e167caea970921d53f367e68201042a407434f83b304f2408c2df8697005a112402b83c32c1621bc433938d0ad6222c80b883f203e144c813483f8766167caea96112cba5af43b580ef01ee068cacd971906a61c6c471837d0fb20f24245948f107e56ca821d6812a6d3f3634b869f005a3f3483290691fc716fcbac4fcd8d2e00b47e685bf2bdd3f3634b869f005a41ecbac85bb1fc65beca878fcd208603c414c82172b5a01327f1c69f076600b4224906f0b3e57547e697bf0266046c0d195f11fc64e340ad888b2bfa41d2bdfc69f076641bc2cf95d51f9a00b422480670fd2) (ReplayFast.packedGroup 6 0x23c8f9d0b1002e11248f980172306441e85895bf21ca005c01691070b8e5d648c65107a162439400b943b2122112401696c110e24e3423e888b00ce57f408d9171100e441aa1dd0b1002e375c6ea8039089200b4b7c96bf259645ac07280f52f2e55e446d916f22e215e425997812f75228610b88a0a4df005c0428fe8a1cb42c4324820121ca49bc9478017281f522c20492cb120e035407c968105260e8cb6985b30bb21bbc1ab528fadf2552a937d0e52162522c01c80170892101c8f9912314e1481613f828303a129c6224802d00ca023c933972721720f442bb8a7110ce44bc0058873152a5ba493951f38d3e56fc8c1918d231e448cb8690432125448ea4586292e354396109801722c6023c8f34e83a1063a0a858cea921070204047901ca0ab09241674ea9802e3a0e7f48085230539eeb2580788b6b16d421c4e47a6da1c64375853a8497092c8c648d5a8d65cac46a96929b8709fcbd248a185325c6cb2b802103624e540634631822a049c84340419cf610041f98e82802f18c445080170072530c02096fd1c8e3fc421390550d3e3aa4a45804d0cf6444c92a862527424d843238dc29d53010400b95bf1c8e3aa482ac201042a5c0413c4e47802e090c01c94c300821a7c7234ea9805a47ccbc7928e9c8f391472397889d3f5eb44434e91827204848a64e8989fa530271bc88b02c536e6483815d2e21010602088a1802e14b6a4592cb081203bcb8845158e86192a020c5150082005c6dc852d2b7e0ffc4504db9ae06545c27545158082005ca8b95bf2e065bf44578db92df61454877979721c914563a0802d0892015c1e186330c96511c46588cf108e4e3428a95669b73005c3cd95bf2a2e00e4a61879700821444b7e84a50b425c0c10082151c6e36e42c284971b831e0c68f4db9a4de5e5c93c487d8b8e5e1a020c0410c630fc4a45801689d70ffc1fa93068083005cadf8e9f0f36005c016844909d60f4cbac947710de4e3420a856b1116010482a816324f10106b19804089d713ac00b802d089216ec01c951729165c0c96596fd298622bc07297790c4a18c4a4997891b823a24754849b096615742c78e968c63005c27596fd259600e474f802d0c6621f46dc867b00ee49240ab86309b735de401c94c3048638c4bc4487d802e13ac01c8e9f10fa18cc00b802d08920f0c0b18889111e221ca15886911525eb4325956729221d0c11b867b00ee055c841487d89d63a7c00b887d002e00e4a61948b2a2e18948588ff100ee4e8420e842903323a44ac58db8a16300e4a61827304860764b9193610d62552243ec30f042e38da33dc3a7289d18c631897c3210d13ae00b95bf1d3e005c22495172e065bf4457867b10fa171c9bb886f271a15ac445905526ee4e34445886d112a219c44085c7005a1124809947702c610649869725096615ec275879d0a954156999858f0a6121f690e922b2162410c0b1467b802e545c457802d08920f0c31997590b8e481433d8163241e396c85490550af612cc433976b24925bc407283a7033d19ee3c1802d2eb2171c31980170072112402b83c31112223c443942b10d221f445497ad0c96559c279867b0e72125411b8ff100ee10740ab853b2245481690b90ad23735c34821d43d29cd010602092829d3f1a5400b8201042a1124b8192cb2dfa039471b857b1d3e49bc8dc90be9d3f18cc072857b1d3e491c8dc90b49d3f00e4a6183a70f6209e411b824329224d844548e31111e5c3271bc0392986545c9268e391c6e0e9cbc4824304f1058e2bf84808083166cac0943b02c613fc23b96db008212fc2b482472d213a7622494a1281e51e2748ce9f1d3a4d826d2c46b108d14b6234852c91435cccb06855987ea4c3205dc86d0ffe02ea00bc0170ab25f0241fc6f72a9115661ff960d2f1514b63a086330892015c1e1857509ea481420d88cb079a218a00bc83f005a11242ac8da5002e14b42df83d310de21c42b5847d00ce228404294fc914316fcaae8fd102664952296c0171b4a156429690232a22021430cc6472491005e30c8217074e14b441f8649002e0214a594017805a369400b85bf107e51dc80e8415114240a200bd5330c3214b441f864928ea085c1d38279048a092404290431d223a3c00b5511810a43aaa3ac6490d41369610a8da528ea369430c852d107e02141d382010c9252ce7188e2f04f21a8412282492086005e9b080170099410e0e981d104fe0a6caf89042a63f52cca714da5842a405c41f90291b4a407225cd52709720fba6d2c55908920804a9985bf005a0f4c437856b1f7a21b43ff83a71142105422e864f20421ce43a09719203e0a1c2cd8537092a01940d380e50175228601684490b7e0f4c9c6888b2e15156630c852d107e00b422480630ab25444bdf85bf07a60214438847d00ce4c7c6d2821711414c7e01684492f7e16fc1e9886f0ad6021498f8650aa23156441f802d08925444a9985bf07a621bc2b590292abb19443a19016aa6714b481155118ab21864296802d0892085c14c97190e72408c2df8f8baeee0f4a2acc2150ab251d4100861911430a640788f8b0099156610a9017005a11242968619204616fc1e9886f0ad608041d382992e321ce43278415203a00b422485bf07a64e3444585590901218e319864e8c3314b441f802d0892218c04288a12f72))))) (q (q (q (ReplayFast.packedGroup 6 0x87c34e84090b52424c47bc90708e611443b993390a7205d421982b9058218c49c196ce820f00e4b97948b277a091c34d928f2d8601e40a0940f0892017c20483c7287609d434e85a9289e13cc083850502ea0ae41508c1b212a23dc886544f88a210e432e8538a87709cc9de4e0f8936383a849d1852df6424aa07c449005a5c3c03387e9271a4614a719092a77b4ef49ddd72f00ae4eec8c54e37a306462471b9162a77b53a4a6a948aa777023c93b51d98d364a3a8eac48123b247526d4cda92df637ba8ead1cd02c6475283ec87108fa019c83e811b026644329cac03900ee065c13c437986f20c3299cc7732d6938de2249757271a463c71b9186a4df1d9c29c5161a2be46e48b048fb842618cc47d475f8ebe5a0a8f9d26d042647928ebc127025e439a8e9c6bb27754726214841d292a51bc29c516ba9a245aa050c49f0142030a8e1d3950d9212a28d4d56f021d469685e96fb2501468e24d849721ed46862c796dca2d7585c92851238b0a5b725a5cadf169618345a65117806e532a858c20f249d0696a71886d26f21ffc24e8e85013638d40a081a501691cfe85897bf0e7d441e1e983d10b761254b1c50e5a2fa083c8b15099810a020484c50b5ae3e4922858c69b1bd5002e0058a94a14356cc0f382cea0f742d410790a29d53405c1078ffe9bd73aa402b8deaa0ab015c93b4ea980ae409274dc0850102471272dd4ad018537e610f84f88ef31b9c3bc48c7918e042a6fbc7450a5137ae04292769bcf141c2b64ddfa30a37560919108958b4de4a1848a1a3a2048c88b485981e24ce23fad1850b12463a39fd02300ae1a6c81246318ee61144338454f8d7e128a27dc46d09fa05342a744f98ee658e202bc0570c62005c224802d09f213ecadf873f2492396c09680670fd24e341e985bf251e191c875473f811e13ec01c95bf09f218c400b8449005a1cfc2df8fe32c1646dc4378871271a10542b5847d1116092c328806709024e1439c91d30ade107421485388e7f13ec27c80570c62005c8d3928f0c8e427227dc4f900ae18c4224802d1d522284924812d00ce1fa49c683d30b7e020483243df80a254bc02a405780ae18c400b8449005a0f7c27d90552492085431cc0670fd24e34b9383d089f7023c00b863100ae13ec31c8647002e015c84945158a2a2334b864639811e112401690952d8221c49c6847d1116019cafe811b234a201c88644fb842a023c8be43df87be13ec04080170c62015c92482150c8e426227dc63100ae492410a86471f8d0f7e04784fb07be015c00b80850c8e3ee227dc631002e025a1efc631002e085404bc08f0c71015e3188449005a13e41ef84fb249204b403387e9271a0f44a088631012e0f7c39f802d089213e427d9249025a019c3f4938d07a616ecbbc87f50fda15ac3f295bf0d3e49e43189249259603d400b84490786015c31985152ef6195474d84f30e72551cabc841d0b5214e23fad6f924cd1d1ea7b87190dd2075239fc4fb01020f7c80e44fb802e460c1efc08f002e49bcadf918d012e49bcb5f84fb0e7e13e401697590b765de400b92cb01ea11241ef95fd1bb655e48c343df805a543c00b84490786015c444942b10d25dbc32583d109e61ce424a8ddb230a0f7caa3473f802e5be48c044fba59603d407296f9007256fc3188017089200b41e18ddf1bc246a48d088db2af218ccbcb841d234a468c2bc95fd0966221c2ae97ad092a13ec8864639810a3fb227cc631042a492404782150c62005c8be40978c6211240168639012e13e439f937710e211f40338127025a42d239fc6310c72025c39f92490c8e42a239fc08f09f3025c56295bf0c7218c400b8449005a13e49bb85c710e25d6423e91a92f8a428227cc0970c7218c400b91670c8e424204bcac5007256fc31c8631089200b41e196f92d7e4b2c07a8097011e492409680670fca1fa49c683d126ee12547088e0d241e236cabc9609083a485c90a84fb2f5d025e96580f52df256fc0378631002e1924224802d0786015c12d8dd5249247248b697bd1bd237b46f58de7236a18cc9bb957908ca5e1c04b886723861cfc3a387f510e65dec25984f907ba17a442c4dd5a59603d407296bf2b7e005c224802d1baa4ddc2e3938d2eb2222c6fc8df72af2475a6eac0172df256fc8de80390c62112401683c31baa375c8b3916b11b655e4b04841d22e25a1c8b785790966157424a84fa958b1a544508639158a41ec3188449005a4ddc438847d00ce04b4924507b8e1e2b1282ad3bd24912b164508639002e112456293770b8e21bc2b5952323912b16450801722d92286047926e848b091482a4639a9a218c632480170c72085c85886311142503a31cc02d0892005c87290b10c622b1483d863907a621c423e8067024e4a3c85c507bab7e396e8e28fe323912b1604791068c6342c4adf90e5089200b48f9943b0c6216ec1e9887108fa019c0938ac52eb243ba562d0b12246396a318d0b11cb6085c965943b23e600e487280172da653d4b8d80f901aa01e403b842904ea042c3188af3030a2b1272dc02d21ca42c4a1d8e5b2b7e41ea72dc5c7289e50ec8f990e5089200b472d544fa87647cc8588039002e112401696f92d7e4b2c90780e501ea383470888db2af2485c2be84b30aba125424b97bb2429396e854812700ce1fa49c68e5aa877) (ReplayFast.packedGroup 6 0x12bcb748ddf08e6101c02246c182d6587487286c11d12545c05b8f4124024dda744ce890d82545c0b580b71f263e947d59093aea25d5a744c0b70d3e424a743c0332f1d383e9bb938d11163a2478446c1816e00e48728e0f2dd21b02707d0e5016e383c7a080b71d0d439605b83ff1e81383e05b91051e263e3c7708e0f0afa4392882c16b016e441477297991dd14436b609763271a3c5c445966ea20b02dc90096c0a1cb11cc203956b008905ae34d852d02d53a1e9008e869a9f35446a782ce9ab735746ad82cea163026c08e96c109360a2ca6b50939e823b5c8dc8f4ca11b48146ab48f791ee3bfa83ec5c3290541561f98d6aa08735cc6b795549d5f35646ab95549c7f35746ad955482d71a6c947816a87af4e341eb416bae5e05aa71bd73107e610047c24dbf87e63cfa632c58b0ae63c5a611c43d088a3e32123c0f9009905ae0b5869b0436522c204824729d105ae11080b71b7e319411080b7007256fc71b8f071e6a3b547958c2300f205ac797858120865bca611c221016e3b54783847308ee3ca46118f2e9c6f319411080b7007238fc03c816b1c6e3a1c9c6888b1e123d04744d74d1e893a1e01983d12eae126c7734e37844202dca4584071c6d377e6ef8f1c9c1f383c7894e3f88ee11cc11080b71c6f3c247a08ed71e8a308c79f4ddb9e3a376c7694e0f9dc23dfc7c7857d2b81377e7758fa718463e226edd1b91e3d319611080b718ca36fe21e8f409b53117c22e8fa698cb02dc11086c098471644ae048f79dce15dc78c47f5acf201523f3cf67022e3c62360cef31e1215dc76b468798ca2ec43068c668c335d5c2e193708b6b046c8a04107825e5baa05bc1072dfa1864083948b2e5e015c2da80b70812241c0a0815722664a0474290bc816f1a1c10085b5020e1fd41d3861929165cbc02b840704f202dc12187e70d8200e4a6192cb240a4d823f3ce872f2e3a8a360d2812f2e47ca343d72f00ae16d430c91a48b6b041c3fa83a70c32522cadf85b504021ec434384092e2611ccb8a80f70a661a82343c7f5020e0e9c2da82010f62186401c94c32a2e522cb9780572b7e101c13c88af04861a1c05bc0b72d891a1e2248e3f217a4d840d3856f208612022dac1070fea0e9c30c80392986545ca45972f00ae1124adf868708125c4c239890729d25b9c0a0815d048616d493b93610a661b043f391031d124d2a3f3c45f11ed1a1e08387f5074e1864a8b948b2e5e015c224802d2b7e101c3f3868722064c849a594e7093615e425988710aba11f407280670a6618e408d86c08fcf1864b9790548d0f1f9c08386190072530cb9780570892055c3438077050a1a7c12197891b7e46e475747e7ab7e1864b978057089200b434f86c10fce2224611970d2209308e224802d02365c1a47bc057089200b40d385330ade1b043f3888909011f9e3f38067023642f23fac6190072041ca61972f00ae23dc96587f5040248149ca824314e338fcbc448f78c3245ac3fac6192e5e015c928864721791b068b0908c8c8342c48f6463982ae067a30cc10729161a6c20497130072017ca6183c729d2090c7e692ca8b6b1b343608c228a670ecc286c59f034d0e8e9e8812102724222083c1072775059eb5f9556820f041c0b38201277a522c123d1d90d3648149658247048600e4adf805f08125c4c239890701aa0b3c17481d92706198c32d83ef21265c8424684bc820f522c28683a3007211dc03c816b020e5cbc224808f2e910e8ea4583a30a1b5be4a6a43a3ae5e0e8cab4808f020d0e8e1d181670402041c9de948b2e5e00e4286840714e1143612382432b7e102447b869d0b510e8e0b38107011e42d20b3c50d0d36041ca45972f08125be40b3907d07451436286821f0d36041c9de82470486522cb9795bf08125be434e940f0745143634d810729165cbc20496f902cd0e8e0478449005a475c31c4167811e186485c4107a916041c0b3869b074611dc1009205259656fc6ed957908120ba40ec865b0cc65c821d1c167020e4ef4a4582010d3648149658247048600e4adf805f1bb610241e38473120e03540ba82cf05d207649c1865b0cc60fbc286843882cf041c8c190e504024ef4123824329165cbc01c95bf0d3a1a6c947816708ee01e40b583a30fea377c2d584a51c1e2d1a1d1c03908ee01e40b5928f2b7e017c3b984ff08a210241e384390c7e19042fe830d07de155c25b853309521ae437c96c907460d3a0b3d18321ca0804224802d02ce16a447b91850fea383c1e8886d271a01949bc888b0a46104c8ea4167a30646f471b4107a9165cbc01c81072596086c90285b523b21a6c6d4910d24de102423981672da60a4c176866106ad4436b8784a52219503e20485a911ed16d6083869b251e114410d92cb2916017c2da84772aee13fc849c40901f20f1c17484390cb607622dac69b25964ef4123948b00be10241e38473120e03540ba869d0a0a16a4a274107ae5e041c2da907d0d364a3c849526f894a2014886ce0f15ed41f601c847700f24ef4121948b2b7e017c22884ff0ee614e42ab869b08120f1c1f796cb087116d6083803908ee01e40b593bd0486522cb978449005a56fc02f869b251e503c83e845109fe0f4424a85350aae10241f783c70b6a17f284ac4ff08a216649374107a77a091c121948b2e5e56fc34d928f020e)) (q (ReplayFast.packedGroup 6 0x44b46e683c524ad05ae86b92e925ba05ac8a248a5874e00e4a6181572b9e18e2451c1450072530c2be864925964d8412182332729227e10991e29013085410992028afb002c34d9260816f02dc276457780163cf20a2c14509db002c92c4459838e3b740178f26838f00ac01490a682d70f146e6414580163cf405bc00b011e45fa022c1330516071c033400b807256fc05b8145001605ac7218045113d05ae6c1944b11b901160a2800b008a4b2c07a80ed2e5e00e49d496f9016e56fc46d957909da202422c841d2e3623747b58f951f123c747d388a31e05002e022948b2df210240a294c7028a0114b978039275205ac05b961d0aee35740054577836e35fc6b78d53211a5de42c8845f040216ec24088cd2a45002e0a28045259603d4b97803927525be405b95472af2116427688092e3615dc9248f7f1e263e3c77d857d001515de1e180b702d60114b7c8039275258747a486332e5e15dc79f8f451de63cec451c59100152026314948a8aef3c5c7778e9f2bf913b602281452a8e109c96580f501da00e402f954c828b01140a296fd2e5e202401c95bf25965afc07a85771c3a386c2764577914601140a296fd2e5e2024417816b007256fc02f85c7114a390c2bb48a58d9a1ae43658ea52892128c2f089149147011496580f501ca0514b7e972f101220bcb7c816b2b7e477499d8eab1d5a4d1c91793210b1610f4abc8033092e55449a548099012227e9478044901320240a2882f02d600e444f97690aee1ac435d86bf1c22375c70a84a30b16125c34f85ab0eea38843a08d1c913f20247d581448aef011496580f52d7e15dc0a24809808a05140b5803925965afc07a88091c32385c2764809808a4b2c07a80e5028a20bcb7c816b006620249858e931d2a471c9949579088a125c2c39551266120260198145105e05ac21e845f1c7a20246fa8ea30b16125cbce4809808a1b0696580f52d7e15de01c84eda952236a125c4b317da06fc64f4145ab7e02dc7a581452dfa01120a2c16b2c3a0114b9796f9016e0f0c96596bf01ca03d40a28f2b1ae635bc7c98f7f20863c4c01995790c664ddc20e84291f1e219c2be84b32f6a157477d8495092e3e34b4997bb2a69051602292cb01ea0394b5f816b2c3a5cbcb7c80b70786117c0a28f331ab2355c7948f071d5e18ccabc8591083a10a479784810966088c44594f91e5a224c77884ed013e1254063853b2f7629520a2c45f008a5afc0b5961d2e5e02dc01981451c7e11dc7074145808a4b2c07a80e52d7e05acb0e972f2df202dc01c8d7f1b023c6c7c3957911b616447d2841d0966157424a84971f3a5eec7b4800b11aa3c02005c4b3028a227c27e8117114622944048877001603fa022c24b298e4b2cb9786c1016e00e4adf8f95008a15dc78e80ef2e225bd22bbd72f0d8256fc05b8eeb006205ac7d880451f5a582c9c6888b088e00e4ba68fa72dd215dc7814045ab7e5cbc360816b016e3ec42238d831b0a092c9658039008a530c6ed9360849756fc125972f23e21b0653894c70496428c0b5824b0d82545c538882f2d1a352c8f388f723d5352e90d90af2452449c6ef922294e31b0453892cb01de5c4401c94c32a2e05ac05b961d2dea376c84f8e891a9a352c9b0509f9ae635bc9b04e89a3725d8c34f8fa89bb7522c01c8625292529c6360824b016e3b547959517016e3cbc0b58f3311ef111cbb146c1849605ac36088f7298e486c8b690a9088e29c42bb912094e3557c417971c91ef1b041258a711bb6531c851803911ee5ba48b18031087a3a24b05938d11161644b794e898aee449247bc45f11ed376e360824b298e05ac8f74a718496531c85194c70496117c21e96c123724e3444584810b221a7c8bc48f7887a5b049c6888b090257f42c891708d8302dc7a080b71dae00e405b816b2c3a1b0453882371bb63a24b7484772aee00c422f95bf11ee4b2cb0585bf01f221bc9c682f105da15ac454888b10c6522424086a10e721e042b787d89bb702dcadf845f2d824e3444584810b221a7c6ed4e8988be4432538c16b2c3a02dc01c938508ee29c47698ee52e9a221c440956d00724e1423b8ee51da61604a748edf00ee050422f84b30aa21a7c3c18eec94e300e40b5961d270a11dc22f80b722191b060b5961d016e00e47c98ee91e36117c2bb8f012dd24432125c16b2b7e1b041259517105e5964b46972f14e23a249bb886d26f2111c85f925325064a2c89a811f2bb93a2699d9103268e4d2c8af8ddf887a44c2538c6c104965a34b2c9517078629c4223937710ce3a1c3198211249a5eb48954a718d82092c01c94c302d657141218e3d14e1092e01c8e891bbe56fc93c909f26ee4e3444584471bbe00e4adf90e51fe2092c85f90bd2dd215dc89a50e5a13e4ddc9c6888b088e377cadf8477217b4634ba6928aa13f377c0b595bf2519377e01c8ddf1d130fc40284ddf8d823eac360816b1bbe10f4222882f2651377e744816b24ee1b040b5845f213e377caaf882f2d824e3444584812ea6462a6efcddf213f43fc84f84ef8b2213ba744ce890d823eae31b8e869d1305ac744843d24ed3a260b59277007205ac74496e91bbe42f2744c16b217a1b04b06816b2726114c944918b24da5bb4ae04ddfa26615dc8c546c1ab7e02dc3608f4a808b3c74775803901ce16442bb976b1e06) (q (ReplayFast.packedGroup 6 0x3fc271ac4451c694eee2209522a72b110432550e3888a438a43dc43f10f50e361ad838ca643166c99041b18ba606c285ec2ef21794e0e04f9560a0871b94821472586ce1c920b5c43d02d54dee2839540838f00b40e34d7f888635fa9b9c1652f51038e01d80e2a6e30ffcb60534b888a51e2944c0df2511036e06d95449bd337646f44e939c323a4a399c0610e654d1e219956480fb050c002c587092e111427b807d2ba6001444b512588c6449299cc14d09fa15e443c532189fe56a2455d39302b6142c20e88ab2b694b7e2a1924ca5a715c4b3652b5878a5dea947c165033d17de9d692508b734e4470e41b1836217dc2dc528d87e658ea944c55729b549be3a0874924a9069601881a4a4db0834bb6525381e2067a917c13526f65282914c0831f8547cea7b80c0a3e304e412151dd841258228ecc421083a5804af695e0a3af0f3c2df8ee6a3ab053443c51bd840a5bea8bcc68906fe1e4a68bd60f1e4d33ce16a908c899b45e42668cf309c6345a266c4cd099e33ea8d5c01500a12cce599826d15bd4696102820d2445463683692b701063e628bccd1319ea134c68d51719f0e094a8b0d16124c144ce24d84971dc533ae3cf8ce4994b1e743d18ce687af00b41eb4c91992233ac1928ca499230cb41998c90957b44cc55e43d787ae019a8b0c213041a47d28afd2611e9e081c7935135a26649842e08f26a26716fc2e18f32a2631114a695125896615c4b5295e52d4d0c0e2878302a21b4b54af151058ece544a881c63321ff112c96950e582b64e6a86ac0392da942fe005873e90f311ac25988792bc142f63e986270e2d427e06c83e32a8a17fc02581e5004d2a060ce82ed15014236146958f03f5410e16b80af0521373e313938082d31c042d681689b07360c10482052405360e948820f23e92456252809f293601842a78d832716523c48a80bf01da0b3c0d781d5004e1bd49f84915894a027c9c595191b9e128c24489148a9f1ac42a74dc78246371a60ec49b09324b1260dc12102663eda591cc1b183a2c8c58b831316312c8e192831916453fc621e97629f630a640eb40d781aa035c03c4fab9eca3b6c08f8ef6982742d40428ea89783304c5d782611781304e132826b182516e631f85b89e231c447b3486589fe531478888649f0f4e141be80788e4b1c9417c4f79891e036c0534f698dd61c62757cdd91ccd3a961b787369d2b38646ec80171d29386670c80851d4a363a756c3ff1c513aae21393849d4b002c70c80911c45386670c95cd1c793a264178e88850b09fc14293729d3f359c74ac0851b293a2635c86cd04fe0a1425180c69c871dcc29b4e3f8c7a1144acb4e1d80160022140c28104fe087470e4e2184b209e270ec3a70699103614082850819386615f82bd05660b046ad4e1189fe14ea6ecce110126376270bc66f0bc138467088d8f01123762708c00b1c45383e02e82829bbf0ffc6f54219843248126edc3ff07f239826e6c21b24093616228951e85070f1c1418285295d360e35c86cd09452cde59b831d164535fe226844925cd1b063608f268607027c181810e816f04c405b4d5382563dca47dc44711f509be2c1848080033f8c9bf800104de232a6a6c3f300ad352eb2f85dd03a534a608a91469847085c14c8c22993f10a429d4c23818e0084b2b4a718892308a48ac307021d14f621f853d111221ea05dc0bb07a1235e174979e915754c42b643d787ae1fa244fc4512671194ea2992b50ca51b061088f608aa30b8c0fb4145826e02de3a48528801715440a2800b291602dcbbc86290d8102de0a292cb01de5c4401c94c326c2376cb7a400b816e051400594c71e791b06902821b263915de3028408828b05142a8c00b1c5513b627e94eb297d05160a295bf0016498a0a2c00b1c520512206c15700f210a4088424d88ca1e0c2bd84b30aa105ae220843f25ed05160b586c102d65bf40a24243805659920b5c039113e530c0b5824d009905ae0b5800b216d05ae0b5889f09da090c206840f0882110c22f9517001600e47ba8f6f1ef211cc2bc88d70f061a747be424382d613b42bb800b048653a492b4243913e002c121890724ad090e01c94c304864d84a8b800b0282055c02a83f124ba44b4afe84fd101a52fa0b5c89f02d60f6420488aa91f7113c2208f70915700e4a619584913f05ac0a2889f2ad9203e40788aa8c6b0fec31a887787fa547231ac8770c6923de8f188db84263cf246ac5c10d0d22964dd81bf139d092e2e088fa82d700e40b5804d0496530c126d36104865712125c16b29160fc401c804d2c1a0884005805f049a0804036841d0876107c210845328c63fc4252961f046e090c17492610d3e16ac92c845f1146120444788a929121e0412585632c561b24247967484974964319857d24ba0fc4afe8889111e092c454949125c909360b58221001649840b596590499228e2c88583235d09360b5824d08ee3fc444fc27300d1093601c960d29160134b3c84ed0c66002c2be824d00164972126c82f08820fc42d184a52bfa222412591ab2586093496f424b8af20f142598a6b0d3e18a4316853d24164f5c259824b1a5115f606c84c082d7002c79e857d0016227c2be844f2b7e0514a8b9703115e18cc0058459114622940b588d521b643548428579078a0fe474f848091ab5c0ca8b800b24ba) (ReplayFast.packedGroup 6 0x2f425f4c68b0d412f467418bbd9e822bf678480891d712b665d883f114920be408189cd04fe0ebc384869d0f9a531c29b94d315fa2b646b28e5900ae49425d8c5bb05f209dc5bed05f00a12d5e5ab8b7d1da204947714b7d823a4fba5abc13307452a1e174827f054a1ac4500936094930be41ce85bb05d209dc0788a4894ef1e746004a6195ba184c5a04a49854a1ac46e18a01835e074a2fec2a50d6e029a2dbc5bb05f2007413b81d285f32734174827f2cf25b449d9969714b61ac417c8013003a109421a81770a7616dc23f8a0104ea0e740f680f28b6f273452d82f9084a10d429d82e92da205dc9d986b72d2e273423f8a01033a26743098615150e298452484c5294229da23fc95f0c2624da17cc2e927661ad43589679017a296cb4b96d10c0a040c13f8b571b860ebc1b9837506e2042423f820105f217f43488069031245ac89a8bea85f3080403485b705f2332c5b18d3d1a7e350418f879d24a90be65be860d17a22b8c5e18c05180e1c8c18f81e10cee0be25becccd1a8a300c5b28c871a861c8c18f867703be0be22dbcad924aa16dc304860715ce2f545be806501fa3bda2dbc5b70c26302c3ce8c0c8b6f2dac6048065037a3c9223fd679017a0dcc084839d06e20ba49d986b514b65a5cb688605139a11fc2ff85fd269a0f1c13b869100d206d4a0f83e70b6e319c5d88617188116de30291350b6e0204807447f873a181413b80690d0e11fc57e8bbd24a217048b38f25022a447a5ded63926ba16ac7b28f0d0b0e2eba57ecaff0c0e2bf25abc2e927661ac413f82c3291e59e417496d12d2e02f413f89cd0206296c9d986b10d6a2ef40f2827700d20b0c3598b5717d22fec23fcc0f0c0e184c23f4c0f98de2bfc1918c2e97f709dc5fd819d07664954924858f175f2ebc3098c5e97f709dc302962d0fae1a7429b92510b82459c9038f25025e524a5f4cad903124e2434e962c97af2dac3048ae695b32f5c190833715b2184c5964bd797ae0c7c574861316dd2f5e66a860917ad2d5e13a827716ae06740cb83b300ee1a1c5f48beb96560cdc18f8cce97d31a1c302925503121a443c98be91a8a350c3cf8d2e97d3304c7884b5784ee58b43eb869d0a6e002c5f28b5724a249240c488d52c0d2f968d4810896af1fbc595cb6716560c8457d41e583ca2d5a5dec02500322ef413a81ec977b009400c83c70c0a07a455785fa82070ba41b7810329a24eca5abc1eb283d2ade09882110e9250ea3bfc0891f21040e1b782e904fe0c1c35d948f0205143e3a48d4c88ff2b945d9833718150dae29b850f08fe183c3068b4118fe344467d8d09188a343c28e836b0cee1b7455b447f88fe1dfc686447f8c2e31b45b58d3308fe01940c78f128eff2cfc6838c430a3a063c0328f148a1f1dfc5ab8ae51766302c2878bfa96af182c5de8be515ba2fa45f58ba917c60dac33b851b0da62ade19b8ab68eff2ed45738c0f17fa143e19b8065031e3c32081d4d727920ba41b7830723a62d5c1da850f135a040c54c962d0efe07b413b869f0d2e597c0e954d785d20dbc5ab8275076953564a9894f09922582a0ac5432829534ea698d551aea04c46b254d3a9a639740968deea9a704bc09c8de0a82b37c46bc80811b3d2d5e0cb850fa9a60dbc28794151359143e214842f0842143a569c0651705150e569854316a615245b045438a8a150c5ab4ad3959a2b2c2a08ad2a9a70ba41b782a529a31acc18354c599fe3b62a61cf5501163b12a5fc0831f8152bea5794b3ac0a0244aff54af9e9e4a5c042902aa95b010c03b444f8896113c7b94aaf83da2abc2fc96f4a9430f8c25f54958e9204dc24e8b4ea9272be4580851915ed520e17482a50dee074a3bfc1af0efd20b6a9e96d08e4b213439242f986c6098411f82f9109e20b2a3cc4412e7d34061ec85e709660ff4300857d1a0151d60789662a8e3538c9c6946b911621eaa31c3ff24914b4622281a49a9b49246a68f610016021481e4d4da492353496880571e75514e78680891d794b461fd84012585353696392d11a9a3d9a8e1c62923850f5e2e383d6a6eb00b409c950c8393017c23c9374834b047c0d241c385de391a003c1c9000e070aa27c5c70b824bd2a25d5e3299a4dda8b3d1a70b82459a673c5b72361328e651831119cd51262ab9552a2e745cc2db91da8a53111424b96310a5150ee223937710fa21b420c947090fb00cc43e43e98d660fa2a07c0d52807156c0ba45b78b6e45d42e191b28b6f16fc2e0916887d31b0c2f040e1954e009c1f480e1098106d60f285b703691cce0df91ec8a1f26b4183809f0a1e1cca32ec75b0cba1db4a0153d182ae51929d1c0f1191b00fc203804e99130dcc1db44ed829a13b2631c09b0062046c9d1963c96db0fd4af143d784260f5a3a6c7230e9a2baeafc9420872b077413281fc87230dcc0cd817885570e541558390951f1eec8bc4a7d95d6183c5b64a6d94da0c641998331165d29b65368b17066e3232536c321063e2c824c3c333064232224bccb8718e2152462c497792ee2a3c536854912f125de4bb8a7d0a86261a62bc53f27ad2e0e9e88c571706152463153d1a7a22e042a08b8aa7a3150c2a28c5a86270c4c196832519194ef6097812721a517deb0c85f6a51b10f49464ca58f4a32921ebc44907ad4416228910480030fdc0004ff187fe)))) (q (q (ReplayFast.packedGroup 6 0x9c6138895e97a70c8457c4b738f462dca5decb5d16be2d6e3ce8b60950f24fc0ee893892ab497c85f8f46809301242388e8092a3025c9c982e107e207ac0788808929b2c9c59684db165120260058bbd101242fc8bf4809a1062ef2138c94d09b6255204bc80905d20a9435b80a70dee1bb435882e12cf2025c4e6827f009603e41ce8a8726c209c40e593a129425354013894d12be13244a848098206202405e8a9d032e002c17c480985d2202407c477f96b63a6c3bf4b8580163b2485f904e96b73fdc74d8f1890130ba415286f70206065c13b86c0873f3ea487e96fb25fd025e08182e904ee025c1cf9679054a302437b86c0873f025c08180bd153a5cac087819708420e7a04bc27700d2025a3f3ceff1ece04947cd409783d6025c3f3819d075e03c43f343af91ae0e8a04bc27705c2040c314869f207601a436083af101203c434f827700d2040c170862920761b041f881eb00162ef485f809716af04b4090910e96573b34469c0891e3920261748b5a8d832a7408494f52cf10ebe1d789e88d6b1ad43608dc71cb91b0609c81211ba11ad616582c71aea353c0928d648b6b107c2178534875f03c41d1cb57075e0e8c09a85b4875f2d5c7d5439f85d203e408182e904fe02f49c98c1329a60ebc6e1436b80c201745ab90d32282046c7b242e1873e0ba41b582a5017a040c9d981eb139a1ad417046418fa6237a170c277298e002c02882f920be2a7485e86c10d362ef417086410242234c096940885c3085417046c1a3123d1c04090228d6b0ba41b58b3a8c832f4c57a439f86d60ba415280f105d20dac9d994c70016025e924809728a50dae13b81eb0206273413f86b10d6e1bcc37686f70d6a2cac05e829f00d203c400583df00a20be41ba8c13007e0dacb15839f16950ebe54e810f032e0ebc17c436b86d620245e986c10d3619047bb4b2b84ee2caa35ac6f704ee1ad4595cb7d2cf11ad637b89cd0dda1bcc35a827703d6040c14f972b105e58e429b819d0fae58b41618b2b0fce1a54317960d0c052cae5c28bd30d820624404cb2b079a2eca360d26110121b025e9caf71797137c57f4bb395ee2c9c1908b4e97532af47bb4b8586d6062457a439f833a0f7c1cf85aa968b2d143ce8b4096b7235c0ce80f8967703c415247e796761f9c77f4b3b9676450c09691149677048408a91a6964b29f4964925094fb1d143a192f68fdf085493045b796722d0c28c8b3a8b634f842a841eb8c0a1c6c0f543af88525c5a1b5cb43164a0c8457a42f986e6317a0f5c2f9020627341748c03075e1bdc15294c70b6207ac1b5903b153a16dc5ad871114fa495407887ee96b714dc9ee86c30a0656c429a4b4b8ace150c9264a7d9696136c5ad860d15c116de37b82e9054a181407885af2c5a0b0c605436b875e1bdc302869d27960ebc37b85b1139a1f3429b87c107660e7c0f582f9298e0ba415280bd04ea040c005804b17ca4e844f481711b861c2caa7941483d716c417c94c7020609d413b8c03139a29f43c081eb0b6e1e6c1d987cd06d52cfe59f860b0c2e2b920f5c3af0c0a07aa53ec2f9075e531c08182771806181453e81eb8b5e01440f5803f0bfd29f653e87c10b6f16dc305861717662b946008bd28b6f2e145d485b7167f2b743068b3e975332b43068bca970b2ea43068c428b6f181418f925500ca3c422d8c2f9075e1bdc17482a5017a040c4e6827f0b6216da53eca7d170a32c46008c48970b182c30b8c0c94fb29f45a245b18fae0674b1682c30c0a00fc9e385b1097e1b14364848d27ba16ac29d86630bb116c61ba82c70fae18142d885d90cb6198424994610b5516c63eb86050d8616c42e9877717d22da620e84290c8b14ec2d5449389261cdc36745b78fae0674b16837520760ba437b82a5017a18144e680510b5616a427f8409078e11bc416856d084a10dc1f1853b0cc22fa21d7c10305f209d413b8c030b6e18144e6827f02ee417ca7a8c07053e074cbd394c7004a06bc6078b69075e06743eb903b0c8a01421d7c27718d60ebc26d8cb4875f1e8c1d784db16910ebe13b83af2076495403b8a9d063e30545c280fd00e63f921d7c3b3075e1f3429b94d298d731746608c0116b12da66688c6b18022da2607c70706ea370a604c2e9054a1ac413f903b075e06bca414c0785d20a94358827705f2074c0d78dc3073a03e20f4c3710e1207a46e14c038b6e0be4302810305d209dc60186f7054a02f46038a1b143a2f54a9e804b195e183c6078cd2980f0ba408182f90b6e09dc60186f7054a02f460389d3176a2754604953c98bf2f940b84c1386e60e7454e89e8981f16bc0f28c0ba9be1a442ec4c098c0a00f4025803f188a4f1c3078c6c980f0ba408182f90b6e09dc60186f7054a02f4a638c090096301a604cc0112c2257ca9e4c07a98e1814028803d007e4f1c6008c0596822b9c3078b6a9807333463394c716ca300618f80651e752fa613a8375073e2fa22dbc2770b6d2fee17480f897d72ec47f7808f20912ec6040940695b33c3c7b880891d7d29267c980891d9516de2dd82f929ea417c5d88a490b6e18144e682e904fe074cbd3802515b203e414f87d72c5a0dd481d864584ea1f5cb1685ab0b521024163946126f611bca7d856d0d42427c3224ad985f216ec0e981af14922b6481d962d06e216ec82f8077298e) (q (ReplayFast.packedGroup 6 0xbf468489a7029618bc477872314aa1c9426d8b5094ab1ea447488f912de4d6456f49a796922d9426d8b588297342417e8c13181e27340a588ef15962d6c5ae462f8daa1b845a643a189b62b7a0a5cd09139a040c60781eb0d6a0d641b98c1314aa0ba44ae82fd160a025c1d0862f01e24ecc11a83bb0da21a6429b894d11de2b744d38ac916a22d340a58ade95bb2b345ae8ae102962d824d3c519239e164499348ef96962d3a1d0cd09139a0bf429b8c130d6a0dcc0f58c0f012e0ba407c83a115b918be4e682c7039609c414f80f1007e0eec0e589cd0a6e0ba4aac837317a618bc2b388ef0d3208c2477d31b267a3e8c95e91dd25f518be1b982c7139a58ac2be86c9091a269c86a88ef053e180c025862f14c12f4e29f857d0a852c165858b0d09b62c443e994f685fb025c64f414b8e4609f437e81dd05c625bc474884d120a2104b55814b05f9257652a8c1303d6303c04b8103180a2c1464f89cd176614dc5e9895d0a3248e24aec2e91602136c5b786ed1e7248f44ae85f6960b040c0f58c1314aa025c6078c05160a098460981eb1a0d30164e68d091a1a2c0457b8b0315e22bfc391879d24aa1c9447c9359180934366888d0f193e3432688d23126aa4942687c699249d3436918925504c22c5458887a31619342617486ed0fa61c62683caed04ca2b5266ac62b0e3532be5968b6f06422bfa602c7d715f12c165828b1306422bb259ec6d70dba2dba563c2e303ba07ea52ac82f05d22b1c52a93910f9a1dea563cc130d6a0dcc0f58c0f012e273456383bb033a53dc56ecadd167a2d2e5b784db16bd2cf6a7b8b3d16c22c345ae879d248609945704b3d89b614645688b7119a61e7c2a290732db64d0256ecb4716162d3c5a8879f2486099456f4acb8f521e7c5b84ac7814a17f460986b506e60b1c0f5809704fe513465795c515ba24d44e68ac905d22cf45638b4b27665a5c53086b715a25834264962b15952cf626f84d915a21f545664add814a09fc35a82c7289a07acae289cd1826025cae68add16162c4c59e8c0519aa341c04481432271341e658849723213356043808b1962125c8d64c05980a335424b8d0719612b7660980a504fe1ad4163944d2b9a025c0f583730bfa4e4c034841f15b9341e049903099ab419c3a4906095bb0ba4aac95c5139a08b45a58d0715b93016828874920952f4e5948bd316bd2cfe59f8c04995f181417486b518260dcc0f580972b8a1c6c65796d12b9a33545878acf15c6341e132943499ab18148078cd30c262b5c0398ac299a72b440398b108c23334c30a861099a72d9430b8ae2995f1814657871b04fe1ad4163944d03d6571417489cd00ba304c1b98c0f012e040c034955903960a7c0258add0d82185c30a8b64995f09fc35a82c7289a2fea5a5c05d0096009c0e5806895bb2b7c5718add15ae2b0c1e6807322fe40ac0499048814b1ad41b98103014a10cc08640a58d6a0dcc08180a508420432530ca611696021c04591c4969741940498ff6967b49249188093195d29868cc903501124aba052c6b506e6040c0848015014a0142360ca61167902960f581030d6a0dcc08684290212005403f82e9153a0a9437b86ed014a59e428293f32b6a304c607809707e24d4436093910ce208045a580f88eff1dfc83a4b4b86e606741d08b4b0a8646341cf874516de2dcc5af4cad96ba2d643098ae08d83040c35a8373012e0ba454e82a50dee4e4c11886c09827025c6098c9f833a5d2a63fc41d193d304e35a83730206304c6568a9d18fe334c66a811702423c2266acef3025a4422669cf3b225604548be4cd18af25112667cccf0a3614746904ccf9a32147c698429f853e02f413f941f2f4e10bc218968f092533366678ccd235e045c8a34ccfa58a44fc08c919e999b04c4092910e98ff040c35a8373195a2a7404b8c13077607ac4e6882f27261074a4287cd18fe332c657812528263f4c045910a999706040c78b910a3e2e7263fccb10302063c5c78b9d064631fc9184cb1a32a47040458ff4995f48c4924808b1fd932b66098bfa990f530c7c64c6d91ae59e4ada89510bfa0e8c03681cb004e109c217856898271ad41b981eb012e040c07888d718264e4c20e8421290a0434621cc4318d631fc98c8c6d0116439a63fd04101164922636d319023a022c8a64c6ba462431c08e913a98873054621808b246204dc092908098874c647e0811f1fad30569248137024a421a609c8d7075e04240868015085253cc6068c13027204d4a5f923098273b5c09b8f3a981b3d0c6068083246204cc8634c0d9f9204cc8204c0ba462431c0998f5498133474603cd37099234b2601cbef0a3e2ffa4aad1590e2245724a8c41d084215a235ac2e9012e0ed46e186b1167507ae60780970206273417483712f220ed46e1819d032e1c2c358954f054a2a74128895103d61ad4ae680091cb239ac0928dca92a31f3429b480984a254e41294457832e0dcc0ba42e186e2079c6e1409785c2012c04b41eb8a8638e204bc09705c2300c4a8841f084a0fc40f589cd05d2507c4aa93b3298e06bc22b853708a21f343bb91d3073a202222bc3f108ad25564aa827700d125564a882e118062734379853707e207ac22bc9550d36115a2fec2e9017a17f217cc19705f1300e3eb82e1033a0fc40f585ab105e20225f4c77f1709) (ReplayFast.packedGroup 6 0xbf4b27942309f21904b1f82c302120b2c215833901f2102405e83c706d60be426cc05f2b664e121b5c42b06d60c7c54e8a61295e0ebc2cb84d90b7a319465645bd999e332c2e18f0689b33c4c77d84d91d85165e2668597011a020c7f94597a32640bc89c84d9999601f2266c08f012202147f543af9962079c7aa83a1811e4aaa17ec0972c7e0ba41a3834505860424165842b04fe1a6434683bd032e280469584f906d6523c028840701e20fc4a1b82a70d6e1accb158793063e0bf48c68bd31706019464342fda7ae0e54a4980a50a862b840de82fc872b300c604851f189a344c13580652be50dae0218078863f10ac4a896df0ad10bf6916922b244248348569649242d079e04680871d89078e04892e68297181c9814109833a1f5c1de41038206146c2664103899a147c60340a596ce2d2428c8b58812f0ba404b80a505860ed41d082e9012e029416183b505fa0ba404b80a505860ed40ce89cd0a6e040c18f81090296331c26d8cd68297052c1748097014a0b0c1db83b5032e0674081851f06d6331450e8a1b17aa0e541328c790f82079c0f1941f054a131435b8cbf18da4d421b5c14b05d2025c05282c3076a0674081836b09b62f3a1b5c51f05d2025c05282c3076e1e6c1da8197033a076c081836b09b62854509839504d609946158c772ab21f040f481e703c633046648cc3283e184c4be836d054a23a435b88b9120a31b4b2196ab07b215242618cbc872b0e5407d80f118d50dae26d8b8e82130c7c1748097014a0b0c1da819d139a14dc0a583b70f36065c084851f0dba0c8c391847711fe23e4476884d01e20a941b586f705f60ebc26d8b7b12fa2e621d7c09702960ba405282c3076a065c1db89830f820ebc5d180fb2b4d0bee1b282fa821309f418f82e9012e029416183b70f360ed40cb819d03b6042469b8bff151a2e7454586fd0dae0b8c1b284d903ca34d4306896f11d223c445c8841104a03446968597276606dc0fd45978d6e1bdc25f8d3107b2590a26cc2e305d259e415281b70dee34c4309897d11e220940fd4109863e0ba404b80a505860ed40cb810909b62e82084c14b063e03f408443afacf206bc2fe80270086310a084c09705d2029416183b501e2040c04b82e9014a0b0c1da8197033a273429b851b2cf204241d79391228e002462141098a36042408680150852108403c939318190e5689d8a9d021a302c2109392863f052c1748097014a0b0c1db879b076a065c0ce8103139a0e5468e8d2519722e5c5fa80fd09b20c7c62995591a4225f4474890512b21f0469344d98f361f046938959121e569a1cac2e9012e029416183b5033a273429b814b076e1e6c0cb8103072a2fbc68d8b9119661b4c1b280fd06461c8ca10923110a2215c13588ed120631344be84772ab2333a1cac14b05d2025c05282c3076e1e6c1da81970206273428e8395172a32dc1b280fd06461c8ca10914110ae2a7448182a50da211da1cac14b0a3a0ba404b80a505860edc3cd83b5032e06741658103139a09fc369839509b2184ca4780f1054a0dac35b86f715761f0463644d98da614743cd819712de23a44758905119211dc5c687c11976120e2a2836d2d5511de1918a2c872b2de45e6836501fa0c8c3918aeb1459052e1748097014a0b0c1db879b076a065c0ce8103139a052c308867d072a2c9c5648b47169a2b7c369896f11d224144ac87c116a10e561748097014a0b0c1da819d0cfa18440a583b7032e040c3e0879b139a253439c8b3d02fa1c8c23b8acd16ba2d84570836505c625bc47488f1120a20943c395a30ce62f4c4838255072a2c3223bc72304fa1ce459e89cd0a6e0ba428c84db15a22dc457386ff0a8a2564484890b121a232445e88ad26b21d2c2628597195e2d5426c95591682269c35a89510d8212fc241848d082e15a42de939308ee52ba360c3d907c659145b546b5a56e15f4045890720d919f630882e9012e029416183b5033a0edc4e687cd11dd18461748097014a0b0c1da82fd8dda2cea0a5c6050e36052c1748097014a0b0c1da8197033a273414f81e9295a0bf41d0c0f127e50bf6656853707ce0bf41d0414b85d2025c05282c3076a1bdc59d40a58296181438d80a483d7256c0bb8026830f25244a58026814b25740a58c130d6a0dcc16381eb012e273413f8c9f0a6e02943088cad0d82012c03b83e705fa2b5c5748ac315be1ea428c8073030e41cca268ff485fb184c5b38b0f159e2d2428c807305f90f9e5a68b6f1622334c573851905fb0994818429f853e2f5c5b2429f853e2b8c3038ae4853f18343098b62814b02944ae89cd029618142fe8c130d6a0b1c607810305d20bf41f3867d00960ba437b82a52da207344e6829e8cfb257c40d89368927109cb3f43e78dee09fc9e385af29be0f1c1f383e30cfa20b421a849285fb0ba437b82a5012e052c3028c13167e4f2ca6f868f05f9257604b93f30f9a0bf20a5c14b0f9a257252ac03900ed257604b814b05fa4fca317c19d0f9e0eea17ec0f10775052e6098c0f02062734174895d2ab20bf468489a70c5e052c52a8b4d165a2dbc5b88b5d0a322b2c39288f9145929564e68103181e1ad41b98c1305d22574aac82fd1a12269c31781eb06b22c1452a8b2916be2d843ce8adc94ab27346098d0902060bf44a689cd181e304c174895d2ab2))) (q (ReplayFast.packedGroup 6 0x412a2c9c097068a01a417e8f4286d7079c35a82fd01c2025c1a2834705d21ac41b5868700d223547d08f551f3a0e9c32680f91e2a0a642c98f2d037a2ffa46ac2fd01c2025c1749239074e03e414c88bda3d21ade10992808d0f1ad40f386b106d60bf491c8097068a0bf435a81e70d620dac1d3800b00d21364174809701c20bf435a81e70d620dac1d3839701f202f419c800b17ca0fc46f5868725f24b9c2c78b588d0f37ac34346b185fa0e560ce85aa86d70fc40708097068a0ce41a382e906d603e405e829900d20e7c555800b05f202940de83951e9a3c1c79987410b1a332c5af4395801637ac8b180812009029666780a486d7025c1a28069012e0e9c0708aab07320e9c1a28a011c4a370a0f4d49303d223bc63041e98a3e147462641e7812e079c1cc8197033a096c35a82fd068a0ce41a3830f009601a40f48a011012303c03b890b04c209ac1b58b7706ca2eea0f4c097068a079c03480f100960e640cb819d0d6a0bf40708339068e0ba415386b10d6e1acc4a481e9072a1b8428cc26b073f0e7c486851d0a322b7a1cfcbf517fe146c574439581e2012c12d83f112962354a4980a7021a56d421493510e5e2e0c1f7839f072a22f4477494b84b6252c7b98009190d252e12d80830122418400492e6929301dc4a5890b060a56d405388d517820d644a687a9129125365da8265182d252e370826104d62f0456b851d178d242e4858bc106b222f44a4cbb704ca306245ec7a90f3e31c21acd07301063e820f3c25b0d6a0bf404b834506720d1c18782e9077a012c1ac837306ea0dc4034807706d6079a370d1a511790dae130826b17922efc5bb8ad7178e2f0c5dd8bc50dc21e74326836a83cf079c2d5890ba926242c5e041e783ce3c540418ff48d6b0bf4070809705d20eac07c80bd00961f5c35a48bd9f3a081c79646b5868a01a414e829907360ea41d58339068e09fc35a88bd121e0f9ca4988d512c604bc09183af2216550c18194f0921f25244878f2092933c2c2c38aab2926313428f8c60921f235413582071e36161c486cc0315c12356a49896311aa242e28e88ef8a36314a46acbc1139656ca45ec06907421d367aa8f1501263e321d0c3a1232a02448e046b58e9a1ad420388bd1bde39440468d74917b1b5c4568ded1bc65e5c6f248ad811a023c727474d8e120a7c3a68ccf115a17047008dd7011a3562456cd81025e37d23a6c7091ca235d47518e15040a235221bc4372ccd13e621a842f004d0bf617e87d705fa067427c874c914706745fd474d85fa067404b833905d21d34aa180f88e9b025c1a382fd033a094c29d841f063e31fc174874d0b3203e405e817128b6228c416c039105a01fa451c09705fa06741a294b717a11dfe39f8bea82e30dcc3bf8170905b0dc4ad947879e56022475b474d85fa06743a6439186e60e443bfc00b07791d363eb85a88d6b39546f9808d1af9190671b8f768b7b46c409390dc89f313fc2d443e7a4da2aaa1d7c3cb04fe370ca4781b3004d0c7e21284350a750bf604b83470a6e34ac1a28a01012e0d1c29b80bf04fe0bf41cc959b26c10bf604b834704a614da070c27f012e0d1c1a282fd181e16f407087d704a613e42d5425385d202fc07c41b5853203e2070c0972c7e09fc1748347068a0bf460785bd04a60dcc1b8839b072e190405f829909f253dc2159485063e4f5ca5780e1075e58342be83952b85038618f93d70856521435a85970d4e298431e8cad17821a2c1f381b5099a01940708b8325591906174809705fa09fc1a38345181e16f407c4253ac7e303c1a383452dc210ac19c8dc328ae19040bc800b00720ef49c2868f04a51906385810d0c821b5c3a685431ca637c40498e8c8e9b1c2c0328b831ba604546f846d79aaa35840498d728c831c2c34d800b0c82150c5c180651aaa35240448d728c831c143848d791ba61dfc6f88115053d16f6215819d074e065c1cc93612c7e519418f85bd1af2394c0418d9e8b7b1c2c2a18b8300ca366c6b042fd812e0d14500809705fa58fc34d83a705860b2c174827f0016523c02883f117d20bf40058097068a34ac27c8339068e58fc34d8641074e0ea4b7086b50b2e1b5c05e81e52a860be42d585bd053d1a1e69491ae8b7b0f9c0328687175e063cb7585c3114646b21f3c3e70b7a136236bc2e905fa025c1d380f889b33c547c680891d890f9e7b98ccb1e1d010e02184d886d703f43a642fd812e0d1417e8a011a550bf604b8347068a0bf4320963f05d20b0c084833901ca0a1c27c836b00f61a3c31e83bd0ce2065c0788421021a52bc1f386d70f0e206c24d84972111206e68d8c5117e63494032826b0a3a3d523c3c9550f0e04d478287111dfd1e1e847871121151b5e36b881b12a91b5e5738b6f15fe2d345ae826b0a3244ea1f3c68f0dae1e1c5ae93d707ce1a2418f47878dae52bc3c3881ba926125c5a38b4f15be1ea413592428f0f1b5c3a58031013602cc3ff886d26e24cb438893268daf1b5c3a5811b190d1d2e77190e70122431a36bc123023e5312360c6c10246047c77646c19f42046c87d46b5884a10dc33844d985860b2c26c467da39a3e6408a915686d7025c16182e9059609fc17e964f06d618461ef80f886d70b0c17482cb04fe523c1b543a1811a0e822cbc41f086219c21b5c097068a28041f882e9068e) (q (ReplayFast.packedGroup 6 0xc7c1de92430d0e18a43888a60863f025c174819d01f20a6405e87d704a601dc37b8339068e0e5c314890916d216a42d5831f09fe0eba1c8c261033a0e4492183970c2259640058dfb1b1202046d34477833a09fc174870706ea18443eb819d04a601dc04b834705d2154a1c8c391169e137c5a14391968a1e7426f8b5083cb025c1a281e515aa24ec1a38b01033a094c57b83a115fe1f5c03b86f706720ba448482e115da09941c8839717962bd431485a90b5603e45b484ff017a0a641d7d45b075e177a22bd06b1d9e023c7fe4391a846490c3ce8b0285c30dc413a83bc83cb1f5c04b833905d207944848097068e0d1419c8c31171203f40c08097068e0d145c489d913ae1f5c0ce825306720ba407c8b69017a2a746e2882d05c23f4c0398c1883cb1f5c0ce82530742025c1a28339068e0ba413f81e513a627541c88c590e162a045b480bd05c2305c617804302e22e1ca42880287230e8404b834505d21f5c19c8c2f0e460e441878909095e31c41b38979170e03f417d80d110aa20540c081508723067418787c3115a508c62c8b8704ea034407e836505f6215c60b41e58722025c1a2833908ae2e9c0f28c330f8622f20f2c09706720d144de89bf0dba067403b830f05d21e7439095a511fe23b426f896f184a183407c84c9185a30a40f283e30c41115e1c886dd0a3e1f5c04b834506720c3c174872308ee23545dc879d0d6a569447c884d120a115a46ac19d061e1f0c4569423175a2dd413a80d101fa0d9417d8ba510af21540c08073102a053a23bc72304fa1bf436e851f0fae06741298077012e0d141a3830f05d20b8c46a836505f6214442b890308ee1d443ce864909be23bc60787c303b6210c0688553187923be0ce8077012e0d141748c4901f20a64b3448d58fae025c1a28339061e0ba447788d5121306740b885ab2e5603e246ac8d5171523be3eb8097068a0ba43e188ad09922e022a9c5ab01f20a642d485530a76198cb3448d58e4606743ce95a511f22414b4e853f0b510e463eb819d04a60e8404b834506720c3c1748bab18a2309c171872311aa31543ce83910a2223bc17d95a716fe046409183731e3e59641de48ef909e2424b4e853f0b4923560ce8253012e0ce41a28c2704fa0e8462886fd0fae0c3c1748c0f0f8622b40ed8c4b16fe0d9417d80d12e710e460ce8253012e0ce41a28c270e460e8462886d30fae0c3c174847711f2213417d80f916fe02f41c88171262e0be245ec4c918511ad65d386b516e922b60ce855b072120160ef81fc88af569cb4e80fb0a7e115a3eac14114a90e8603b8cd507411e1e7a19239040a47a23a6c6bf27ea046477c83ff1df51afe0978dd48b6f14fc2db8b828d6f22f47a145b786ea0c12170c37105c256ca28cc6b71e1e354c76e44e3900a146477e8ee302263c5217ecef91ee6047c76e41e3ab0209520a1cf5f0e823d6a03bc097068a01dc6958a01017e1be417e81e30286370a253c8ad1bba02446f641e3812e01dc05f82e9073203e20a1c6bf094d03863a685b6814b108420e837306ea15b203bc07709c6025c14c81e301c20d1413f80690faa02940a188d51c3a29242e3878691ab3dc40498f4f072e0f7a3eac8d509c6025c1a280690532078c07087d50149235607884e28fab3c6c78785c71e0d050e6c08d590b8e35a2052c097068e1f54052819d09c60d140348077017a078c19c948b05f22a740a18f0f1dde125c5a48b9301fa32d20a1c8d5092e3be475f811902862b3a46acb4903022e4a3eac4e3012e078c17e80e1068a01a47b980f10fa9010e54e954305f251b4214842f00851f5670e84d889c70ba427180f88a3314649e98ed28a3304ac08c8ed089c714640f1807701c2025c1a28347033a0e9c27180690fa9228608f8ef48fab07a45be86e19556081c79044e3812e0e9c28c81e305fa138c7a197730dc1138e04b83ab033a078c03b82fd068a01a47b994f72266138c61d451983c60bf40708097068a0d1c5fd819d0a3207a40348f9c8a330e9c1a2834700d214623a6c74d0a3e146c685474d99fa147467a45199f3a14647ad46e1a472081c8f446b78d6e436409391ae8d6f04bc09a9096820f04bc083821311411a1e1b9837114a9078e0f1819d05fa1f5c2d541e3812e0d1435b868700ee078c6208c4f09be319a0f1c097068a1adc343807703c630fc61d84db1889078e04b8345068e1adc0f4868705fa138c1e681e3074e46bc04792e683c70bf40f144e3989a138c62841e383c64a6235bc68700ee038404b83470d6e029403285b70dc20f3403285b7014a49843268b5f09c62dba370cb4709c62d3235bc07705fa038435b806305fa038404b83450e9a2df437091fa8e9b0bf404b8345074e002c5be916f0102402a35ac72305f657e423b46b183d22be45808b030f3e4d02343c07707431bb4382809705d209fc38c83ab0736184203bc2fd01c2025c1a2834705d201dc38286ed0e320eac1d4839b0faa03e405e8299009601a434383e703d20e82343c069121e1d322c9c00915810e568cc92af011e3d621b5d1ff1b6e47d20f3c5c1253901de1b586b505fa025c1a2834700ee0e540f4407783ce1ad417e80e10b261a1c728804b05d201dc9558085206236ec3524077877a46541b98371010201dc818468787e2164c17e80e1012e0e9c0058deb1762) (ReplayFast.packedGroup 6 0x5cb0683ae808300040da8e191bb210340208e9f002e415474340418002103402082199d2a359a020c1b51c3218cc32484411bb2103400b8d6b1aae0ebc1f99205042e1a7c6b185151b0d00066ec840d1c3211040da8e0f05020864000869f1bb601047438e1f0a2a380a020ce1908820e4428a8e788003383c4178e190c663a2400091ed1d4239c46de84250371000670c95f52776232c4678873271a00042c68e6100824ddc704458d806e41120dac1b51c8115f65ec8c110f421eac3d68d38884b57d421245438f3a28f227cc1df2119129e3698ac70f3a11de41488f312dd00066ca80011b2d10de334879d147110360da8e2308ee38bc70c86490d4610dc756840d1c32129c27c80312eb216ecbbc44f99c32129c743808b1b19129e0458d94881b117c70c86490882376400480392a2e39b42068dc92bfa15e402d84fd110e4ad44408e61080e59ea245ce0f1bb511de7178daf050a376221bce770012022c6d1442d8a3a1d3a212c5c71ce10be66db95f51ce106d61d081b503cb3a4c0f282f91abe10946cc8d6f010237a400b8e66884b0afc15e82b305823a546ad43af9af61b2c35c8d670bb210048db80332ef2355a17cc00b05f107966a381e501220d621d0c649063f386471741b5836a1b2c35c82bf057a0acc70785ff063e192411084550d1e58fc9c88e1900da1c5c1db92491c1a393474c8e8f0cca0e140f88bdf17b6181c5ee431f9d260c7c0da83a087532fc41368cde874338bc04583a11c3a38a21d0c82f0d961ae43668da11b3a17647448d951b1612ac2df849d263a2fc40f88d8c86b33874733431f836a0c7c1ac882f1d2638cc10c8e0f089638bc71d8e451bfa38b422d83fb0e8216242e0979487233abc1408e5686b30c7c0da86a8863f1a5c71142f99c3a39220dac695036a0be401c976885f3388c6c7808b1c5d07a61fc8480836b1a3434a8e2f03d2357c70e81b483d3357c0f2ce1d1acd06d60488e48828715841c080df060a1b14261409786d2033442040778b1216348d6404383ca01dc04b834705d209fc021839901e24ee40a18537036a566ca4741b58a6e1bdc25483c90a02122c29c84252a79050e02180f1094a09fc17480970672010c0cb839901e201dc9dc81cd074207941d383ab068a01a40da831f068e0d6417c924302863d5486381e90722163c95541e9823644ecada810d0e5e2b4c95b4143a48607a42c2839100ca3b6424c881b1a3a1c440a185d51eb10e465a38b5309922d721acc27f05d2025c19c8043032e0e640788077277207341d081e5074e0eac1a28069036a2fb418fc70b2d1e523c0138aa72b6a3de217cc07705d2010c07893b9012e0d1403483ab074e07941a3827f04d607a418f8d7505f2321a18fc097068a07941a38043075609ac0f482e900ee03c49dc83a704fe020c0488e8b20c20be6a8a83ae836b0d1ca1984a504e226744b1805f04d64f541ac4043812e0ba40da8042820f129c36b40bda466083479e4043863e025c021839b075207941d080770dee0d1419c834705d209fc9dc8d2b017a584c21b8477072200f40258039007e523c60782f917ca1c2c35e954f0bbe1a64083842c88ef09c44b18787138a272426d89d2886f0f2c2ef86990bc10e461748077277202f401383910b661bdc2ef442d8f0e2e0c8c6439180ee0ba49dc80bd0722009a1f6c0891d750e463149366820f1c2c0f480e10722041c1f685431d4d0fb6109820d1c010e466b983f91ad90c7e04b834500d1010e1748097036a010a130c31f15aa098456b431f84ca09ac57642538792107c29c84aa82e3002c34383bc8207040c76990991f71040e0818eb101123b82081d099011e3f1a021c0770dee094c2ef809706720d1403b82e905c2094c9dc8391017a34ac0f283a1068e09fc35e86c907961b0c2d785b3008605c418f8375072e0fb4025803f2c56159c0818b3f17a64a1a081c537085a040c3c343ed812e0d1c0f285370742009c1388963285a4d444bb867c863f09fc6e1948f03d9094e03b862926ce0ba404b834504a60ef434382e9012e0d140f28253077a0dcca11831f12a201b45e8431f84fe0ba404b833900ee4ee405e8347068a0794695862904a60ef4163804306e6508c30f85370dee0c7c1f6803f00d215f421b81e9170619f221bc629068e14dc3c3874d01c110b629b81e90b6e19f21f6c4f9086e1cdc9f88027085a01744b183ed0f0e19f42be85b6863f34ac18f43df8e6e4fc218fc53700d258345e986b10f0e0e7c135923a84a7002c0348bd083cb1f5c0ce825300ee025c1a38477033a0ba407c83df033a1f5c18f81e5012e0d1419c829900d21694308850b2a850f7e174819d0fae094c03b86f7012e0ce41a3827f11460a64b958c7f033a05c431084ff0a76516cb3485e1077e0f7c364960d097e0292310c19d0b51184635b86bf27d5154ea6c85e088ef16ac2d486631c210ebe35385d50d490e46b1f83be863f1f5c0ce82e905c207943eb819d0742025c1a382e907222c4c5888ad708ee2c2418f83bd04d60dd41d7924288ef06741298b0b0742137c58843af8f3a2c521c8c1e50fae06741d0809706720d1c18782e904c20e445b78b2d15ce0d8c9d581dd10a620c411e806f19a60dcc17c83bd002a0c7c028439183ca09fc1748097068e01dc1d0819d04a61f5c13084770722)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49ea416c28b2c05122641692430912463c044800b20512bae38482c705961c1c128868a95d3022c7f4482d8912024c8c745c58baa20b2244d26515ca2bac921869b15da1814575924324f62ba4577873f00323ecc57a8201292e01340788eed0062126c24497590d2a3ed2244c025079216ec2e385c51e6e07543a388e314c6267c171848895eb2bd43028aeb248649ec5748aef0e7e3ecc01283c90032074c0268f3701e2171c77689cf1352126c0dd8a5d14062bde37c84a895eb0064314805095df2bac005924295d7107c5758aef27263e5a577caeb083e2bbc9c98f7c95df107c9c98aef15d600649d48eec95df2bac5768ff11f52545c0458ece95db107c9c94aeb878e0244978930f07ea02449788019084e020c83593d100f256048aa8141266a13f4b7e94c121e12ba61e383ff07f24b92573c08320d52036406887a95cb0f1c00c96f48f0f04743c34ae394ae2b745314787888a00c43c34adf80325a1256ec3c9078e139c26789252c562942473c8e72ab6578a56bc4c909c2249a569c3c9004603c4b304ad18a82259a567c01927512b3624b894e958f251c5068323147123eeb0e88fb24c12b0e0e5802695770ae4a0b44d99f1a3c5426c809300163d52555d10d2bf92a7659b831106522cba545d1ed042608447b342438266090a540c0610a0a3612524c59b2ba928b60ad95b494370324bd580c092f317547a3416388ba058a46ac8d5280a436230ac445259904a64bc8615025a04c40948ee294271114aeb934a93af1f242ed49d38a1259424e2c49b21cd26f63709052937349541049242934f177c10d85d88cf33ca41fc8f2a88cb119433c47b38e4e1b9c3d98776914323544508f54885b1b4c390842c933b1f14adc46ad837a193436d861312fa23c447588b51192172c35689b892f35c3c30a8ed3026e3c524bbd1950b06464a3dac9f10f5627ba371d73d0042526a12bc7b504ad1aae02a936705d2074230ac615277a1aac7b24615ae1e3c32244d78503fd0abe24484a281b3036406a856c85230b5c37181bf0c2a0a441ee883d055e258e3ef80e892bf50a4155495d88be51e24acc6e30519255636a871292a3099c1ae839291070b9c1a283b48bdb1ba485e45cf85b616b40ef81bf0dc60a3441a883b117222d441288e50bda173c2e581f70e9e18cc232844704d252244418654827b5acc09e881110a9253633f8ab4929742240938efc827f04f4093813e82a303f40a844f9837e13e248ec0b1015a24724a4c939128206fc4ad4113a7fe049c0898f0e921f1b8c486c1bf2119044e0898ef892170b9c1a283b681d703ac02149098c521022355c12b02623b6a2e8d2f7289e482a2e6c5cd0d561742370c23b24c50f9e37083e71e9117de68885f704163ce2442c31d15dd1b861f386e090af221442b48ff8ed20a64112965491f316fc2018f8a91e7167cb4f41278236049c89748a780ca31c2093c8d5024e046c884813311de002c0428fd700163f6445396c71fe23f82477c11b012244a246ac13502364534048913b001602147ef48d187ea539a465c1f120f922f62e08650915b34e469d87ab19d1229e6ef8fd891471b143598735297119b615c82b502f10a3e058828e8cbf197c3368438910b221461b879d186922163d287a118dd215e6398c390f5631c2429c7c30452165a418c01900a120b63e182250b2d206e1128fb08ec31bc425147558eaa1d849f84803886210bc39b8a3d27e21e743768a348a87089cb4b95310a8628d23e1c75d0ede4fc2327c86d26f221bc2b581370e92149c20c864e8f631bcc1524787813613dc24e94e310ce21b49af87ff26f2517a394c72928dd157e2af96348efb078433b85ea82a30d94a108151102a21523a7c1dd04c607da234c4f508d2106a3a6c30d06a11cce27f969e8e5f10048db46f781ce13c236ec77b24de348236bc20724611b3639182fa8d9750747f546c981163fe2363c40329cd1b0e3618b710f4e2d72361c7a50f5e2d82219c4332a42542a35fcf8702e91ae62c186b7887e4c4424046b588b612cc2bc854c8d63562446846878e92404a32cc65901f1194e31983fd0ca519f6a7f886e8ceb02448bd462180121332308c0591b4917be1b787cf067a0ee22edc2ef0e2d16de1ba872e86fb0df42f745b38dbe0ca414645af83a65a5a2d2c6eb293d152e3dc8347076d122e13f8043068a0b24166967901e649aa212c6ed2d31103632c804287bb1b8c0df962f03f50ebe20c840f0ae2125c29043a189661064207841507f215e41d088a70a9619d4afe92d507b90e861fc840f111a57f21c8c46108be3b3217cc52f09450afe319846d11090a061f99470843313d443c41b5833601e2000c3a1036a388c10c8001041a38f210cc2bf057a0acc1608d5b0c6e00020dac3a1036a000410c81e51c5e018c35c86cb0bb63a4c10086c70d9a376414094b705f20e4474484ab0efa0ebc1088e26875f380c6d58e130e92127469042199c5e3a4c00082011bb210342208dd90d3e1a540da8001040208641c884251d120ebca5b82111c26386c70f8dab09165922212cd570422358a206c3a70f610ebe6ec82811d12397c92a8db1091646e21c8ce051ace08441c842198426005c70241b5800208049024001881a002c00040418c121cca000ce2f000206d470c86330c92376420680410432) (ReplayFast.packedGroup 6 0x1224218842f083e008c33882ad27e21bac376822707760cec114810f0386031c2d5807709c6255a113c16905de031401280010e0a0ab49f887470dda17b43468b27086e5e4430b86e113d6089c4ee4437804605a42f68431083e19c419d842f021e08a40008705055a4fc437686eb038624b41cc830f05de03144de85db0032109ca5980792b0253740cd93d703b62a3445a89fe855b05a42f68431083e19c4177868d137a2c9c2178019055a0cec1148737284657acac094b2855b0bbc218842f0f7a3a941db4169818a183c0b48a3505c61bf424485cd086e17fc2ed8b270c9219a4332868d147228bc48087a90da625c451588030a8645e4b588a310e6215540ef85ad141a289c2e4827d0559200e00c8427167627820b4c5ff02d21734187860f018a176c3248489078e1c1400086690cca18b43118a39145e288c51881df0b5a22d436d85c913ee22c419f88031172213450689472c8a1b341ed89710286289a45ac2d50dbe24322e6c9bd0c1e031413589c282d326f43078169138617fc0e792450406478a0e7c025294505a65938169039e08aa156c365116a034442241cf8c1e26f406281cf04ca27820e7c5430c1e0ab40e78a2f018a176c0db86490b9a28c445b882929ee28d417195bc8a870f2c1e3868526a50ab601282ad0cca0752156c169164e08aa113c1bf23c505a630780c5044e05a44fb42278cca28bc3348a39044e06fc9018335128d05a630786691472199451786db044e03142ed8489078e5a5c2a18a35086e28343d4827d0e4628ac15683810ab624040a1959d0ce61a345138a3102d24b8425a92fa855b2834217802312e20444563894703ff03f489f41f983fe0ab40fc48a5914a06ec0de8a02955f0fe494a460f8c1e26f65939232932b0dec9f64779937a2aa43d78a8c8c1f09b406244d589aa19a44ea44d58f4a2abc4ed4325899229ba062c4d5064a1b9c382860f0862107c1e583c9003e109c011936d29ee509c15989190f864c8c4c98779094626544cf80c5062202bc868432589aa0c94ad084890c1e26bc3d289b28c1f183c4cc42f98de20be259ecaad0f422aa226ac3250c1e17fc244899913622c5442987ad134a1a3431691792d62266c3598555293e268426a8918864b183c2ff8b2709120064213899913220c944d888530f5a2694346907916750c962448b270bfe183c4cc8b3d0e0a009400086690cc21f0c4c685af248a0c944c94b3d9322266400c8427162a26bc3d787a5134a26cc9ab868d167701fc37047798e0a10c420f83cb003e109c39693230ef110de51a843714792abe3d587a50cd22ac2547c489137a1eac3d09079155924062448a39146a1e743d48a3d20f228aa370d0190dc248ca38fc71f25220e248cf471f870a0e1c8c8460f8bfe2c9c1e58025078e1c7c48080010d1a19a4330898d1352074c52d8993038247d470387c3076e0b0c301860e92030064a17471f8bfe2c9c24489b10d1a24044d7879d0f5226cc4d283750f261e5c83c871f0e6214fc2aa8969132a26840688a8f05da135c48c4a8f86ea508c1db817d061e054449c49018bfe2c9c34689b10bb61924218841f0c46189c17789ab0ce226a42d686db0b9222d44808a8f076e5e443de860f132226cc33b92a0951f0bbc187833b1272265439187510a3e3da44cf4a058f5228aa4dec7ab0f5a2a224adc92f0f56248230bc0191d55183e4d58019084e0dc41ba8373132226cc249807f0cee26f22ffd25f0bb72c9c302860f0bb6185c33486610bfe0f2c01283c715422a5c4ea85fb0d0a26bc0e989ef037a09748fa45ff8c2e198433480010c1e18145938431083e0f2c012801f084e0f1c4ad86130bfe1c1c39393230f864f3c0eb8a0514971a0c2fd4a05883e2cf44e845ff800212244d987a5133226ac1e583c70e1217fc3e18891856e22424adc661000212241e583c715261c242fd85ff0d061f0c15b82c3153e0edc3d28a2e8c2f0f1c30283cb0c1e176c4ad86170bf61a142ff802500322aba30bc3c71542184c30b8a931212291a4adc5db0c1e181424489ab07960f1c2fd8683135e26c43ce89b28bb718141e583c70bb617fc15b871c925b008c0638a5d1406256c46a80b11db9214e4d887a11365176e30288df0e0a00043078025140a176c33486610dce1f0c0e989d11356275c0dd8a4b1461176e302860f09122a8c2ed8aa50f4219fc51845db8c1e2a8c38280010c0a2c9c00c8427125a28c43de85ed0bb6214c3598a8f167524b624483c9078e1eb45428bf927b624b452f84cb14ea2d0e2aa84ba967f1c1c39393f0965b28d43038a2e8b670b4c2d9460f8c1e18141e38b3f0c122cb259fc605003226a43039685135d292e19292028c1f18145938489083e006421386650cc22cbc036860f136226bc3ce89b30d4e52bc34493848c1f18141e384090c1a183c5254b3d80da360c7b08f4f04063c9a59dd385295d293e5258a4d0f3a293a59bc7b513c12c5658a89b0965f0f2c01295bb0dd2177a596c60f08122912594c02511be0742587cb0f15452c9e34d8ae4962b26643d589ae961f2a843d58a309617288c52587ab14992c26315805080ef01dc9738595235d2c16b1682c501f12c0e20f83cb07921d7cb494af5885e109cb47856c95df1bcc0ea445795de115c00592430126024478f4aef810a022478f44898912)) (q (ReplayFast.packedGroup 6 0xe1c4fb812d094a289427084c912425a3c513412d891203cc0578001083e27d451e87a3145614bc51280b10bda4344198831b138628347b6872d0612280c84b812d27263b72501c023085e042c1e483c70332028c25f8ad68613434400c8427210a0c2408b897100fe425c7e1859b029a436a4fac7270e0e10bc20f83cb0792008c3af93f10de2289429a80b126ae4344085831b262a28321c3c48907921e941c386f109510e1e057841f070e42dc45b89bd272614624dec0af085e008c4a4810f136f54943ca4949883e23521c3c0af091210bc20f8535129226dc8688387064e0c5484b8a0b13ea166c3ca49b7885e008c45b935702164c544b281ff13ea02c450841ff862a07fa4b2c96d016225d24a4c3cb079217b445b8707125b00043af48b794d202c450545ed87960f246da85ec817b02bc079848907960f240118a35116e02f42978a630eee281c0638327016236d46d9892c8eef122405780f3146a22dc2978a6300ee10bc1e583c9004609fc1a0810f143a0c543bb811b125e02b46da892d8ebe434208dc6f304fe107c1e583c905d25524153875f2cfa372c6da811b1ad11dde011892d01850d06379872d06821dda496c2e90de622dc217841f0046043c50e831510064ecc89f80fd130623760cc871f233e237408a8f609007107c40140bd87921d8405e480386960a640368802817b01dc3bd80af0862107c2139261121a1cb4a3f88d9069601b44ea8169017a308c2a548d98046031c46c490d94c601dc3bd80af004a008c3ba93fb0de62a5c50380c7016223641a181d713aa23de0e090a691b310bc20f8023021e23569c98168916f10bc20f80230fde2a24383872700024fc437886f30a6a031c5318a070a3622d605890d891630f2cb51480987961ba431385d89007152c4ea47ef8fde2a443d28a888fdf1ebc3d38aac8f7b26943d789ae8f6f26943d389b28f670f1c3d6c62d08111dfe01281d48e570f241e38b428b9b09cc2e647258032109c03c93850d1241e22edc0e50bfd02be07980770912251c2ed872b12c202bc3d687a712ca259c37387270ee902be3958961015e53dc4a040af92ae1cac4b085db01e6251c03b83c900460a1c169877f122e030405789650ef61b9c18784ab0eea1edc4a7872d12ce1b94a0689430e4a20d2057c2870e5625842ed80f3128e01dc24483cb07921ce43d08b2512ce0d4493093b50e821bac86c80af129d1dfe39589610bb601dc24480250f8e527c4b286e924c21d040ea894924151cae2ed80f3128e01dc244842f004a0064213802305be1eac3d787a512ca255c4b3877b0f6e56849ab872724c24fec18786f10de601fc49f810b126a07ac06389410e561cde0c288d88e570d7420f817d2726113c133807307163afc7ec904b1f86217c27b88391a2a48ba2edc0f3128e122421783cb0792006421380230e561cdc4b087af0f4a255c4b387072b424d5c393800100fe24fc08589350ebe4fc498a86f31286250418885da8e6f03cc4a3872b00ee12241e583c90e0a1cdc4ab87a712ce00043af87b28e6f03cc4a3872b0f8e245c297894f085e107c1e483c71c8e0ae425f84cb12a51cae244842f083e0f2401189650a761eac4b086178b4a53dc37580c10951183e0ce85ff803201322f9c6f1079212a2129c42f0dd6094a2f6cdb30ebd176e039903c8b9300943778aee8b7b0d1c9be454b91ee498217ecaf50b5103ce576825701e601dc5728489085e008c17e83bb0b7a0b8417682e70a960cec1a4810f0182044c4b289610f3a17344b3454b81e616f417082e705da0aec03b8ae504ae0bf41dd80010912152c4ea85c913b21e744ed85cd8d121a922e4c3cb0792008c2e445bd8032109c9c285bc8b931d7c49e80c10a3116f60798ae5295e0bf63028019084e09d49c282ad803201441f8877f15b1095e57281b58032506a079caed036a01dc0798277046200945728627274d06d657280f30c5a1c1400081b5073a56120dac07715ca03cc382862d036a5d5401295bb0c460bbc15687bd2f22185c4db84930dc106d600083992b0903ce03b800101e65d540da83a70a960bf412b454b817a498212bc399074a0e9cbaa807709120f2c1e4802313aa272c49e87a30f52276c4ec87072b321c9c2a5875f2a4a1dd40b486f1018d06d6079975500ee12242de8617036a09d41b8979105ce5b6415689d513961e8c12b868913b516f6079975515ca01dc24480190b7a1a541ce81c313aa095c39589ca84af1e8c3d489db04ae27622dec0f32eaa52ba079c0f304ee01dc20f8437a72608c2079c27700ee2b9424486a501e606d457694ae81e7008c217833b021e0d241a2839904ee000420f8019039e14e421b87070d122bb40b4822f018217cc079443792ca25843d489568607156c3ca42fd836a52ba156d16122bd08a61e583c71495070e79e87ef248905a646a82fc818b46c47388e730b7a0454097914925ea0c0c58184a127e101de2ff8077137a2bb4a594077818a01dc3468169164e070c30b83711cfe0b820e1c489038606d40e7c1cf04522a443ce8a8c84531e8c3d48ab0839f2aa4556879f151106d600c84270369070e00c95812bd503160b480c50cd219840e78a5b0385089e1b8880880ef00040b480c5004a1c142f680770cd21f0c0e785af038722948f1407782d217b43828001164e) (q (ReplayFast.packedGroup 6 0x7fc156812d24c203cc558874121b2129445b40f380ee01fc24482ad01e6202405781ff025a02f421780230f420d845048a9b05a60c9c1828931031602ac84b8a17107a20dc408885d12920e2c07d810b02ae48a409d430580ee01fc24480c5055a03cc4048a9b017a28240ff80af004a0bc42d28a670e8e02c442981bf214d03ce057807f055a07fc09680bd01e601dc2448a3913ee49843a090d9015602c449085a514490ab6156807f0dce07fc38280af085e107c1e583c90046391c9c982b327e21d7c396810f060a049c7b0811d1df10c16868908502423b72156c07f0dce07fc05780770862107c213877b0eea51fc46a41ff817a01fc0118114818b02f403f8023018a045606385a5018103160798115018a27dc51c807f015e01dc24483cb079204b45928351276a1bac512851f1169045603f8077085e107c3738727167e1dd41598e46818b01fc03b842f083e008c05e80c50b4a14ec0638115015e02f4011807f018a1694063841f085e14ec5048a670162436428d8a8d06062522062c0c500fe02f401180c1025a01dc08ac11524c104b6217841f079214ec08bc6eb095104562448741015e0cbc05e80f300ee4b244de83570a3246bc10e83892761031605780bd00460304079841f126228240c580ab064e434484b83510f2a5494a1f8948817b53dc03fc0af01e601dc244842f004601fc2f6810f022e04b40628a1d04fa0d6c18a80bd0ef22aa4930822915da1d045878701022a152c0548725031a04f407e8983070241e42ad961502f61a244ad80cb166e0b740f0826717c104563bc8a1d062a008c217810f078e0d440ff92c32892156c53c84b3249903160968117018a04541c3827f0de62cfa062c12d09121eac08b807f01e60f1c1148b0f018a181c3058a9b12122c2a062c12d015e17b450f831500fe1224079877915da000408b8707004610bc08791491eee4b1c07e80c5024e0d444c2819921ba0e0414a94a6825b045c01180af085e17b4087807f01e601dc24483cb078e28d450686fd04fa04b451c8ac724c208a4369873b0e821ea45878a2b055a25c448083810286156c3398689144e0c1459b86b303c217645178b2d0b5a17ac97092fb117612d420b412d81e628d408b8001167e1bcc1844115822a0c2208bc023015e10bc2f6810f01e612243708a35147a1e7451c8aed022e04b41988168825b03cc370811713ee28d42448a3d0f3a28e43da80230a5e031c0964117891203cc3708aed146a28f43ce8a39022a045a370c489015e17b403f88dd0dc21e94510831500021c7c3bb8711258d1dde1e583c90ebe58943848e73153e181c552471f8e3e0cc41c3471f804602bc21785ed021e2bb408a81688dc3122446e80f30f6a008c057842f0bda043c03b841f143a0c54000871f0eee1dfc1a588030dc11dfe1e4876111b11dde05783cb0792008c3bb852f0ebe281c0638a63016236d238fc0af00ee008c3bd87770a5e281c0638a63016243422f6c0af01e601dc24480230e3e1ed43bf88dd0e5a0d04b1180c7070e298c50380b1064e24342f690d08eff1224079871f0f6a02bc03b8023146a28f43ce8a390e5a0d04b1189f7018e289409680b10ef64fec1a1877f145e23dc4e147b58fde4b5a38fc0f309120f2c1e493b50f2a173438f8779146a281451c471f815e01dc217841f00460d0437880c70a6a1dec1a1806d02d2549428c46e180da05a22e6c303132901fe0798489017a01fc51a8a390f3a1ea451e8a2b06062654079807f091202f451c807724c21d043a1842f083e496c29d924506a602bc07980bd06a201fc51c8489146a1e7451e807724c21d0c39d87410f5228ac18182ad12e224041c0855b060a1acc03b841f079212a414c939314b50ab6506842f083e0f2407e82fb227e451c42a83510a76204409f817f11c6248203fc41f2726122405e877911ba0c0c4ca807f017a03cc1a8871e80ff02bc24480bd0ef2237418180f300ee152c525871f06a60a6452d90790b9a152c52d86050032109c3da807f0dc22b5c695948d05592b5e0cf82ac94b71a54117471f815e122405e877911ba0c0c00c81ff20f21a5438f8199009907fe52d87ab143a07fc4c14a5b943e07fc4c24a4b87960f2498a829d27690c0e2178023021e0c0c08548dd967a1eac3d28ab08a9710bc20f83c902d2046e57b853a817b02bc03b8489085e008c05e830904fe1bcc1a0810f167e04542a587a50fde2bb40b4811b0a5e24cc2708a688a9709fc3798b3f01e601dc244841f147a1e8c515811700da0d2c3bd95490a5e24842708a24822f03cc244827f0de62cfc51e87a31456008c057842f00ee0d0408783c9078e05a4089811b0a5e166c4908a250976132c513411580ee0d0405780f30912107c08a877b06960a64525806d0a961e944e1411584fe1bcc59f8023085e043c20f88dd147a28343d18a2b0a5e030c08a834b0532270c036854a822b28ac20f9393022a03c45ab8f0f022e3be208ad13f1ec203f408a89710332467a46ec27f0de62cfc011842f021e107c3d287ef144214bc18a80c305d2292c89f81ff276623744c44a4b84fe1bcc59f841f06960a64036854b13b50c26079848900460f1c18480c701821bc4b5b83310a5e27d43f78a038e0e1c9c00093f093eb289c2678a2a8663008c063831b8de20f24251430981e6) (ReplayFast.packedGroup 6 0xc7436f827b078e0b540fb89ef03ba025c1de837313060bec07e8851221220e4421817f051e03444978a632d6e29e204bc27b056a0bb449780ab0ea620d404b80cf108107de16a831d04f60dc42a182e115420bb40ef892f01561d4c41a884d10820bec067c0cf130629e42ab817483070b4414681bb135d054650380250032109c13b827513aa07449c28aed135e06ec8b1870f1e4104ee0298041091203643ce8a350f02073c173813b05c20544244879d143a107c0c1834500da0064213938517a1060e4b083bb04ee2bb460089d482a30b9c1b78339077104ee244879d085e008c0be819b033a260c085892f12c2033409d8a1d06de0ce44d6413b8e420f241e3832302a214fc2a484bb14f1036624480530f02073c0208a39155204ec0c18a6701b2138449840d9885e109c0ce804301b216a20c5c431085e0b1c1b783de830704ec2ff81738792238a09dcae5136204ec53380531552282436c82d9008228e424487810c0a05cc54d81bf0306189455185ad2b7a207c41088b911661df447285cb13e219cc32482750d49060e5548183149d05ce09d8a6700a62aa424487810792008c1e386290dea293c2548173018104ee0298aa900ee00641e3813b03162424028418b936228240128a9b03aa0f3430981bf149a18948f6413b8912014c3c08077078e04ec4848a4f00a6137c554413b954626c40ef8aa90c1a282416c8a9b09360f72029c0fb286e03cc0298a9b01f60bbc03b8a4d079a3da4533405381e604ec08d87b314ba2914029968f098e29ca029c7b300a504ee07d943709121e7c07d82ef0276062c0fb8f6914ad07de07d82ef0f0200941e3811b29ee27ec029819d17f20b84b4787470c46124c4f2899f14a2297c33b81bf07b6484a029c01900a5062e08d8a3e827712243cf80fb05de1bfc03b83c9078e0f34521867f0c0a188c523899b03be53dc4fc827b05aa06fc09d8a41097e5a3ca2480cb124625cc821836d26c904ee0df82d503be12243cf8077079a290c36d8721090a04ec3f0882909960a340fb8923061e096c64f413b8b5a1bfc46086af0efa09ec13e89e313f2283c13a83392f2103ee02080af80ee046c51280f30f6628bc1e68a22808301dc24480410f021e8446e87b3023603cc5268a67079a2a6a020c383091202bc5588041155204ec54d80fb0c0a181c1148b0e81f702bc558848900821de41c18aa905be04ec54d872b14f60f2407d868903162cdc460882909ae13244988a6711c62c5450481bf0e9d03ee0578ab1091201043bc838315520b7c09d8a9b03fe2c2c3958a7b07920f1cab18a1f09ae1324204893114ce18944718b0f162a03ec50441ff955201dc1e6818314cd062e33986890d062cdc58781e10bd5060e1e384e9126205ce26996b714f504ee09d883082a7187c114413b878e2422020c0f30081046e1e480230c2d01060578ab102762a8c54d807707960f24020862d136229341e68a670dd64ed408d8a1e808302bc558813b1546237c5048a9b004a26c40ea80408277188c114412d8c5a4f6a08dc5a512620b7407d94f7141103ee30481df0622243a079c0fb0c4e2cba057c0af04ae03ca07dc665101103ce24487ab12c103a606286830d122c3c0f08b36818b076c24483cb078e180c58781df162902fe3928172815f12243d5838300460cbc05780a901f61de446e8303017e030449795190186292c0c58a1d06b603a44c183810ab6567406240e9879203f409e8511094502fe24480fb0ef22374181838301520cbc3d583c701d2260c0c1811b06be02fcb5b8a0701e629e413d82d30ea6287438180d1106a20dc39887951082204c42e91790a7e054c1c58239166d046e0c180a9065e008c0638a631496147c50e835b01fa04f207dc02301f61694a7b80c681f7008c8f940c5961e031438084890ef22374181838301520cbc3d583cb0792144425093b5143a09f41ad80f3017e24bc16e818b027a03f44c18a8f25121a2453c8b37019e07844b182b081e702a41978023140e03041698753106a2134366898301d30e040cc940e818b1c0424488dd0ef20e0c3d583c909464e2c37c959f22f2281c53c8b3704f60b4c3a9835d03c220d442080d1130602f61c093d8815f12243d5838300ee10bc20f83c7015e03cc05e853b14c603ec28f90e121ea0fdc2048b0a817b12243d584a5017a031450340bd89121de446e830307060cbc3d583c9078e02f419782d30ea620f43ef84890f561de446e83c9031612a4acf8a79019e03a207dc4890ef22374181870700020cbc3d58077085e107c29d8a630a3e434c5768ee309c603ec85585c521ee005c86380830e4a3f2207dcee309121eac07d90f70d361d2a07dc1b7091223741c180770c92005c2e390c7152e2c5413183e922f22cda079c1b515bd02be05794f709121eac03b80c501e6126c53140f387921be425540c5885e107c1e4811a815f0cbc24487ab070610bc20f83c9078e02bc29c853b025a23745038303015602f64ad96b714f212a435986f522f22a5c59b8b1506ba1c0c169827b037e077413185b3106a20dc420885d019603441c5898302fa0e04a0140af865e122405784a500fe01dca4f8bf90da21ba43028623093629744fd899f14be0b4c27c40af8f56281c05884a514c501fe48e89fb0156249203bc48900ee02bc03f80c5017a)))) (q (q (ReplayFast.packedGroup 6 0x110428a413d857212e2097c44b2bb904b622597a08237111c424411988464d1a03ec11900f9001608c8004822b166443240b7889602da088c405234103ee21e91b881d3111cb9a40e387fe088a068c203273d02f634a8ae4812f02f4244825701a2073c38380970bfe0bb4a11800101d22bb45e840d1817a025c2ff82ed0b52034413b942302120dcc57a40d1817a025c2ff82ed05c220c41e38019004a102431281ed15da18140b885ab0b5224241e4962b00020fc40298077085e107c2cb80d10e0e0dd4a11855b059e1a5407194bb0f25034654f89db0c9a034456040e98032109c1768e7a81a31cfc17b40cf914a26a44c981c1131903160ee81df13d902fe0ef890e817b03ec2448041012e28d43d48a2b0b5201042448a350f5228ac05e89f705b209ec0298a3d0aaa156c5138971017e03440208a350dfa12240298a3d07960f2439893b52ac645e43398683166e2c3c1b481e1108a22fcad784c9145e1bd451240bf92e228d40678946817b014c0208a3d09120f2c1e494f7146a1ea45158947017a4ed40628a27017e156c4b880e902fe248406cc1730992289205fc04100a628f404b94f7146a12243d48a2b0606036405f897081b30f241e58053008228f405e93b529ee28d44a38141019f060407440c587920f2c0298041147a02f49da94f7146a12243d48a2b128e0f1c2aa814326a225c4074817f124102f6020809729ee28d424487a9145610bc20f86f90c89025e020842f083e05f405e8097018a28ac06c853929ee033a06cc0f3145e01dc17885a5144a0f34511862d0e39033e4fb8921019e137451240cf81e628bc1e486eb025a12ac51180a905222662062c097008202f408d8a2500a628f43958a2700ee10bc20f8019084e008c4a3853b0a3e0314a7b949f17f206644fb80c70dd2181403c9393016228bc7e48ee3079a020c39f90c6818b28942658920812f183c05e8053085e0f2421383c7012e0b1415e837506e60dbc0c58399152228844c485690dda130c5058a7f063a4b7a04bc0c5017a0bbc1db8023012e242c08a8aed017a094c011833b085e043c07980cd018a01dc0128019019e03640f5894f079a50dc0c340d9878e14744a594370e96049c03f8f8d1f02065c1f9896501fa283a067c25301e601dc5418a57079a50dc52140cd885e107c29c409780a602f406280f30b2e025ca7b8354812f5d54011813b2db20f9c4ed89b7012d03161d380bd05de014c01280f304ee165c0e99755019e10bc20f80230a725424062953113b6259c19b8188818b10bc011810f018a0332067c0bd01e60e9c01282770b5e5d540e98597073a065c05e842f083e008c08581a10a7226b42d280c5018e03360c483a3127902f60298489085e008c06787a901b202f41ce83a70bb603344948277032e5d544e58957021626b46008a14819b0e9c217802303360674576810b122e24cc13b80971236300448f40c5818a24f419189be818b0cdc1908942817b036424480cf0f521bf402980410796006451e8a2b02222484172812f141a09f406289010702156c05e86730d121a0c34a869127320c0c0bd86b3166e2c3c2ec80cb06c607845178845117e56ba062c041019e12243d48a2b022224840978a0d04fa0b940298a3d01b2096c37e8971019a0d9409e80c506ca033413e82e504b61bf4422882513320b9438881fc827b19cc3448683166e2c3c0398240825f014c0208a3d0f2a155426b8a268223122406787a9008228ac0298a3d02fa0664181899501d1036624480cf0f52014c02080d9147a28ac2e68489019e1ea402080d91456014c51e83c70222050c0cc8a2709ae2482088c0d9019e05f4074c023085e04440208971141a1c8c4a38ac705f603f442888551072204409f85110a3e2894074892102e627dc25282d901521d4a074c36504fa014c0208a3d091203a4b1040d98912033c3d480d90c1e255a06cc489019e1ea4217802301b2183c0e7812f0216025a09dc36f05ce0ce41db40d98912033c3d480d90c1e285206cc023085e043c191827d019e1bf40be80530912006406c81cf033606744c4893306ca03f436682e5019a215442787dd102a076c0a78073044e27ca06cc489019e1ea400c84270c1e04bc03c80d927c6279a097c3c7032e050c49484d714dd036620f939312f6068407880fd00e63acc0938fb6819f014c0208a35155a0dd406780d912162754baa8961003201949fe89ef0d12078cb5840d9808228d41d38053155a2bb44b0827713aa54c46008a1c819f010451a8a07019e0e9c4b08aed066a281c012827713aa26bc0e8806503763c92067c041146a014c55683750032033c187942f076d033e0208a35140e033c00c804d1512010451a8053155a05f4217841f0046065c4c1810b12c214e49c9851d012e28741b280fd129602a409e409786ea4fb2029c04109121e0402981cf01b21e7451a813b140e025c067c17d033606744c1892f12c2033416b80ab066a1d4c4b1883c812f12243ce8a07025e1c840678096825f1b7c12d827704ea27544f789af0666077416a81bb051a20ec41281f4819f0dbc50386df083e009401183bb077a0c3c19d82ed13aa01b44b089af03a224bc0608183037602ac3f090a521223b54481812f041a1d4204bc4890f3a281c39086ff085e008c50e836702a2258408789af1576) (ReplayFast.packedGroup 6 0x36603b80f30f6603644d441098f3601dc3d189af01e605fc4d4862d01b30f344cd40cd808212243e787c9134a025e26d89ae80af366c6c98d61010a393a029c26d032a4652020c01900a20f1c3d6801900a20f1c484809700320134b478a79135e03640298041004a0f2454b860900ae06dc0ea88e3022e298c0fc84c5103e2a2445c89050fae1efcb228a35155a12ccb56405781b216b404b89af0c12014c36d81df00320134b478a790e020144020810900ae0f240c380cd037e054c0de8a070966275447182d914c628d426282db151207f43df881f155a2414b5640cd878e47fc0fc91f71bfe20a425886af0e421cf455691fb0f7e03320c3c097135e036430480530db6077c00c80510082042402b826b022e27545038aed037e33cc1878234822f015c135826504da27544f78a3506e20b0444140d9812e0064028804103ba042402b802513562a843e982850c5a28c4549871b04da079c0ea836a812f0064028804103ba0134b4780530f361b4c04b80d9022e076c0c341dd878e189420441db85c6077c306847703f9061e54284cf14e9045e04b8019009a5a3c08b40d9812e0064026968f01b2045e4d084cf134904261e386990811036613682e3012e014c36980410f360064026805100ae036457286050c4a18a44b788f1104a09ac132810913962a1454182272b7a06fc1b881b7091627fa084c0410f36014c3698ae50c0a25bc47588c911e2209400c80510c52189434c809701b20b8c02b82650212077c0fd81b715da045c11789ce822f06dc02087c10e1a014c3cd8057037e0b5c4dd823105ba282a084c0530082061c4f640d9812e031600c804d2d1e27d204bc0530da60064026968f00821e6c02883c70ade1f5c3df89090812181434c86930c4a025c06282e312de23c4412826d144e28bc51895bd037e03644fb40c580a61b4c020879b003201441f880570782244c4d589a1133226cc13382df0e420d844c8871311d22414b56878504aa151c70e926112ba0bc204bc0410f36025c4cc89b306c2088c0ee409780a61b4c020879b00ae0b8c4b788f1104a07f40ed80c480a701043cd801900a20f1c4d880530fa21f5c5548a3908122424171826d0c0a189415681fe80a7006402683c9151a014c078968f14f6133c2628aa9022e299a029ca8d0082006402680530f762aa4b4784cf14f5014e5468053147206544d8826d00ae10bc2138ab105ca037c2b1919680a701043e087d305d62aa2020c019009a014402b80970082014c1ba82ed021250dca118a8d155203c406684a503c50bc638083c725ba39942f484b50fc5089e4f387d713c1061e3cd8057083e150c51889d10f821f4c5528aa10da625bc4748905030e2604113969d14320cec21b42278a7e15041138a7485d72a3426780df14f50b9629f85450a8226141138a7a85bb0c3c216894085af0b644e589d513b625f447488eb120a23240c3896b05ae0c3c216893c85b30d1411641e785b2079c93042d98b86171c96042d786e6008c17393b305420ed437c80eb01850b46512818d129d0b0600c804d01de010a158c593253d088e0c68938818b088c06242ad91e22a8c4128804852306749b4428f80123d3a146c02d2a190a16374801900a2013431585e284470064213822284fb2b040048e751d260064213807900124f0c94f967725d9095e04380831e25094e7a980812325090680e823b246d08e6571823909c2137454442399252078c49741938472064c53784e714f108e6494892f099e249a06fc42f0792109c1e384bb097e037c2b44229873608c2113c3c9078e037c261419389ae13445444191844e06440c98a2a844f24840ca8928844745c412a41ff9552255454d41dd85be0e4c42f88ed0e261b4c36a8a9a836b4f9c1c94153878e4a542e392a8819745c49c240418082025c51c4053812e014c55840bd955a29fc2648a6880af015c04b806d8d3e2b9202bc3cb078e26c40368a9b0196054c02b91ed0c122a8c05e85fa80af054c0368a9b00ae2aa44d881bf0e3628220a9c057036a2aa2065c06d00ae2aa401281d505d61bb4065869f0e31032e02b8aa9004a01b438d81d480db015c55483cb0dd201b406589a70bb21a7459440cb80ae2aa400c8b0880db015c55486e90796006458485de80af26c402b806d019627c40ee879b04b60f2c1e386970d3a1a7cb2f85d9077e2a8c36881b70c1a16c44b740cb80da015c012869d04e61a7c45881d1077d01b60208a3904ea010451c805315620dd4383805713620b8c37e825b0796009400c89f1017a0774ab18793143e1acc13e83630aa609dc0a981b72db207b45518dc30c1a032c9b1855080af07fc03b8041147209dc4d88a9b0862107c01283c713b201b40e98671037a3c848f291ef07ea015a0ffc9b103fe27c40ee8a9b0c26088a0ffc9b103fe077c2a18aa283ff2a6c4d8861303fe088e3cd897d11e22094171825b03f907fe020827514710116017804483ef0a149c4413d858204f2097c137025d07ae3df872483c7136c56e41e18dca0a3a0e7c5990e6504261768108838311549f2418b865a261a07dc3ff01f5061e3cf84828307034c2fe4181888e113a0bfc6e713ad05ce246855e812f1ce404b4171888a4c7a025c04b1f9905462208530817700c405d4045841e01120a7c0330c31050e22295d2827f)) (q (ReplayFast.packedGroup 6 0xf1c3cd86970d3e1f142ec85fb15122a0c0678a84812f28ac12d83cb0e121c1404b8a851512122416f869d0d3e0e4c2ec885f150623b408140ed831a255a06fc18f1455033e16f81b5020501fe11c8ae32d1e136c19240538082014c03f86f10dce08e203fc0cf003e014c0c881a71bd2010459f807f122e037c2688952815b10bc213870b28ae37c42a0895280ff01fc00f80530322069c6f48041020e0f2c1e487590159033e03f801f00a606440d38de900820f2c1e48957028e534c056c1170d9d01fe00f80530322069c6f48041085e0f2c1e480230912025c03f8a2b12ae02b4367872d021e2694884826d288502b64ab801f034e010401186f10dce1bcca8c80fd061e04a203fc489003e014c0d381910082008c05680ed018601fc37386f302f61ed203fc7a7003e025c6f48041019e2cfc0cd896714d222dc03f419b8862107c1e583c9084e09fc2128b3f0d9e51fc2718966815b007c02981a70322010418d8921128e008c0618a250a3602b484d407f8a36426a029c01f0082014c187807f0de21d9437386f309121ed407e817b031f289426d8a3482f7008c06387af2b42298c4b08a0713de146c0588267218d03f600f87b5008228ac4ab8a57151227fc0c682df03c220dcad0885d13ce099c9fb407f80a6007c020807f1456255c0c680fd028f007c515830f00820f2c1e4879b0ed207943ac8b3f0e161c243828a9114de2a14544836105be0e3c42f88ed02062a0c2ec862909a6290a081c6d50c0e1c4a03fc04100fe03f62449427019f007c0208a030f69025e38287070f6901fe029804107960f243b481e50eb22cfc217842728ae007c08381a300ae055c16382cd0e162b4c70e807f1cde2b444a9407f82f638740b4405380a6008c020842f2bd1014e020805301e25a3c18d83a312a6253c262895680a7007c02089e9128e255c49c826d032a014c8c8831b1599007e020841f004a4e4c081807f058a0dcc0a380cf01fa08ac118866f003e068402181d4803f007c1e5843100fe0b1c15e8427083e01049c9836f0206051c07e82312646008c217810f012e18bc0c740fd828e0064081804101fa18bc026418f8636008c4a780c3074503f603f80cf06de0dcc081841f2726025c02083c9034203f4378819a819f051c217807f06ea0dcc21382b505860af416382c50206107c9c9804107920f1c1dd87cf019e1d542b4827d098617dc49e8b831396063c8c3414780fe0dcc1b782bd058e040c20f9393012e01041e583c906921d7c0f1407f8206107c9c98041085e0f2c1e4802303b60cf41a4810f00fe06ec1de82bb056607740a3875f09c624f20ddc07f03b6040c20f939300820f2c1e48769020e1d646af8dd906b101fe02081db06920cf41a38103083e4e4c04b83c9075601fc2ff81970376078e3b080fd804610bc087894f12ea28444e380fd00ca3bd4135899e837717fc020842f083e0f243b88535033703c4254407f804610bc0878291033606ec060894f12ea28444e3807f2801076e08180410032076c3e782910099076e081801903b649ac02641db8206025c02081db14ae078c53481e70f9a0eda0f3c3b105de12243d18a6283c7076c2da8097129e040c02080190f7256641db91cb2b02056c0ee8c4283b72b3c0ed41dd804651ca0edc5f3008106ee37883c900460a4429780c10955051e1a4834705761f0cb6c83e6822f10bc011872d0eae043c4f4410380821f3420f93930082000408b86f1167e09dc06c81030376259c4ed8147144106ee081804109121e8c51d8103008209dc06c841f2726258450e89d5028f063c6008065074e3c22081c023085e010413b80d9021e051c000841f27260f2c1e489571396040c50a41178002045a0c3c04102a70f2417c4147800201041e482f9022f008c217804104ee0364087841f2726025c1e583c9129e28444e38103980201941d38d5d0ebe4faa076c31b0081033e16382bd0eaa08a204bc041012e4fcc24a8023018603b40214097812e125402085b502061f3403b849d004a054c0128349019d040e0a384950046031c20f939300821f3408b810282a74fa4067c1d1019e47a20a3c147012e0f2400c83c700a201340779437097e0c94544414780821f3424a80970b6a10bc1e48019084e0f1c026819701de12fc2b293d6812f12540208023012e4fcc0c380c3058a010a04bc4950032008c0638097009a01043e782ed033a2c1204bc4950046031c20f939300821f3c21783cb004a0f24187833d0692043c0e880cf0bfe1f1c0ce809709c6051c09380011ab21d7a0a3c3cb079236ac6d6875e812f025c02080cf0bfe0bb401281d10032109c0118941128624f44b082e104f60b5413586fd22324e1449f8a87106a054c1b18841105624d411e814722c5033e01281d10796033c37786610bc1061e9f987cf004616f40ce80c282ff06dc1e58a07037e06ec54b89d50dde385a084c4e112661324b478a7e81b31cb41b7833d060d0336b7f8f4a812f01041e583c901b226cc3838727019a269400086cf0dce025a066c04101b226cc1ba80cd0f361c1c1e583c9003201340ce962d125a16aa06cc0cd0f36010408489a501b226bc3c0817f033a138448c417f808200640118117009a0bb42f782fd02a70dcc06a8c5e822f2bb4000807700820064213938504ea0eec08387c30011) (q (ReplayFast.packedGroup 6 0x3c4ae440cb8072032a18ac81b053203c448843098d862cd2182c4512d510c0e112863085fb125c2df83ce85f73b1c6bc978c85f33584bc68eba85ef3b3c6c4978c85e310fc2b9906285df3ae46ae978c85bf0f6416f42eb89ee21fa172c58f1f410b8621e843f1ee50b7e1fd864085bb18fc41942d981f63b9216bc0311dc90b5624c86f685a73afca8b8f7485a3002c766415782ae5762166c1f72ba90b1e04d811d01710b0e005900a8583571ca4742bd83ee2922159c49720610ab601c8f872b0905860b08a5485471414a5e4291a1ca166c0ad95b501b654c42b342858caa05be20c816e84ff23d495f427d8b1603a213dd4ed24c509d611090f684df108420e878f02ca15b20b7c4410b06125c0b7423d8e92415c87f4239844a586a11ac5950b023ea20fcc1f9009908c617382a0845f408c005923c81eb401400591f4813b498470e9024801f027416780f5001d08a602d92ce844f1004a724223805a06d200cc019158507fe00c865e83fb006439441fb803210320fcc0190cb107ae00c941e839300640e441e7803238fa025c0190095079600c953c83c7006488941e18032565a0eec0192b65076e00c936e837f006425641bb803210e2013c019004d03a60dd867501d206f60058bd0837703a478441b5892e5e6c07e419b81d206420cac5c326e9064e2668f0b01163ad20c8c6751e1103a60749180831f11049ad4185ab061202074c0e92cb220bc07494c722fe06141f9918522fa1d248b1818d8422404a0c3d5d7079d06160748221231505fe2e0865281d303a47f4817b811645ea0bcd3a51009054e1fc9338828f13f48ea412987e6438a08bc49d0a4503a600580e882131cd4185410789ea15cc29240e981d21924004917e820708dc3ea40fd887e09ba074d5cd01d103ce01988ca81db125c2c1814281d338748d940df89fe563206ec74908821954205976081ab04dc24e8b38819f1ff4ba240c7a536002481940c58032027caa1810b270605e433680d501ba546415180c0817f02fc94c849b218d02fe24b8499218102f61ff84808163002c7ff40af815e02c40488083235a00247f940b1815e464c3109190815f0204047808d205e387494b40ad80320dfc85040298052049c0334097878a13d443a407f829a15ec43c4077810a40b2036c2110dad014e1088e86808300cc76a40258b1e161490a4023888e192a00fd573271e03a200cc053003e01043d980190f8e013a00fc07f106201b402083c708120064026968f0c4a181404b8489015a007c01180bd0f4a258401283150656287426a8340804b2ab44d78aa112c20d8416d826d03be06349e04023878e102431286051212025c0368489004600943d28a97135e2a8450382db017d00961e384090c4a18144848a9f01da26ca011c06d012e122401187a50211008e4b08327140d007e0568041078e102431286051212025c000873900461e0459f86f3018e01dc057801f152e26bc5508961004a281a057c04100022cfc379805326ae1e041e384090c4a181448480970e7226044bf8969126a00944b640778082000459f86f32b421e041e384090c4a181448480970e7227744f689eb132224fc012c3270b9d007e04b835f030a0b7c02083c700a610240008b3f0b921bcc3128019004a56840f681eb0e0e107c036804d272618141f88077003e099c39b807326c20dec057838b10c21fdc04a849b0e7e3efa057c30f12562c8a056c05300da01041e384090c4a181404b80010912007c0118a63133e297c4a782d105be1e9413681df14d207f49ab95a103d62cfc1818827104625d44f286f30ff2217c1af8073018e025460d838a812f007c0368053015e28d40208019009a5a3c51384c902a6289203fc18700a501b602087cb00a7007c020805300da12243e28a35003e014c062406d803e014c020800100da1ed451a8b3f0de201fa036c79b003e02bc029c0010082014c217841f0a6a1bc400f806d0f36006459f87b50b4a0132036c053003e01041e583c909121dac3b1875700da02c459f86cf012e033c05695d5095102b6217842728ae1c2c6f88de101be03cc19380ad12cd03ce505854113f9037e4ff832712ad033e0c6819512ad02c602980410ece20bc0f240978b6a014a036c04100a61d5c3b1876b07960f2413f86cf0e160aec38287b1032610bc20f93f880a7107c9c980530082025c05880cf0da21bc437386f301be01b424440df84b6007c020879b0f6a568413c93e9061e0d0c06f819505b61ebc9a78a0702fe4f12067c00100a6007c0208019167e01b424487b52836033a076c01f00821ce451e8aa50b9e282a067c01f09121c543da40b18002014c00f804100320f1c0588b3f13321edc244869f2de902c600f899900821bcc4c98097032a010437386f10da2014c12d82d3133e24e43de83270162257a04bc01f145603b4029804101fa27fc04b86f10dce01fc5444097803e28ac169800104b601041e583c9167e2a441b080970d9e1cb450a83110716217c41c8103019e12243da80f3134a2a0c0df8958820719a433089cb1a2a2a0a07ec00100a6007c02086f3167e03f434e869b0912237c3da40fd800201043798b3f003e28ac0298025078e033c244877b0f6a0d2c4ce88df12ae272c54189a503a618b403281bd0cf2290a067c001167e2a441b0825b0796) (ReplayFast.packedGroup 6 0x170c0f88403092e1c4433e83ce801b01fc19185f124920034761900920ca41848248403041e0dd2006c07f24920c8c2f8803f06aa00346bf80270202020c9574101820206a604191f8820300fc2e1820f07120e1c10785c301064dd49554027864600fc2f8807f06aa52ba006cf2b1f223d4c7c68f710066170c0f882030806125c53883d32c060714433886d051600340d4935f26f23b840138efb024a13dcaef810086ab3d0492c9275216a35fc92483550712170c85484030c8d0d561aa8fc507e20daa1c4c40326ea191c8734195807e4ea203fc19507121a4403f4389810a06520aac0f12cc65cdcb50809f2a3205640aa82950a9e121c02482ce870f0fc47e2438187fe42fa1bfc691295d0656348819486f7049427b84970d710da634b8ece86ab03c4a4b83328647015c93380571e7e015c042901a85f7083c92341e3840a48d203bc07729024a8a03bc0771d82022c7a84077812201da0b1c45d08c2416202bc3d900ae1a34aa5414980723e1c15c80d7294d015e02b814902c605a61aa901c82c7015c1108bd08293015c1ec80e90126022480a805707b203a4047822115f9015e0a4805703c638c4bc640578292407402b869102920d6202bc05727223d040a4c0572722192470c814900de11e4005951728ca5e340a0868f02c611440e484f302d20244712416987f2192470c845b05f635a46c4857f087a120444388810d69058e23c86491c325e34a32814100de545c005939102d202447258e53224a39420a7d43d02c505260a7869102910bd6042901485df022c75c428981e2141404f93832936529a0b4c6491c320bba0a7c0572722192470c814f01160bba0a7c05727221a4479c4129893a00c40a140ff89ea04dc35b405780ae053cb1f837b08f21a341ec81572a2e51940a0837f01fe04a48fc8f2b215248248909217065e11249cb412988f251940a0951702ae48dc7a0820524b2112428b90b9024e0a2207fc3d90d1a015c1bd814f06fe11e4a3281412a2e055cb1f806f06460bd407f80911dae05a47f88f2e81ff58fc79180f5214a44748fe8443038e23bc094809b09fa4e5c07f91fb0402202c3b9938d220d0c8e1f983fb05be024494e42f587b21a3402b807b029e0dfc23c946502ba0504a8b81572c7e56ac17a80911dae00bc0b4843d0646089c9c68ef31e8a356c4458e8501ee0e940b18f430a1a3d32191d5172c7e0b4e7f88fa282d31a3402b814f2c7e0f6403d837f01223b5c3248e1908f251940ae81412a2e055cad5806f1df20b4c7bb8d69013653749b083a502d2114428681c91efa140426184092d120da20b4cef909fa05a47b9880d01fd0bd61ec868d00ae0dec0a7837f08f251940a0951702ae58fc79c90b3247a48cc894923b088600ac4778227013613f46c8414fab9a015c0ab837b0d1a0f640a792371e820dfc9248323067249d417a91e6829f0dec02b81570d1a0f640a7837f88125b8a0a7c37f01223b5c79080911e76024416f820305163d1c79e81f1087a053a1bfd2311e720dfc47791df041e48f491983f303590dfe91890c1214a4204865907b07e604840d6437b8016015a1bac13903590db671b8f7086d742d49249259217e3a440d691e6819f153c06140458516090c02280cf0fd1015e34880568693049c60d8fc08683114415143318b1e3d3217ac3fd035a4962144c3f7035b170c224828c80af573402b41aba75e12ec280853a80af015c0d2c149032b069475c4149810a01fe048901480af52bc7a086730c921a3403f8149249229c46af8057032a57441ac9065205e40248308fdd07ee170c1028123051906561ac9065205e40248308fc707ee46f20a4ca71078a0f641a080f1032a3d4c7618c871e5635c47c88e3700b2119c2e18033040607c4bab936b2c06219c00681ab035a0a1c144935f2e6e3bec09284f701fe0404423814905ea0cc20cac34920ca40bc804906107ee08240ca434981060d248fc92ab255e170c1fb937486830f641b58f531e563e4471b83671dc101fe34683d906361a341a096c7295e1a3c1ec84092ece5a2403f850501460c14260849506da3e447cb8f8f06d31c441b4436d87b25d9cb1e886710e6407401b8083152a4ab21a0d4af07b2492418d83d906d63d4c7618f2b1f2238dc77085c3006603440f88817103a2064439886f118a57841ea84c90c3901fe1a08ec31f220ff403f434186824194598833707fa2d021a0c083068244e495792ad07fa239a1b5c02d08920dac832902f20123f1c0f883f70406170c416436b8892020c1a4834123f24abc09985c307ee0a321b4c4b31a050d9e0f882030516053a1b2c2252da50d8e228850503910d8604980e886bf03c4b50966302b224520bcc17911c906960458f38825310f41f981a502520eac2c4924286b713dc0764359810648da1aad237010e460a195c3f506550d2e1fa873e84a7095c129434787ea1e1a03fc07f01060d1a03fd2ad227201fc9214347868e3e3a1a4c083041e47e21a3cefb1f2e01fe27e807e86833b8404190c4867b049477d4339824e04848434337a0ca1c4483543358baa089419080211f610cce04f95088663212c31d432f840a479a195d259225e1e1c85c432790ae09a46768ceb19dd029e16482b7007a029c0ee402780c2027c01343258922029a191c20323cd0c8614c80c08637))))) (q (q (q (ReplayFast.packedGroup 6 0x644348810b0746072c21282e901a601e40bb847f052901e623880791f0e0c4a0e5c19102160e8c334866b000e08043488105007e1a3c0db804d00a2075400e8bf9037e547c084831707760bb4bc88197193e0dac18c8386821719a4003868f032201840698471007e0ca402684a517f20dfa082c471007e0ca49249231053a024404982531e1903e6463961f0215034e003803f05d218f433581cb0032547c02681fb0306034c08281db2dae03e20dfc03f08e21a0c0df83ee85d30ba4026437f80c200040d8863d03b21bec33596e529310d6e1ad837f15f62bfc3098ad487130e24583825d15b50e2612f8b110f562c4a1c3c3f124aa0dfc58e829f27ae0f8c2b3438396022bc457f838d15e50dfe88093031f5e5bec9a24317953a2c5c590831716310d8e0d08c89034d04ee23883290002067c1b1813b02da1b3a1bacc1114ee2ff21b5cae116be2d745b08cad094e2c32170c40505c10d8e23884b70a0e0fbc341856c86b726e47a64359805a5c121aad24301160244767433d977a0c665658b7316dd06460ca819082db14240b6400f88e21a0c007419186320642191c8ad194a34dc3d08ce4832306443488323120e06b2194c70b2ded0c8e0038297007e0c4c0d6419183220c66348803f08e23e1c0d641918c7a1a44003819108e25c4c5754313800211c4a74807b0d0a5b3214ec29d24910b861ff92c6853b48c404580911d790a5693a923d011602447644253ae8e5e32102c2051946331a102c20506520c74653420599160c5c64741e398ee321418e8c74835b094c0c9c193099a024c1f6419b87fe4a720bac17524910646bbc81d5004206bc060949b2a51062e54e8b1f16322c841c68b1682eb3a4419e8f8c82d3110c170416794da2c044428af082af055c610818b19260c64654415787060c4c61040d1826e03420a4c58f248504a609b812882474b1c97a813721b9041e21f810680af5b94a8f400f8ac20fba002c0051de9001eae6812300ae02340078149000d048e0078f4080af048c02b8169000d048e00780070016059c8b691f91e5648540ab9517089a448490b832f2412048c016819082cf015c00780070292059c5388f412306081401985f102ae545c0ba932722a24cbc091819180ce2b143f54175a4e208140ba96e307e206b4091912e82eb08142e18e9d2171059e00792588293002c91b4057801e015c933400fab9a003c0038057029202447904149801647dc79185f123da05248fa840102ce05a62f8803908f2017ca32819b2709059e00591f5005a44748fd812306b5052600581571c15003eae6800e81db024c0a4400f801e0244076415d8d7e01e2076c15d001e001c0c881670be200e423c805f28ca4e140cd816901da05d20cdcd8502e6078a0bac00b247103b601584f7024603b20b4c00b225105760078007012205260059232801f06442f88167000e002c02f800f02fa05740a481e709b20ffcb96843d2eae21b49bc80932eb63bd20a4c00f000e06440b386491c3205f4b89803908f201e47c3814902e9057600780070126066a007c007001e545c784400f832217c40b380071e7a003c0ae81691e3105762f8803908f2017ca32938502ba05a414e8f9a82d310f420092012ead003e0b497130be2192470c84792b565194a8a807b02821444019843d07fe0c8c7d18eff09fa15cc74280ed092e3b9c3f39637001e0e9414a87392af50c8e21e9757271a51ac7a2429d9b0a140425e81e39e6256dc1f7419b80163d3a0c8c057000e002c0c8829d033506460b380070016015c0f18191087a0c8c048847928ca0504a8b800b254e44dc9cb96fd21850c8e02b8f3e8323002c7b780912529059e003880706aa064400383630c9238641918167012617c40ab800b0729059e019843d044e21b49bc80930016059c0478f5482cf023cb898039001611e47ab91311dae01ec7c3816686470644191800686ab0644003800b0126023c7a7432380ae0a76049800b011e3d420c8c00702ae05a60058190800f0c8c14e8007044205a219bcf910e223e5a129c25310d61b2a022c02b09320112068c44501a10c8e003829d06463fa4110809320290c8e0448007053a0bee110817a853b001c5e841e383c63cfa146c05700ed07160e291e4850f1014bb392e0838b0bec79f4007ab9a001a0d4c4030f0d0556045901e81db0ffc0764117a4660406045901881a34d2c44e811680ff418474e8fc6801b1274509400780fe0c8c00684511502001cb6387730d221a3ca5780d102aa1a4454085f1020211242e181a9066e40bc20181f10cfa5d5a0d4c0832d8e00fc89c92ad080613f40a694c127524312068c5f1007e35bc7618d731e563e447a98f971df63e3c01985c303e2100c388846b0af613f40a6861d118a230c434888107aa153424a849b095e14ec7708f3128c203c414e80c8800f0c8c0068a8100fe17c492486910d1e52bc00380d102ab06a480440d1a4920344080d2af01064192068c20f004e04847ee80832271001e7958f911ea63e5c01985c30806080c0f887110c3a231440c886901a2001c1ea8ee1050e125407880c8804f100c0d6400d80fe0c8c2f8800d004e3664761900920ca418482486911afe100c2e1902f040a0a34b7d81231f8e05547ee402780fe0c8c2f8837f0d1e1a441ac8a711e563e447a98f8d1f2e) (ReplayFast.packedGroup 6 0x1104b8540eb80b20afa06bd17319cd034e37a91c280bf11140c3405781d246d2007c0510d56523a003c0072722003a023d6270181003e007954b0d22003c146401b850e5d9c96e400f8be2003a00cc2c9097a0122007c649063e011c00c81e7000e015c238875b0eda006c27f803f065211440d8863d0d9e54fc297800e80af011c00c81e700be1a4402e81ad008e1144a1f80198c920c7c3488471007e0ca4003804708a206c431e801900ae1db43b3875b0ee64c8c36783bb00360074330866903ae4f7c07580d280af006434880570d1e11c401f8329000e011c22881b10c7a0eec18196b90bae51840e481ac80af1a3c0038471007e0ca402380190d22114402b810501ae14e2082c22507320a7a02bc0190d2211c401f8329000e011c31e85030a025944181805701af327c0264057800e011c5408019036211c401f832928c2140c28096510cfe1a4431e8303292e0edc16284bd07d60fc41b9979108a219c410084110b6e094c41781050a6e1be4250805706aa035a02bc33d027609c41ba81e300e609941a482f88033015c0038019003a198433481d281a7127c061407995ce3e5a02bc007008e1144069801900be017421a805700f2007401f81d5009a273429d40798032034c3328007003a00fca4b93a92a0900663488471007e0ca40038047150211440d8863d2646526400c815f02ba0ae403c415f8a0600fc19485012ca207040d64019808e114431e8471007e0ca400381b12646526428185012ca219c4347946101a62a040be94970e3a057c00c81830099057e0238a81000e18f408481c10d1e1a4432481050df614ac250818b040a04ee09d81db02420474776413b8b1e0ce42bd8f8e81af3e5c978864721e1034e3488471007e0ca4003804708a206c431e822506061dcc34785d728c236142388dcf007e0d4c1ab853b0f2a0a649ce8a3707de490c34280d301ae262c12f898e81af09a413189b481a727044cb825d13bd011e06b82b5058a011c0bb803f000e034c11c824681af001c0698177008e0894b918a0108e200fc1948365059e58fc02680d700af1a440d64047800e034c11281772e4628043478471007e0ca40d8863d0d220c5402b84a503220a940b3816d26c20b3c0df815f008e00840eb93f3027505b6238878f02ca05b436784b71bcd05b631e875d060205b20dfc2252e462804238803f06524d84167815f033d064646f81d882cf0a6c3b786fa821711ac2764057800e11c401f832901a608940bb97231402015c1cc978880af001c0bb80d304721a3c9eb85a1044a074c00e81d911be0a6c238803f0652094c34880692e4606c431e810b0ce2015ca8f81bf0eba1b3c24683ef0d0a059c130924282cf0c245e088a12815042e003817701a60894a7a83652e462804238803f065210840f58667000e05dc06982390d1e08940ec869102161e541a9410ba7ae168446f8069021607940b3417788e200fc194800701a606c42eb86630d1e015c1288177270216ac112863d240a0a0ca4c801d00ba595c271819082ef034c128817703f20e5c1b9824f039909c65cf8b9d0f3a2e6a0fcc68f02ee094401f8691285e0ef20bbc66102ed0736b1f81ac82ef001c06982250cc6094434781b10bae015c9c081cd0d220b149eb85a7007e09c40df810b03f205dc1a741f9800e034c11286910d1e490c9eb82510b4e0a520e6c661000e06c42eb80570526089434793d70b4e00fc34882e904e20a640e681f88527089415a829305d21d74186834c84a3001c2eb866301a61a3c170871704a20bcc1cc82ec85e7001c348822500d206c42eb805708e200fc19482250d1e18f490282832932006c00e9657094a54fcb28875d0f1a28dc92181e5126e24ec134894484a3034c1288399000e0bb6238803f06520894902829e84a31a3c2d08661000e034c11286630d1e4f5c2eb82e10e2e1a440d88057007e09c40df83232486094416282ed02ef0a640bb42eda7ae0d3c14ac3771781094634882250d1e490c238803f0652094c0d885d700ae0ba414c8177059209445e04271939228a44d1827105290ba611281d1069e007418687352a3d0b869c082a585260e9407b82f2853f0134021c0ef0086594c9b0429584d2490a007c471096e141c2b294990ac6004c00742838a0e274a130c1e504c109c600e95bb146507aeac3946883cb1b040edcf05024e423a0b3cb5915c22cd457c8b5d0d5a2d7a085c857064615f4085832704d232943d48cf082af15cc7d4410b821615d42c492ac82174adc2bf92aa81a7001c9c8800703621a4406985d7007e042c34786650cc6198402b83a303b6525c1528157076e0dbc0b3810482af001c2eb803f03b6525c15281b10cc6015c330866502ad076e00381b10bae198c02b86610cca1a3c1dd9419107e055e00381d1003a055a0e5c2e124910646252827082ef0794192951e821700fc00380d30d22042c0e6804d275207ac02f81ac82af547c08481570209042e01f800701a6175c34886650dc6042c03c81ac821703c450d405788e200fc19480610506015a07cc37104a1015e030805681a71a44082803f0d1e0644069810b05d201e40d6817d000e0ba415286f90d661ec4b70842514021924026805129ea03bc1f880f900860e8c185838306b60a545d9829f017e1a141c4410b800e0764069c03f0d1e)) (q (ReplayFast.packedGroup 6 0xa0c0ac80d12cd2479c2e383a881a30954000958518f6090474b404f888a492403581a1009e4cec833930b243643b411d803311a20fd416f886726621fc4439859d23b24e4a027c44507861d24027859d06420344bae914b00b213dcac8855881a31a1c90e812d2151013e222804f2eba13ac02c80d081ab1a4c00080f1009a005401f803d0076030c24a854f289a069c0cf856f0b3a050406a801fa6524cac00f921481ab01a49c9842101e20354193927700b75bbc457912f00b6479c08d927882b35d7414f84ea81ab01a410093930876492481f83f1009e419c98582192661013e3a486872012483c04b9216809701e403f86a30406216493884a505325dcc92480d5007e013c025874924ed013e9248c15009d012e000967327261084238803f0652017447a80a3009a0834025944d02b204340d183770f9632041328bf4841b01245538a9881ab5dcc9249767081251ec10380d521d9081e1058749187633f43d887cd192a3364188826719563db463d420380fe0efc42c8299094a081c1d58202840f076c03c4203a4ee36dc1d441db845a01a20d0c2030416486a03cd25900f21e6c03f820700125bf43cd9517000e05842d093d7094a0a6468f948b0c5a2fbc68d826b0f3a31343348d1c80ff1aa400386a680f349640b4800106d601e4004951706261a642d0933527ae4c3c9968f97096644941fa802d092e15740a080e5034101e67a0836b00fe083403c8ac080ff0dac03c826106d60d9403f81db2df62b04041960d063e3f1c127924883b70dac041960d2eb901fe1b5836500fe1a64573407f80fe2b040ed80830c665dfc804407f80fe020cbae436b8a5a081e1858f40816b02d471a407f807e01fa03cc69900f103ce1fb80f280ff2b0470e820700fd0d963498ae683c7078c1adc1c908be079e0f3903886b30fccb2443518122321a1a7cbf929ee4e04a9540dd8882037420584192cd612020f4c45b03d10d36230845d1d8d0a162308ec082931e6c0a4848111122264a15886926ee47ec3a08284849b163c1ff84412c1a40b422d8481111221a494688d1092a52347df4103849a040ca4843498882116c1f996472871093e0789487049d0c9eb9b833f2a850a6619389c484530a64023416f913221a4afd90cd218e42040b78228867b04e40e0433987fe10149804335a6e221c423e849b07fe0214220859d00ee116c0e4903106463f540148c63275a03941d581a68353160c24c84f7023e1ada0c3c3a507320b3a0afd0b9023e44ba027c445030e00c40d4820b0e92057c27b87870136149c1f8889b009e1ff4a55415f82be45420d4d15303524cda0c3c44521da421c875874909ee061a190d3930a16056c19094ee816b139405a43278932125c86b432587561674aea4187892e100c2df8186864716740ad90e50646036c0d187b90acd0c8e27f815b21ca5ad4190c0db2e810c7e09c820d005a29943f4831f271a5a94986431f8fda15ac8818ac081ff15cc07f4319806206d217ed0b703ca428a111d33325de4cac877930d044615c41fa812884733ed47758fad1f3e3e242bc84050966126421f84f510f61adc07f81cd111608e47b58ecd11260eac17e863882a73d5c078815325963aea0a9c4f50af23d3c1ff83191dea054c9d18f50863303c4a3a814110f232347a8431587f20e8418a4317806606d4a6142d785ae06d218ac3c50a790c4e01c84072e2617d2186c0f106690c2e041901c86130024919430386064a9494c91fb00120ad4818430381c648ca0cdc40503350c061ff8aae85ff100c0eb42fd81ca4b4a17cc41d085223ca179d7131cc50bb60458fee85d750f405e401f8c66007a131c59f2baa098c9d442e9905e3d02170c0930d910b7e222849716da0fd4a6742dd812645fa13dd68d09ea0f141fc887b110e220489686b50d02050413d42d5aebe02f215fc40114c104be097889d29c5034627a8447078658a406842b9812e499a14fd267053e479a006c1370019034627a921d21de171c2b880d0856b0fd4a2542a5892e55cc44e8268812f00dc02c8463012d0a7ea088b6d299a55ca04bc3f516da025ca8083ae852b024479e4293891a123c087407f810640242e393a900fd0a3616f84051f09041e43d91bf020d0a1ea7083508507056417f810c84e3186c43b426989ea112c2b887490a41098e01e803b289909860419060840f081c1068f2a82cf12740b394e284bf01b4343425d892e160c9b8813722ed095e1ff8583036a02f40198889201a2264a1588692ee605bc87f924c84a73dd40048ec684a3101ca45424f81e20c82123c247011e02140058ffa848f3c7404482d08473049c7cf811f1e05089e0458ffa84475bbc27e914c82c31e5cb588160840b06d47cf41f9800e49020f5c43d01f60734a0593a300ed079e0428f5c836318140d841e5806606d20d8c3ff0e7d053e200814f036101d6236814d09f61fcc03a41e3810a40c20b4cd7f14e205a47b841db9f2a020c83440078d1a001a0ebc44b05f907562c382d48197002c06541cd87f22aaa0e4c3ff044502f621e80bc836b0ffc0da415d80b605720c8d381032107062248358837f112c17541b1887a089a0c5c08b04ad04f6237813c82c7116c0b141778ba60b720b8c6731a0105b6000865c82cf112c327415f888e23e20aec3c302e104ee3cd8b24820b) (q (ReplayFast.packedGroup 6 0x352052c0f10451012e00f882f00963cf4053804b8096007c079882f014a03e208dc82f05dd029601f8001014903ce048804b007e007c000830b014b00241898473120e001c228807f11c2167c3b383ef02e614e2025c01f105e012c79e809124b2012e025801f105e0294079951700125bf400386991e820436080807a8213030477541019e9603ec76b40f3814a007c41782ef014a02ae174801e814b012c00f80d50122002400395170d32058422896fd065e02943b981ab0892499c93c927b24e642e4b93878307ea12cc2bd81c12ed6316c09380ab2f6e0cfc65040a5865e5bf4924809da4ce027485c40798b8e1f6a025c01f105e029402594b300fe1dac1d596bd0b3e0004a8b95d5034e566c07b968b1a56545414387d88097007c052807f105e03cc06a8f41009601e2079c76b07565af417c859f007200249e88f87034e441469585030e99029600f882f014a3cf405280a781224962052c01f105e03cc71b80f92a2e002400380a5087a029c79081012dfa3b5a080c43d06ce3d1a07cc2ef1e8103ce00f882f045601fc2cf80d5001211443b396b501220cbc92484092ece5b8c3fa8c470a72307c084831d18490356048830a81833fc47d340a79ece3d8c7b580f31e4902967c78f711e563e547bf836d1f22170c0f88270813b0fd4323407b9f523fc47764079887a022c03b8eb71d9203cc766406b80aa46acb57405b881e1192025c01f105e001c03f859f01225af41d5876b2baa069c67f968b01161f643c48ff104a5007e025925b0096016c035968d00720174000801f27225dcca4b8e2b2a2a1a8c026948b01de5714314807903ba52a47c340798306589a00fc05b2b9a012c02d806b2d1a545c01c805d003e0004930807b0d461a94b2696fd009a01e4ae281db00d20eac9c98201083a3e1ca3280cb055a066405383f10c5a1b143cc87d90e7202749ca856b111e03f204ec2512a2e4b8c13d92fc80f75a34a8b8039000256ac03d96fd2f1201e673782f31b6a372c22e83f90351012e02d804b00d7016cae6806b00f24062035c06b2c1a01e480f80a500d600fc02d801f00f205ac04e9773275203042098415092e160c80b87490d6243fa052c05b003e01e442c809d0c6e407c80783ff014a5dfc0dc8fba814b105418c82fc812f00ccbbf8415036901ae00f810100b6573400f815500b6007c00080972ee601ac03c80a5018306d40188fbc814b4e4c078903f275252341f28015007a00ec2a7949d014a40940718256814b0294947409780b6007c03c80972036116c0f283191f75025e078804d002a030c06083ff012e105422d90072efe416a04bc49500d203c421e8097068a57542b78481111221a4ae580331ffd025e24a843d2a0e0b9c0d3856f0902222444c942b10d2572c0199011047a400a03cc08b003d016e02d8295003d016e02d9517003e01e4b7e80911dc63fc47cc407980b636e402d95170012001c00f809701aa5bf434c816100f203e408685a1094a3fc424b8dc11dd904367d48ee506b23e0a07ccf891f4e0a0477540d580b6545c0048007003e025c6d4816900fe1e6c20496e301aa0b5c7f88ee70c6a3b7a06acda904723e9a04bc091003d016ea59801f06a2016c0b4801f0122022c67f8031012e03542f886931d820d5422d83f32b29025e018808b01223b2420094e3271a222c43d8ec7012e001c06ac3910369025e764807f15821a8c2df88f502ce3acc14e83ab25a101e62c4815680b7016c078801f0122022c127804d1d6e00fc760845b062d016e00f835100b6001c00f809101160e441ff81b500f200cc1af8eb680f33af41bd8eb280b7007c1a880f12832007c0358ac10122022c14e8dbf04161a1c1bd8eb706be3aca027d519055e030a00fd25900f2007c025d5cd0011007e03c95cd24b249c4025801f0f361a9403c804f00d24e4c20e842108462bac04b9277094a0a643cd80010e82016cb20839906760e945a7948f02be01340cb810c80b71d0425282990be21e6c06a805b02be2cca02dc15b2a4a28b406d83430ada1a2402d40d5a7ae16845f7826d19b9025e9c9800101e2013400a803d0076571ca8c80c3030e0b3c2438097034d013e025801f0f361a942f8807924921dec1c28745009e034414c84a519c22fd4448826501f23202068c001272603c49d4948d002a00f401d854f1fb6526ca4e8363012f09bc2d0404f803e49243a283850f361dec02586a50be206840278299094a338404b921b21da0a2c1188c9c812f49243a2879b0d4a17c4a4a90a921be0fd4809404f81e240fc026862d002a00eca46950901823f6c1738ce31566135c676401fa4f6007c938927700961a4c03c960d2ee64924000804f04aa025c2ce83210656499a04bc0012c1a1a4c02784a505325dcc9248749012e0344314812d2726046c21080d4825b088c09690b882371f5c3e6839f04ca320206ac05b0f9657a40d3962701ee1ec2068d47b040d025e222975d057213aa027d77324921d2422293932752523420e8421002a00f401d854f24ce4074a4e80970f1649ca00fd27b009601e434980d50532007c025960d009d016e640826719c1013e93b807900961a4c06a804f2726108420e83ab0002016c2ce957f28b21e2c0d1912f217256140a083f11d09016e03c804b0d260354027939308420eac252829900b6) (ReplayFast.packedGroup 6 0x4520a9c4a519ed05360da8f428293114c02e81e10c8611c4990859b287e04640fe84b701bd03662cd815b2b6a50fc06c81a2825b08440c741218422492a08dc2351e2e15fc78f41038af23e9207fc579267d03e60988125221103ce288858b12ed03562c683fb270d03463a480c7842222f205fc43f2de502e610b87fa814f1d2409b80a58422037203fc74106d101de10a8eb880db4174003905a80cf3fe40038ffa80971d2422285c72ae6012c43784192e75012e22295d72ae5011e1fa94a48047137405c401f8e92160c06e4003803e48cc0018db90096011c00f80230d32490c00196fd2a2e5dd421e80070602163c2408889111e221c43488a91102539c86490c3219e0e840814047aa96000a011c01f0612000e001801f2465000e02395cd00fe5834023800300d20804bb9804b087a20bc1e1801f0602008c03381490606490c1d5923b0b3a55fc19280bf02de222407e923880cf4aec0f291fe8047116cafb400380fe583400f8047105e48e4023804b00ce000c00f80232eca0c64866402380ce007c023804b000648c43a4843d04ba42ca001c6a5003e0c04918843d105e0f0c00080f1009a01a401e803b0402523424a854f289a069c2b7859d2eea12044448899285621a4ae58003006601b41af923f2ee2008cabe92b709fa44ea011c74900460bc4945406da3fe47ec13491fc80cf007c02583012462011c417807f0c0a19cc34992430ef6019c03680bf094a33f448486250c5a34846918d2517ea0b8c0bc406d808e20bc03f869300d2034411640678e861d1495d404780fe007c023806d000e1a64921804b00ce5b1c03b8ebb1eba07ac7ab407780da007c03f804b0d32490c0038077007e101c0f38fc501f6502a03bc04700da019cb63801f00fe012c34c9243000e0c04bba808503ce01dc2c7903301f602f47df888701e221cca12804c80cf007c03f804700da012c34c9243000e019c7aa83911eba06d407d80331db20c34791406d808e01fc00f88fb009601b40528f5b014e583403b40a79d7611841ff8d61000207347ab859b09fe029c1278ed926e2219c9c687f110e6222c1f081050bca490c1d582f9039e069c3c591d901ee523c9b082372741029e1ff8f230692163c921869307561dacb5e81e7034e3a1c695820106ad029603f960d0096007c02383ff010a0ac403f807708b60294800824f28163fc49b880c7271a0cd44458105248502961ff83490426163c74392430d2640e2036c04b11f6011c00f80671d763d5423083ff01fa125c0da8889006600c44348f231db20f3c2dd80a480cf012c03f801f00ce40c41ad97970be201da033c0850095011e03f801f00ce001c34c924300da012c21e80a708a2035475d8f5d2e1a03ec44488871db221a443980f101e6175402381eb052e3d5c2cd836281e73c8c9d180331ea2572caf084952d2a57ca06ac04b087a01b400f807f00ce1a64921800703ce0214b8680fb11123efc43493b72919029e025806d003e01fc03386992486001c91880a707223d747aa96491db2054c1bd93cd1de9029e00381e2813b053404d84fb101e54ea036c3ff0139019e00f923100fe000447d8067014e03540798d611d763d6c230806d1e4658347a881cd1eae03e492186a5020a4dcc444958510d218a4a738ed901e24ea452480471216417a07ccebb1ea207347ab803708c2358407c83231db23bd4018937101360474433886d271a21cc3ff888b030903ce55f9231275a02146c986471f7e093407c924281ab029c03388fb003e48c403f80d51d763d6c7aa846100da0dec3a48f231dea09741af8ed881ab035410a8abe81ab021481882b3067901b6918806d20263a1c3a18f5d0d260d52053c3ff00cf23ec00f92310002393c7a992b1275a019c955809d014e490c3a1901323f2191c8628289291a44e424a81210381029e00f8e4f0002191c13190c4813b01fc00f960d2961019e01681390e92019ca2387eb08324de424b852680ff007c919809d003e03cc05395cd014e001c025809d00fe007c7aa839101aa046c003839111fe079479140d58096007c04e80a7000e0e447aa811b003e02740258f55014e001c1c88f59080248c40f28f2306be0dec77a40a78096027403f801f0d46029c1d580d5105e167cb5e876b2baa069c76c968b1fe223f43ec40d5814e012c04e807f003e03fc1ff977300d20efc1008859017e129406a843d1b6e0f3c5a4886f271a15ac445865102a2147491c40ff9d763d6c7aa846101fe046e18c8ed881ff0c940718f56814f027400f80f3014d03e6000826281e720bc79c40a7803e48c4351804b00fe0ffc07990372576118405390cd093a1e1c07f827f2279029e025801f01e640dc23092bb014e0ffc918835f06f644f2079c01f2472007c025923107fe48f42df816701e600fc9d490b281e7007c18d90b2814f012c00f80a701ab40dc95d91ff019711840f240a7803e029c91c40ab8fea3262053c01f00960ffc05385bf2462097c0b388592149029e91891ed2582097c95c409d8096007c17a404ba46e007e00f882f00963cf404892590097007c417804b014e545c0048007013a02acb7e8699021902ae29680a7813a012c08d801e813b02ac025c091003e035400480070096029cb7e85d5013a08943b98a010856032a04ecdb92492082404e40a78a5a)))) (q (q (ReplayFast.packedGroup 6 0x1dc08093a904920e740b2878f2266129434b877b24de0d3c6408ce1172e349c69280730f4a0bda03bc0531e7a057c0b985f107fe3d0c00582330d2e2af41df877b24de31a409f818908c201da0b9c15f0d2a05ca0bcc45b050905ce79e8dbf0292057c02984090a1e01540789133094a33f434b877a82bf3cf40058053072205cc01f93a907fe3d0c0af83191db505ce00583911e7a36fc0a48f3b02bf057c9e6837b1de5057e3a4844104ba3b5a0a4c0531e8504fe0da803100663c9476a93cd02bd04f600081a8825b024c9194053905e014a08ec093044d014e029811d025a00240d6412d9e1e064c049828e82430b14164813d0bba537c0e9411d905e014c08cc00b15f9034e044903c818b022480c40538006166c00080c5007e11bc194805326e6040406983a72cba03bc07b9361034609142fc804903da12dc2b081b302321a2a080c03f0002525ca3e953681a7014c06285f10006166c4179517077e1a5c0698abd02e608cc1988c5c81a73c9c75f8d171ec23ddc7be821108c21d0c20281b880a70314b068003018a00fc2378329057a00042cd805300a2525c0268101074e19ec10b81a30d420df4b5e80d31401040600180c5007e014c02883f1009a525c2378329057a20bc08e814902023dec7be81c3027d047600182bd000220bc27f878b2a6e3cf408282011dae00c47a38fe31e9504160d781d3107e594a029c003018a00fc2378329057a166c417805323da3eb47bb8ee707fe3a1c07d810504023ebc0ed965c80a7014c0624105a3da3eb45458e86818b000c0628695018a4dcc2cd84ff08ea515c00084092b09031600180010b36545c0828121018a0e9c33d82170346059412c82cb140218a400740c5800604842cd882f2a2e13fc0968291018a0af435d91c928ad03160a4839102f23e247bd82d11dd63c0c1ff80370062026c08e80c482f304040bc414982923b6a0bccf6f1ec23df40e183f9027d04b634f8002824304844178f46824318143508605105e5bd401d803d081251ec6ad80030766166c0b281a2820b000c12d817d0a2200ba029c003007e11bc19482bd0b36181402983a72cba55fc0d181650d42037eb5e876b288234ac3a640538b36000c01f846f06520af430283bf00a61a84a8b882f0722000c01f846f06520af422083b300f2037c200975710de21b49c6856b0ffe222c2408f3b006608440f0937f0516078a06fc4411ef611647b08edd1df218cc145812d080a233c2b587fd111e008cb7940798b3655fa029c82f0006110479a8ed51e4e18cc0189371093616fc07d872f10de3cdc100856b0766218c39c95ef0e723c94648832d05521be466f402f81d2000c017805323d201e406f86950006596497a810525b24c4c80987430d2e4d1206fc0030d2a3e6a03cc053000617047a1965924b600cc200960b10de4e342b5888b020a51dc20a869701be01e49424105acb20482029c003105e014c34a8f4681bf041492a40538b3620bc0018605077e014c2e08697081210147a6858f1a09014e302800309fe11d42cd9457057a20bca8b84411daa3c9c75b8f29006238dcb05846110ce4e34439888b2bc2120425780df02f100be0748003005e061c0e7965900a601a481f80f104020fc494181dd1d0e39ac96281f7027e069c2ce92f883bb000cb2c903f07e201a410080f11c2a47840fb813f034e16749134053800659640ee805303ce496c1ff8e872505079e00182110d3e434c96d925501f64b12029d2f526864b64989805283bb000c905922523da42ac07d869f244d073e0018f731f363e0479683490d3e063a0c3c00309fe166c0c380f1057a597435d94570a6647220c3c59b039e07ac0f7882f2a2e07740f38f6f030e36fc74341e783ba20bc1fc81e683df20bc0018ba9077e3ddc3208fad1dce3a1c24d86a104022a2c67b876b20de59720f5c1cf081207741f8882f03cf3cf47438f4a83c7008c78141dd800620bc34f810111b505267b581491ec1073e41780031e6a47b476a8f2701f61a7c79b402f81d2181418d802e83830704796409581e2000c2cd82bd149210243858533129900be30283bf01d2545c0018441005e02542e081c12cb2073c2bb87f5080a129464c8cf7051630720e7d0d921f23f2488b90e083833dcc7cf8ec5222e3e0204ad20b244a0b0c90881c1215500be30283bf01d2545c0018441105e166c0e7960f03ba15dc2028c4103c21a8413b8273005e1e6c5f38cdb18fa078c0f981ef06ba254442d886110561fdc04a80370ca608fa0f1cf6f1fc6061a0f0cedd1dd600cc7f141dd905e1814001820104223534b2e86a103b75af43b5906e839f3c9c79a8eb71e523b540e0c0312c1653342c641a9874e494c0788165035201320dcd793020906ae0e68f3e8353005416041a181d2065e044901e831f160c1724187a0ba02147c441858126060e044901480b700dc22f85e700b60352059c2210b1e1a747a640238136047401180b282f3163c79b417383120844790416f8d3a16820b5c5830b223c520b0c5910b063fd207fc58301fd057e778837b1e59056610f87732e3259746958e4282af001c10f8e20818b10f4a73886710da4e3443987ff1116560c05e405d80ba4e4c0348421018905566db8650820304047a6414981f6495208ac453287e4c842cd84ff00ba11d4a2b81fd0292) (q (ReplayFast.packedGroup 6 0x14c017800906124052017c0890012000c039801e801300bca638009005e00ec03b80a500165964417901f01620a9480b40a58016406203bc00b204100ee01794c70012002c017801f2c1a058c01d80772c1a20bc05280a703ca583493440a781c64842052c2b501c620bc8f4407780ee00ea04bd571021d01deb0684eb2cb2493441780770e9206348f54077a4420844063403ba4ba583492b8441039900be0048f3d1c3a3d1475c801f2c1a11040d5401f8012007c70e8097005e000c01d8a61011220bc2008093014e40c201dc009003e025c0178e1d105e00ea017c0a5005e096c8c48089045d00bea638401014a032c22e802f105e596466882d523c100be065845d077e10040528e1d00ee20bc054805d19a20b5406280f9005d02a622e8401015215cc01782d501a102a622e84012156426c2c082d480ef1004054812f105e01da065c0a51c3a40840449186814b029406594c72cb2493c8f682a5105e49fa069c211093a04dc02540cba98e2164052882f1fe2038c200845d215615e416a40a5a50e531c05240c7a3d61a1c93e40a58b7e1004b2c924d105e216405290ad1aee43ca052c16724f9025e04b801f1c3a2f4204bc097003e38740048441014a3b2416981cd1dce06547c240a5812e007c1ff85bf1c3a00241a684410af21204444886907a60f3c0188495291a3b5a04bc0091e89014e12d800306c1007e00f825b00060b7200fc0091e7a48cc41794c7003d00be3a48106803f497c005801f08ba1184826401f803e1014b2c84410902222492d80a52489007e2c1857925e5002604b8093012e00bc00f80530012060a04bc02f003e000c039d60d01d1014e00181172466024c12880e8803f00bc00f800900a600ec04b807307fe024c004800314c20024053c5bf0b16110404482b3079e21bc9c6856b111618dc0a8409780a600bc00f800901a600ea039c01f005e00240d2403b8076000c574403b800646541ff80f31fd646640eb846105d5007e039802f00a648cc04992330076000c78780a7012e557cbb9919f199a082c00f409780060bb2039c02f00e600240018053057e00240638009012e024c0c180978006032c04580971fcd032e001916501963faa063c0c701a7024c0449030818f000c65840b9800606b2039c02f00e5029e20291b080e704b4001917e8077000c8d78093253100be01d94c70076029cb06807300a600bc07480b904fa031c1ff800b01122adcb2c9016818f0ffc063965923c1031e3a4813100d2080406e40b98016065a017c03b014e5834039825b02fa596401780c7006602e494981b48173031c3a4821107fe02e2063c3ff2cb24784b06807f00163ffc230837b223501fe0ad807f01b65152017c17d014e583401740a780e600ec02980a7018e034c0348db7040208748f094630b064ddc437938d0ad6222c0a840d380d21d2410080d307fe404a069d1ed08020554467938d03ad03460989090818f031c034821d2495031e1ff8db7018a4ddc108886f271a15ac44580c701124612063c00b02c20542062c2c3011245ba03bc4a5061e36dc00581a1007e0134b3c8076814f0efc0398db70076014cb2c80a710b212942c184971a32167436e40b990fa10540f240a7807659640be807300a600bc925803f292e59640ca83bf1b6e12941508077a17647a424d828b193500be12d802e80e700eca63803b00e6029c03b800b2c1a0314074407780ee5964922407facb222aa03bc5830016583403b8441017206fc03f912d279a0bf205cd60d08824de444681e924ad029e039960d0016096c029904b011200ba052c7492856031c8f1407f89320512039c03b00a601cc03f800b014e10140529659017102963a485830016096c0528fef22d2035c23082112f2603f2052c749011204c405280f48173034c8cf40a7a09e02248d8407f80fe00fc9d494972cb2129415080a7080a072c8f690dd02460a2c24c8b1a814f160cb2c800b0882029c7e184610902233405c40a78b0659642208499014e03444448899028a4912053c00b04b6118481e80a701e90346220848080ff59640058409207e160c03f83f9003501fe03b84a508120efc22084811112221ca1588730172126467b8cf500fe16743bd8cfd01a20f8480740d1a5ca29f496140b9a1ba434406890a680ff33dc67a859d0ef65a2467e8cfb0276052a03bc45b08c2411a039c05324b500ee0de80732c1a00ea039cf3d00a601cc01d846f007e0ca409e913302920004005844107fe01dc33d804d292e03bc12283910b06120444488692bf6475a03bcf3d07fe014c039803b08de00fc194813d094a44cc0a483c30016110455e83bf00ee2964437886710da4e342b593791116144c05c8697031e1204209846100fe148205cc39103ca3cd201dc14900e63cf4029803b0d2a04648998dbf001605e41e1844102021a7c0c784811112221c43495fb079e3bac2dd868101723b4208cc13d0a9e5232080cdbf001605e422091330d3e063cb238077a6ee57ec76a403b9b7e0e9c0be830f04b6000420480cf2266129466c80770cf6085c028936716fa2f8c01d81d105361764080947b0d7a0912080c2db036e352c3508cf903be1e6c0fa93bf055501de55e83bf00ed033e078813d296a033a03bd13302a501ce08c8f3d0002014c0af847502e600fc2f883291e86) (ReplayFast.packedGroup 6 0xbc01d80410006014a020c003001257340204053801e00249c88eb48077008c12d8003105e3c2201ac003001e3fa2017c0230122008c12d809300060024ae68f0e8047008c0478009006a4e440178f38806b0024ae68035087a00bc0cd80231eb213bc7914035a46600be011808f00120884007800b1d71008e0118029800645ea011c45f001e00240058221006a008c0148eb503923fd2014c3ff10b20024110800b08be003c01481c91f9203ec34e90728053003c7588ec528a200ea011c023001e002c7f44023801200a410d869d10b20884007800b07fe10f4029802d00465b1c3b9805b220e58447e8402380160024014885904361a740078023081200bc7de805b801e03ec7f890768047008c0044053801e3ac407d8ece8053216402980090442003c00583ff170a10f40148fbb2eae4e34445970d2bfa3f4484a8fca80530024228843d0016003ca738ff110e24e3423e888b2de615bc0ac8ea90c8e00a406c924c80a70024110800f00160ffc5c2843d1d6e5d5c9c6888b2e1a1a74767404f82de597201ac00b0067003c80c4023a8f6546a007c0850116008c00493910066003c00480070d363d72019c02300124e440048007001e3d74469800f0012001c0198f9f0b063dec19c846110b200ec7754033801e0024003806f165600cc0048023001e001c7bd8859005e0422019c0090046086c00780071ef61184123840910b251ec9b38eeb2a0a00c406096c70409003e0448085001d00be001803f08de013419480ef0069003e011806f00124e4405c802300124e4400784610d3600bc1ff804f01d23c6401f849701fa0134019888b01ca3c7c4498110809f00249c8869b07fe086c21f85110d3a21640c79133017e222444588691126538c1e78ee71dda16ec088905f2221003e011806f00124e4405c802300124e44007960d005e00fc003821b00660644029804f00b6115c78c8f17023616a438887831a725ac4af5827880b700240119391007e00cc00393a90219014e78a8fa1275203ec771404f804658340048007043600fc237832902424e447848035809a002410d86491c324ea4a4b96c72a0a0414010801d26c20e740b28279015a519a019c69d001100be004802327223cf2007c02300124e4403786491c32001c07481a504361a6c42c828d08125bd4a3d8b7d26ce0154009803512f20744a8281fb0cf61a7411b86630cb6198401780332d8e0d4c23d807b06ee06ec16c800f0a0a15fc03a8d5080673e040c7805a805f3df47b7858f00b5008e0448085005e008c0bd802f004600241108f0f087a3c1c78b80e908c215e41ff80bd111221a4bab960d1e31008e00480030d36008c21e800900060884027803300ce01b4029814f1e8d01b6004869d0005019e004800304423d12029c3ff087a424c7d7404f8012000c1108f2080833c1c0f28f14805f00bc020800905f63c22020c03f08de0ca4230800900060884027816900460ffc029813d0081014e230804f00460ffc02980330012000c11084610299014e0048003044204fc796404f8012000c110803f08de0ca400384512d8e0af406c8f3d07fe013c79a8f6b1dd63c0c01990b0809f002400182211e7a014c76b8009000608841ff845101b25b1c02740538012000c1108ed501f61a7479b402f805e03a200ac0f1057a4ea415d80152a1100be01780090d36000a027c49b006257ec43687ff1e763bcc14582c6805f0024001822108c210241468023087a00bcb6380cf008344cc34e818f017a2224434937100820f42017c009000e000c1108023087a0a34230806f005e04fc0e08f9a805f000c04a8023001208841468409009e014c0178f3e80a7000c3fa80090442001c79a8eeb1f5a3dac2e1828b0156199460f404f80060024110804f005e0712027c0030012088400380cc805f000c20480950fea166c011843d001208841468461005e035464b91ed1ece0a2c773402f800602cc00440238012000c00fc2211e790026004801f1c3a008c12d800305c1008e011801f1c3a00240449024804700bc00f8e1d1bbe00bc01194c700123d22011c02f0046007c70e8009009e3fe478d917508c2579c01981b523a1013e00f8e1d001259647658461003e0ffc21e80091e6600cc0da8f9d009e02f4444886907a24dc424a8052809f00241d3856f0b1e040c0d181a72afe57547d9816501bd00be00480032335008e0178022807710f4ba7402f8012494400f8e1d07fe160c017841308be116c230812900da019c0ca8fce805f007c1ff8511001249441bd81b5006200cc8ba90af224e03c4b50809f009e4e0c04b4023803e387400480231d9620bc838402388c20024928801f087a0ffc01791d11f3a488c0198023017a222443483d1092a52348d14023803e0ffc21e80090ade03fc2c79349076655fc8ad95d50066468c13a83d10516008c436402f803e0ffc230843d001200bc019803b017a222443483d126e21254029882f1e35014e417948d1dd100ee004802f007620bc6c08f1b057a040a01dc00924a2462c2c7801f0066002441781031f663ba41d99371051601e44368f0100471ffc011402f905e3cca00fd2610013002400f802f015e002400f8e1d1bbd00be00b8002803f007c0488008803f0024047801f005e46440058fee805f007c0528002803f0214004c01f2c1a))) (q (ReplayFast.packedGroup 6 0x40fc1f8948d2752153c1d681a70ade040422283c308da016431987491aee106c27b80b8802b01040be806f003a000cb2c81170442018c096804f2c1a01fc08e8015017a03f41a38102802b125c0238067017200c400a404f820e47b40698104808305f4037801d0c0a21643028003044201a410080408097114402940478422012a022c445008d00ee3028170803b002400e8033006f181400180172c1a1a6c1a58102803b0044004801d0066125c016844d0a2219cc0018859094a00a401f8051009a0fc4072873f1bd60f4434e886d112a448c04b40298006009c20497672dea031c5f1803d0d3a18041a78cf90c1a33ea00ec009002200cc0018859005211bc01f805107e237ac054821b292e013427f859b08a25b1ca82943f11ae007401d402990b2000c0138409018e51ec9b3821b2a0a5b1c05440158c66125c22283c308da016427b815d023e026c00a88471002225c05a402584b6000a00ac44b01d5004601c800300e600240088015000200a401280a0804f022c1a580da804b06543028409004a009c08b83a701e252d406181a70a9e06a40b740278272083c02280270fca02b40114025818e037c0118213006e0092022c44d23e100a6000800900e6004400a80351afe00a4044801701ea0464078803f2c1a525c07980450352013a022c117041e0ccc0948026805300dca65834a804b06040bf40118072000c00480110d36020a008c003002a002401280a5019e071c05484a500520e9c24c813500b200cc1e1840329c65bec968886d10e202fc3ff93792862029c0ad9525159202640388010805304d42268117008a170c0194025838e47b403680670932113409a802900f6100ca71886d0ffe4de4aed8079004a045c1d392d10172056ca92952d033d009603694e310da4de424c80250d3a01da012c06d004a37da014d1ed018e01ea00ac015005206b406c860500b61cfc1a583f12ce6015a014c003002a00a402d86050143044c81f4015807200a4001800101e214cc07b80150141049e1f88fc5007e006ebb3801b07fa036a050c673032a0282064c85700ca2dc2050c45101e214cc06480a1081211ec25d8fc5296a2ad400980c30a5606ec0628432802b5b1c00a40f78ce61a82064c8df27b60322015c8a716e100a601580290006062a015c02b0d3603da089c3f10e7e00ca07bc05b0072020e0808017006500ae015800300b6020c8bd40ad90e604ba015c02b01ee02b401c821f060a1dcc28283a705065c6437c8157056e0a9a056c05b022602b402d80c722fd044e09b80c7006503de039805b014a033c08b820f026604ea015c0730056044c01c821f0ee611441d3971906a6228c1bc819f01ee34ac9dc8df8813b0374017809d0181042e06e80c1004612cc085411380b604f408991b1213a476c24d812707ad04f609b80c701ae049c12580de805701cc015805a8227031c84b8113049646ca063c4031bd500ae0158117027a2ae406380db020e090c24d828b0fd21ff4163413d822e083c83f813b804e00ca09bc0db002e0412020c041019e00c4019412f87fa59c2096c05b015100160028298825300140ba4123800a5bba090c005066d04760028c148237001490c4119800a3a2a08bc005249104460028f94821b00147c94109800a3e5a083c00521d504160029336820700149854101800a49da07fc005238d03f600290ec81f7001494b40f9800a4aca07ac005265103ce002932681df001499640ed800a4c92074c0051f1d038e002933481bf001497640dd800a4ba206dc00525d5036600291ac81af001486b40d5800a399a068c0051cd1033e00290b8819b001487440cb800a43c2063c00522a103160028e30818300148a240bf800a44ba05ec00522a502e60029120816700148a740b1800a4552057c005265d02b600291c48157001491b40a9800a49c2053c00524e502960029274812f001493d4095800a4072049c00524f102460029306811f001486f408b800a4c22044c005260902160028e7c80f700149044079800a485a03bc005243d01d6002916c80e700148f3406d800a4852033c005215101860028f9080b70014174405380c214140b696b48083001493a925924ee100c7f1403b83fe076201cc005230500d600292e68067001492c402f800a4bc2011c00525b9003e0028f7080133d04002c02f011e0104017800f000a0024003905300c6008c05c402f80a6024c017800b000a002400395cd1eb9008e011860507010016002808f004600cc0058003006900ce002808f006600e40024033806600140d880228073024401d4005800a5734004400580a6024c017802304a2016c017800b00ce3d5424b80051eae000c2d1816b1ea257cc18a8a53275e29aa002c05300ce00bc02d809300163d541ff800b007255d440381410009019e4178053005e024c0058f3880b7014c076802e80a700bc020c00b0006008c01ac0e9080e0024003945c805f00d40178184806b00bc01a403b801e000c7f5402f8012003c1108eb88047008c017803b0016023c0018009000e02448ce403b8046003c0048007204d00be011802f0076024c00580030012001cae68f1c8077002c0fc8008805f008c0078009000e3b341108003023a40e2011c0230122008c049802f0046096c001845f0076010402985b91e11014e22f802304b6) (q (ReplayFast.packedGroup 5 0x100ca6380130235003e2c384970022005c00782fe802f041c0959659003a045a008c5870c0a17c400b8011011d005e2c39659022e2adc00b80ce802b02040044005800a021c05580150102001200ac015298e002200ec5870e92185429485bf020d00160028038802f04ac07380310b0e111424b83f5008a185405d886d0e821d2444a8bf703a900560198005001204b424b8015092e0884b2c8117026201cc0238100802b111403a822101fe596431981170e92005a009d573001f21b49bc80b7001d004630a96590e92045a007d659022d00160018005001e1a6c42c40058ce600540078005002605f4037806300221444252801d09ea15c40198497005a086c288869b00521a7401f85a100a231341f880650285007628880cd0d36126434e80af069e16849eb94c901c5004e00180050a22003c00a817d00de004c24b8221002203a42b8869b0d3a04841a785a11a3621642524013803e003a002c01d02fa01bc09680630022003c00a80370006216434e834f0042004c0798c570b4203bc00284a52991004e010800302fa01bc0968063002219cc00e8037001e086c34e834f10b20054009803f00a201341f880e50e7e008c012819d033209e4b5880270f061c440154027889200b4065849b29ce318c43680b10ffe540c9cd402580061a7433980250af61e0c3888d392d62320a012c003007e0134072805107e2086c34e8449005a032c24d94e718c621b405887ff113e540c1a040238006373410d823704f203141ce8042802711440018dcd043619cc23d96f5004e10246a58013007a417c02a81770bae196c01d81bb010a5182010c00f000605f4037812d00c6004410d869d003a00dc42c8449005a005407680e3019a02bc388849b08061b1c433886d10e61ffc44a9671012200fc02680e518c613c4a8180b30ade227c1a0401d804605f4037812d00c6004400780150ce600d406a8003003a086c34d80d70d3a064406d802f0af61e0c3888025007e525c0108773074e1e4406440218006086c34e80d708a2045ca82813300420a8c04e402581a201bc23d810b081201ac0254023802a0372007c00f0006531c001800f2cb2045c031812d0066005402c8101088a125c1e186330e92005c03c857108d1005e2e395730422195a007c025001e58741e1806f002a0164001801701d204b408684f50ae2125c319861108d2219c3a082ff02121a7c0304017800600dc00b80c70209003e07d8083001d00760688289059a065481f80c10ade008c1f88146802b01bc0be801d002a0106a638002802b0004019806f02fa0074031812d092e20bc00196590442045c00a93cd01e2) (ReplayFast.packedGroup 4 0x480070002002c001800500710026000800b0155001e00080332b9a3872000c001012900160468008800300440038101000a004c0018001001a003cb2c8115022e00549e680a900e600cc24b801b008d0056001965900020454054811700e600cc06980ce801f0104002400d801a0064002400d802e005400980050006531c00280030026596408b80a90e92048c00280331b6e003c0068403024e041a007c749001e006e09280be801f36dc0074017800a005c00cc6950005005e0028013002a005c204801b00065964a63903f077e129434b85a127ae1dec68280e11b6e174200bc0050026005423880032726383c01f842108460ca4a4b80a3048a1a5c2d0969b059e17e402480190d161e541494015905e004e00280030012020c002400f892e017a002c039001e004c1108015010e0012009c013002b001c007c087001d001600280f8802702040028110801f003c4178014801f02ac0548033002a003c008c0050125003e037800f0026005c05e801100f9005eb2c809f00ba142ca639383021e0c1c359938b1cb646ea009d659022e04c424b8587016e011c44d938d05fe004c1fa94c70235004e2c39659022e04c43a485290d2a531c6db400f801e0402008c3f50806040cb068104801f125c2c3800f07ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38256 : (runProg 6 (evenMask 217) (s38256,get4 s38256 0) p38256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3910 := (m.poolC true [19] [4, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [42] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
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
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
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
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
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
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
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
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h44 h66 h68 h78 h84 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38256 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3420,Z7083,(R u1 Z3 1)⟩,⟨Z1095,Z4446,Z7510,Z1095⟩,⟨Z1830,(R Z5402 u84 84),Z1830,Z1830⟩,⟨Z2645,Z6356,Z2645,Z2645⟩⟩,⟨⟨(R u8 Z355 8),Z3666,Z7176,(R u8 Z355 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4650,(R (R Z7620 u21 21) u85 85),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2032 u56 56),Z5557,(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u120 Z2836 120),Z6580,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z643,Z3877,Z7289,Z643⟩,⟨Z1477,(R Z5100 u78 78),(R Z7764 u98 98),Z1477⟩,⟨(R u101 Z2307 101),Z5763,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6929,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u8 Z779 8),Z4236,(R (R Z7414 u21 21) u85 85),(R u8 Z779 8)⟩,⟨(R u91 Z1598 91),Z5214,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2444,Z6092,Z2444,Z2444⟩,⟨Z3211,Z7003,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3509,(R (R Z7102 u21 21) u85 85),(R u65 Z31 65)⟩,⟨Z1137,Z4512,Z7552,Z1137⟩,⟨(R u101 Z1891 101),Z5441,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2676,Z6400,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z441 65),Z3750,Z7200,(R u65 Z441 65)⟩,⟨Z1354,Z4700,(R Z7650 u98 98),Z1354⟩,⟨Z2162,Z5631,Z2162,Z2162⟩,⟨(R u120 (R Z2906 u104 104) 120),Z6658,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨Z679,Z4080,(R Z7312 u104 104),Z679⟩,⟨Z1509,(R Z5125 u78 78),Z7794,Z1509⟩,⟨Z2350,Z5805,Z2350,Z2350⟩,⟨(R u57 Z3106 57),(R (R Z6946 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z4284 u84 84),Z7435,(R (R Z825 u72 72) u78 78)⟩,⟨Z1642,Z5310,Z1642,Z1642⟩,⟨(R (R Z2482 u104 104) u108 108),Z6154,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3268,Z7026,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,Z7122,(R u65 Z125 65)⟩,⟨Z1173,Z4560,(R (R Z7576 u21 21) u85 85),Z1173⟩,⟨(R u37 Z1908 37),Z5467,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u101 Z2734 101),(R (R Z6442 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z506 u66 66) u78 78),Z3792,(R Z7228 u98 98),(R (R Z506 u66 66) u78 78)⟩,⟨(R u91 Z1385 91),Z5039,Z7682,(R u91 Z1385 91)⟩,⟨(R Z2221 u108 108),Z5687,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2938 121),Z6892,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z724,(R Z4140 u78 78),Z7347,Z724⟩,⟨Z1533,(R Z5154 u78 78),Z7836,Z1533⟩,⟨Z2388,Z5856,Z2388,Z2388⟩,⟨Z3172,(R (R (R Z6963 u21 21) u85 85) u104 104),Z3172,Z3172⟩⟩,⟨⟨Z901,Z4326,(R Z7462 u104 104),Z901⟩,⟨Z1659,(R Z5333 u84 84),Z1659,Z1659⟩,⟨Z2554,Z6228,Z2554,Z2554⟩,⟨(R u120 Z3299 120),Z7042,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3617,(R Z7146 u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u8 Z1204 8),Z4610,(R (R (R Z7594 u21 21) u85 85) u98 98),(R u8 Z1204 8)⟩,⟨(R u37 Z1962 37),Z5492,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2790 120),(R Z6534 u98 98),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u91 Z558 91),Z3835,Z7259,(R u91 Z558 91)⟩,⟨(R u27 Z1402 27),(R (R Z5081 u78 78) u84 84),(R Z7737 u98 98),(R u27 Z1402 27)⟩,⟨(R u44 Z2239 44),Z5723,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2954 57),(R Z6909 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z758,(R Z4180 u78 78),Z7396,Z758⟩,⟨(R u27 Z1560 27),(R Z5177 u78 78),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2427,Z6056,Z2427,Z2427⟩,⟨Z3195,(R Z6982 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u27 Z954 27),Z4380,(R (R Z7490 u21 21) u85 85),(R u27 Z954 27)⟩,⟨Z1788,(R Z5372 u84 84),Z1788,Z1788⟩,⟨(R Z2592 u98 98),Z6308,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3339,Z7063,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3443,(R Z7087 u104 104),(R u1 Z8 1)⟩,⟨Z1109,Z4464,(R (R Z7523 u98 98) u104 104),Z1109⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5409 u84 84),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2651,Z6366,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z362 8),Z3690,Z7182,(R u8 Z362 8)⟩,⟨Z1318,Z4664,(R (R Z7624 u21 21) u85 85),Z1318⟩,⟨(R u121 Z2096 121),Z5587,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2841 120),Z6596,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R Z665 u78 78),Z3882,(R (R Z7294 u21 21) u85 85),(R Z665 u78 78)⟩,⟨Z1496,(R Z5105 u78 78),(R Z7772 u104 104),Z1496⟩,⟨(R u101 Z2316 101),Z5771,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6933 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4252,(R (R Z7419 u21 21) u85 85),(R u8 Z788 8)⟩,⟨Z1626,Z5220,Z1626,Z1626⟩,⟨Z2449,Z6100,Z2449,Z2449⟩,⟨Z3245,Z7007,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3515,(R (R Z7106 u21 21) u85 85),(R u1 Z40 1)⟩,⟨Z1141,Z4526,Z7558,Z1141⟩,⟨(R u101 Z1895 101),Z5446,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2685 120),(R (R (R Z6410 u21 21) u85 85) u98 98),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z459,Z3756,(R Z7207 u104 104),Z459⟩,⟨Z1358,Z4724,Z7657,Z1358⟩,⟨(R (R Z2167 u98 98) u108 108),Z5661,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u120 (R Z2911 u104 104) 120),Z6684,(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨Z683,Z4096,(R (R Z7320 u21 21) u85 85),Z683⟩,⟨Z1513,(R Z5131 u78 78),(R Z7805 u104 104),Z1513⟩,⟨Z2355,Z5817,Z2355,Z2355⟩,⟨(R u121 Z3136 121),Z6950,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z830,(R Z4292 u84 84),Z7442,Z830⟩,⟨Z1647,(R Z5317 u84 84),Z1647,Z1647⟩,⟨(R (R Z2486 u104 104) u108 108),Z6176,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3276,Z7030,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,(R (R Z7129 u98 98) u104 104),(R u65 Z130 65)⟩,⟨Z1183,Z4578,(R (R (R Z7580 u21 21) u85 85) u104 104),Z1183⟩,⟨(R u37 Z1912 37),Z5472,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2753,(R Z6454 u98 98),Z2753,Z2753⟩⟩,⟨⟨(R (R Z511 u66 66) u78 78),Z3809,Z7233,(R (R Z511 u66 66) u78 78)⟩,⟨(R u91 Z1390 91),(R Z5064 u78 78),(R Z7696 u98 98),(R u91 Z1390 91)⟩,⟨(R u44 Z2226 44),Z5692,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2942 121),Z6897,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z735,(R Z4150 u78 78),(R Z7358 u98 98),Z735⟩,⟨Z1541,(R Z5159 u78 78),Z7841,Z1541⟩,⟨Z2401,Z6032,Z2401,Z2401⟩,⟨Z3178,(R (R Z6968 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨Z909,Z4342,(R Z7466 u104 104),Z909⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5339 u84 84),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2562,(R Z6254 u98 98),Z2562,Z2562⟩,⟨Z3303,Z7047,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z3633,(R Z7150 u104 104),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨Z1212,Z4620,(R (R Z7599 u21 21) u85 85),Z1212⟩,⟨(R u37 Z1972 37),Z5497,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2794 120),(R (R Z6540 u98 98) u104 104),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R Z586 u4 4),Z3858,(R Z7267 u104 104),(R Z586 u4 4)⟩,⟨(R u91 Z1423 91),(R (R Z5086 u78 78) u84 84),(R (R Z7743 u98 98) u104 104),(R u91 Z1423 91)⟩,⟨(R u44 Z2243 44),Z5737,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u121 Z2974 121),Z6914,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z764,(R Z4192 u84 84),(R Z7401 u98 98),Z764⟩,⟨(R u27 Z1570 27),(R Z5182 u78 78),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2432,(R Z6064 u98 98),Z2432,Z2432⟩,⟨Z3199,Z6989,Z3199,Z3199⟩⟩,⟨⟨(R u91 Z980 91),Z4398,(R (R Z7495 u21 21) u85 85),(R u91 Z980 91)⟩,⟨Z1811,(R Z5380 u84 84),Z1811,Z1811⟩,⟨Z2606,(R Z6318 u104 104),Z2606,Z2606⟩,⟨Z3375,(R (R Z7069 u21 21) u85 85),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,Z7092,(R u1 Z18 1)⟩,⟨Z1113,Z4480,Z7533,Z1113⟩,⟨(R u37 Z1878 37),(R Z5417 u84 84),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2661,(R Z6372 u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u8 Z369 8),Z3726,Z7188,(R u8 Z369 8)⟩,⟨Z1331,Z4672,(R Z7633 u98 98),Z1331⟩,⟨(R u121 Z2109 121),Z5602,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 Z2889 120),(R Z6616 u104 104),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z670,Z3890,(R Z7299 u104 104),Z670⟩,⟨Z1501,(R Z5112 u78 78),Z7782,Z1501⟩,⟨Z2329,Z5787,Z2329,Z2329⟩,⟨(R u44 Z3069 44),Z6937,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u8 Z794 8),(R Z4260 u84 84),(R Z7424 u98 98),(R u8 Z794 8)⟩,⟨Z1630,Z5278,Z1630,Z1630⟩,⟨(R u44 Z2453 44),Z6122,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3258,(R Z7012 u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,Z7112,(R u1 Z44 1)⟩,⟨(R Z1145 u85 85),Z4536,(R (R Z7567 u21 21) u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1899 101),Z5452,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2700,(R (R (R Z6420 u21 21) u85 85) u104 104),Z2700,Z2700⟩⟩,⟨⟨Z478,Z3775,Z7213,Z478⟩,⟨(R u27 Z1377 27),Z4732,(R Z7664 u104 104),(R u27 Z1377 27)⟩,⟨(R u44 Z2172 44),Z5671,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2930 121),Z6884,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z687,Z4116,(R (R Z7327 u21 21) u85 85),Z687⟩,⟨Z1517,(R Z5138 u78 78),(R Z7809 u104 104),Z1517⟩,⟨Z2369,Z5841,Z2369,Z2369⟩,⟨(R u121 Z3144 121),Z6955,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4308 u84 84),(R Z7449 u98 98),(R u65 Z866 65)⟩,⟨Z1651,(R Z5321 u84 84),Z1651,Z1651⟩,⟨(R u121 Z2519 121),Z6190,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R Z3290 u56 56),Z7034,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84),Z3593,(R Z7134 u98 98),(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84)⟩,⟨(R Z1195 u85 85),Z4592,(R (R Z7585 u21 21) u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1939 101),Z5478,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2775 u56 56),Z6472,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3814,(R Z7238 u98 98),(R u27 Z531 27)⟩,⟨Z1394,(R Z5070 u78 78),Z7701,Z1394⟩,⟨(R u44 Z2230 44),Z5697,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2946,Z6901,Z2946,Z2946⟩⟩,⟨⟨Z747,(R Z4158 u78 78),(R Z7373 u104 104),Z747⟩,⟨(R Z1549 u78 78),(R Z5164 u78 78),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2407,Z6040,Z2407,Z2407⟩,⟨Z3183,Z6973,Z3183,Z3183⟩⟩,⟨⟨(R (R Z930 u66 66) u84 84),Z4352,Z7476,(R (R Z930 u66 66) u84 84)⟩,⟨Z1734,(R Z5357 u84 84),Z1734,Z1734⟩,⟨Z2567,Z6272,Z2567,Z2567⟩,⟨(R u120 Z3307 120),Z7052,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3641,Z7160,(R u8 Z305 8)⟩,⟨Z1229,Z4626,(R (R (R Z7606 u21 21) u85 85) u104 104),Z1229⟩,⟨(R u101 Z1996 101),Z5507,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2804,(R Z6554 u98 98),Z2804,Z2804⟩⟩,⟨⟨(R u68 Z602 68),Z3862,(R Z7271 u104 104),(R u68 Z602 68)⟩,⟨(R u91 Z1430 91),(R Z5090 u78 78),(R (R Z7747 u98 98) u104 104),(R u91 Z1430 91)⟩,⟨(R u44 Z2249 44),Z5752,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u121 Z2978 121),Z6918,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z771,Z4212,Z7406,Z771⟩,⟨(R u91 Z1584 91),(R Z5191 u78 78),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u44 Z2436 44),(R Z6071 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3203,(R (R Z6993 u98 98) u104 104),Z3203,Z3203⟩⟩,⟨⟨Z1002,Z4416,(R (R Z7499 u21 21) u85 85),Z1002⟩,⟨Z1818,(R Z5384 u84 84),Z1818,Z1818⟩,⟨Z2626,Z6332,Z2626,Z2626⟩,⟨Z3382,Z7073,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,(R (R (R Z7097 u21 21) u85 85) u98 98),(R u65 Z27 65)⟩,⟨Z1133,Z4496,(R Z7542 u104 104),Z1133⟩,⟨(R u37 Z1885 37),Z5429,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2668 u56 56),Z6392,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z406,Z3743,(R Z7194 u104 104),Z406⟩,⟨Z1350,Z4686,(R Z7646 u98 98),Z1350⟩,⟨(R u44 Z2130 44),Z5611,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u120 Z2896 120),(R Z6626 u104 104),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z675,(R Z4060 u84 84),Z7306,Z675⟩,⟨Z1505,(R Z5116 u78 78),Z7786,Z1505⟩,⟨Z2341,Z5796,Z2341,Z2341⟩,⟨(R Z3101 u108 108),Z6942,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z810,(R Z4272 u84 84),Z7430,Z810⟩,⟨Z1635,Z5292,Z1635,Z1635⟩,⟨Z2464,(R Z6138 u104 104),Z2464,Z2464⟩,⟨Z3263,Z7022,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3566,Z7116,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1154,Z4548,(R (R Z7572 u21 21) u85 85),Z1154⟩,⟨(R u101 Z1904 101),Z5463,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u37 Z2714 37),(R (R Z6432 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z484,Z3784,(R (R (R Z7219 u21 21) u85 85) u104 104),Z484⟩,⟨(R u91 Z1381 91),Z5018,Z7674,(R u91 Z1381 91)⟩,⟨Z2214,Z5678,Z2214,Z2214⟩,⟨(R u121 Z2934 121),(R (R Z6888 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z691,(R (R Z4128 u78 78) u84 84),(R Z7335 u104 104),Z691⟩,⟨Z1527,(R Z5148 u78 78),(R Z7813 u104 104),Z1527⟩,⟨(R Z2379 u78 78),Z5851,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3158,(R (R Z6959 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z888,Z4318,Z7456,Z888⟩,⟨Z1655,(R Z5326 u84 84),Z1655,Z1655⟩,⟨Z2537,(R Z6204 u104 104),Z2537,Z2537⟩,⟨Z3294,Z7038,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3613,Z7140,(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1200 u85 85),Z4597,(R (R (R (R Z7589 u21 21) u85 85) u98 98) u104 104),(R Z1200 u85 85)⟩,⟨Z1958,Z5485,Z1958,Z1958⟩,⟨(R Z2779 u56 56),(R Z6496 u98 98),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3823,(R Z7251 u98 98),(R u91 Z548 91)⟩,⟨(R u27 Z1398 27),(R (R Z5076 u78 78) u84 84),Z7719,(R u27 Z1398 27)⟩,⟨(R u44 Z2234 44),Z5708,(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨(R u57 Z2950 57),Z6905,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z753,(R Z4166 u78 78),Z7384,Z753⟩,⟨Z1553,(R Z5172 u78 78),Z1553,Z1553⟩,⟨Z2417,Z6048,Z2417,Z2417⟩,⟨Z3188,Z6978,Z3188,Z3188⟩⟩,⟨⟨(R (R Z935 u66 66) u84 84),Z4364,Z7482,(R (R Z935 u66 66) u84 84)⟩,⟨Z1765,(R Z5366 u84 84),Z1765,Z1765⟩,⟨(R Z2588 u98 98),(R (R Z6298 u21 21) u85 85),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3313,(R Z7058 u98 98),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3647,Z7167,(R Z348 u72 72)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4640,(R (R (R Z7610 u21 21) u85 85) u104 104),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u101 Z2000 101),Z5529,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2829 u56 56),(R Z6566 u98 98),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z614 u108 108),Z3873,Z7281,(R Z614 u108 108)⟩,⟨(R Z1469 u21 21),(R Z5095 u78 78),(R Z7758 u98 98),(R Z1469 u21 21)⟩,⟨(R u37 Z2287 37),Z5756,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2982 121),(R Z6922 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z775,Z4226,Z7410,Z775⟩,⟨(R u91 Z1591 91),(R Z5199 u84 84),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u44 Z2440 44),Z6084,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3207,(R Z6998 u98 98),Z3207,Z3207⟩⟩,⟨⟨(R Z1012 u4 4),Z4432,(R Z7504 u104 104),(R Z1012 u4 4)⟩,⟨(R u44 Z1823 44),(R Z5394 u84 84),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2639,Z6344,Z2639,Z2639⟩,⟨Z3397,Z7079,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3432,Z7084,(R u1 Z4 1)⟩,⟨Z1106,Z4448,(R Z7512 u98 98),Z1106⟩,⟨(R u44 Z1832 44),(R Z5405 u84 84),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2646,Z6358,Z2646,Z2646⟩⟩,⟨⟨(R u8 Z356 8),Z3668,Z7177,(R u8 Z356 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4652,(R (R Z7621 u21 21) u85 85),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2064,Z5569,Z2064,Z2064⟩,⟨(R u120 Z2837 120),Z6586,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z656,Z3879,Z7290,Z656⟩,⟨Z1483,(R Z5101 u78 78),(R Z7765 u98 98),Z1483⟩,⟨(R u101 Z2310 101),Z5765,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6930,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z780,Z4244,(R (R (R Z7415 u21 21) u85 85) u104 104),Z780⟩,⟨Z1606,Z5215,Z1606,Z1606⟩,⟨(R u44 Z2446 44),Z6094,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3219,Z7004,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3510,(R (R Z7103 u21 21) u85 85),(R u65 Z32 65)⟩,⟨Z1138,Z4516,Z7554,Z1138⟩,⟨(R u101 Z1892 101),Z5443,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2678 120),(R (R Z6402 u21 21) u85 85),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u65 Z443 65),Z3752,(R (R Z7202 u21 21) u85 85),(R u65 Z443 65)⟩,⟨Z1355,Z4704,(R Z7652 u104 104),Z1355⟩,⟨(R (R Z2164 u98 98) u108 108),Z5636,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u120 (R Z2908 u104 104) 120),Z6664,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z680,Z4084,Z7314,Z680⟩,⟨Z1510,(R Z5127 u78 78),Z7795,Z1510⟩,⟨Z2351,Z5809,Z2351,Z2351⟩,⟨(R u57 Z3112 57),Z6947,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z4286 u84 84),Z7438,(R (R Z827 u72 72) u78 78)⟩,⟨Z1643,Z5311,Z1643,Z1643⟩,⟨(R (R Z2483 u104 104) u108 108),Z6162,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3270,Z7027,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,Z7124,(R u65 Z126 65)⟩,⟨Z1180,Z4564,(R (R Z7577 u21 21) u85 85),Z1180⟩,⟨(R u37 Z1909 37),Z5468,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u101 Z2738 101),(R (R Z6444 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z507 u66 66) u78 78),Z3793,Z7229,(R (R Z507 u66 66) u78 78)⟩,⟨(R u91 Z1387 91),(R (R Z5057 u78 78) u84 84),(R Z7688 u98 98),(R u91 Z1387 91)⟩,⟨Z2222,Z5688,Z2222,Z2222⟩,⟨(R u121 Z2939 121),(R Z6893 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z726,(R Z4144 u78 78),Z7349,Z726⟩,⟨Z1535,(R Z5155 u78 78),Z7838,Z1535⟩,⟨Z2389,Z5860,Z2389,Z2389⟩,⟨Z3173,(R (R Z6965 u21 21) u85 85),Z3173,Z3173⟩⟩,⟨⟨Z905,Z4328,(R Z7463 u104 104),Z905⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5334 u84 84),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2557,Z6232,Z2557,Z2557⟩,⟨Z3300,(R Z7043 u98 98),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z247,Z3619,(R Z7147 u104 104),Z247⟩,⟨Z1206,Z4612,(R (R (R Z7595 u21 21) u85 85) u98 98),Z1206⟩,⟨(R u37 Z1969 37),Z5493,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2791 120),(R Z6536 u98 98),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨Z560,Z3837,Z7262,Z560⟩,⟨(R u27 Z1403 27),(R (R Z5082 u78 78) u84 84),(R Z7739 u98 98),(R u27 Z1403 27)⟩,⟨(R u44 Z2240 44),Z5730,(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R u57 Z2955 57),Z6911,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z759,(R Z4182 u78 78),(R (R Z7398 u21 21) u85 85),Z759⟩,⟨(R u27 Z1564 27),(R Z5178 u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2429,Z6058,Z2429,Z2429⟩,⟨Z3196,Z6983,Z3196,Z3196⟩⟩,⟨⟨(R u91 Z973 91),Z4384,(R (R (R Z7491 u21 21) u85 85) u98 98),(R u91 Z973 91)⟩,⟨Z1799,(R Z5373 u84 84),Z1799,Z1799⟩,⟨(R Z2593 u98 98),(R Z6312 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3341,Z7064,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3445,Z7089,(R u1 Z9 1)⟩,⟨Z1110,Z4468,(R Z7525 u98 98),Z1110⟩,⟨(R u37 Z1873 37),(R Z5410 u84 84),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2655,(R Z6369 u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u8 Z363 8),Z3691,Z7184,(R u8 Z363 8)⟩,⟨Z1324,Z4666,(R (R Z7625 u21 21) u85 85),Z1324⟩,⟨(R u121 Z2100 121),Z5591,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2858,(R Z6608 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R Z666 u78 78),Z3883,Z7295,(R Z666 u78 78)⟩,⟨(R Z1498 u85 85),(R Z5106 u78 78),(R Z7773 u104 104),(R Z1498 u85 85)⟩,⟨(R u101 Z2317 101),Z5772,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6934,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z789,(R Z4254 u84 84),(R (R Z7420 u21 21) u85 85),Z789⟩,⟨Z1627,Z5221,Z1627,Z1627⟩,⟨Z2450,Z6102,Z2450,Z2450⟩,⟨Z3247,Z7008,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3536,(R Z7108 u98 98),(R u1 Z41 1)⟩,⟨(R Z1142 u85 85),Z4528,Z7559,(R Z1142 u85 85)⟩,⟨(R u101 Z1896 101),Z5447,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2687,(R (R (R Z6412 u21 21) u85 85) u98 98),Z2687,Z2687⟩⟩,⟨⟨Z471,Z3757,Z7209,Z471⟩,⟨(R u27 Z1363 27),Z4726,(R Z7661 u104 104),(R u27 Z1363 27)⟩,⟨(R Z2168 u98 98),Z5663,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2916 57),Z6702,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z684,Z4098,(R (R Z7321 u21 21) u85 85),Z684⟩,⟨Z1514,(R Z5132 u78 78),(R Z7806 u104 104),Z1514⟩,⟨Z2356,Z5820,Z2356,Z2356⟩,⟨(R u121 Z3137 121),(R Z6951 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u1 Z833 1),(R Z4296 u84 84),(R Z7444 u98 98),(R u1 Z833 1)⟩,⟨Z1648,(R Z5318 u84 84),Z1648,Z1648⟩,⟨(R (R Z2487 u104 104) u108 108),Z6178,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3277,Z7031,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3579,(R Z7131 u98 98),(R u68 Z176 68)⟩,⟨Z1184,Z4580,(R (R Z7582 u21 21) u85 85),Z1184⟩,⟨(R u37 Z1913 37),Z5473,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2758,(R Z6456 u98 98),Z2758,Z2758⟩⟩,⟨⟨Z512,Z3810,Z7234,Z512⟩,⟨(R u91 Z1391 91),(R Z5065 u78 78),(R Z7697 u104 104),(R u91 Z1391 91)⟩,⟨(R u44 Z2227 44),Z5693,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2943 121),Z6898,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z737,(R Z4152 u78 78),(R Z7362 u104 104),Z737⟩,⟨Z1544,(R Z5160 u78 78),Z7846,Z1544⟩,⟨Z2403,Z6034,Z2403,Z2403⟩,⟨Z3179,(R (R Z6969 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z914,Z4344,(R Z7467 u104 104),Z914⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5353 u84 84),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2563,(R Z6256 u98 98),Z2563,Z2563⟩,⟨(R u120 Z3304 120),Z7048,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z3635,(R Z7151 u104 104),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨(R u8 Z1213 8),Z4621,(R (R Z7600 u21 21) u85 85),(R u8 Z1213 8)⟩,⟨(R u37 Z1973 37),Z5498,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2795 120),(R Z6548 u98 98),(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨Z592,Z3859,(R Z7268 u104 104),Z592⟩,⟨(R u91 Z1424 91),(R (R Z5087 u78 78) u84 84),(R (R Z7744 u98 98) u104 104),(R u91 Z1424 91)⟩,⟨(R u44 Z2244 44),Z5741,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u121 Z2975 121),Z6915,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z765,Z4196,Z7402,Z765⟩,⟨(R u27 Z1571 27),(R Z5184 u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2433,Z6066,Z2433,Z2433⟩,⟨Z3200,Z6990,Z3200,Z3200⟩⟩,⟨⟨(R u91 Z982 91),Z4400,(R (R Z7496 u21 21) u85 85),(R u91 Z982 91)⟩,⟨Z1813,(R Z5381 u84 84),Z1813,Z1813⟩,⟨Z2616,(R Z6319 u104 104),Z2616,Z2616⟩,⟨Z3376,Z7070,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,Z7093,(R u65 Z24 65)⟩,⟨Z1114,Z4486,Z7537,Z1114⟩,⟨(R u37 Z1879 37),Z5424,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2662,Z6378,Z2662,Z2662⟩⟩,⟨⟨(R u8 Z373 8),Z3727,(R (R Z7189 u21 21) u85 85),(R u8 Z373 8)⟩,⟨Z1344,Z4676,Z7634,Z1344⟩,⟨Z2112,Z5606,Z2112,Z2112⟩,⟨(R u120 Z2890 120),(R Z6618 u104 104),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z672,(R Z3910 u84 84),Z7301,Z672⟩,⟨Z1502,(R Z5113 u78 78),Z7783,Z1502⟩,⟨Z2332,Z5789,Z2332,Z2332⟩,⟨Z3074,(R Z6938 u104 104),Z3074,Z3074⟩⟩,⟨⟨(R u8 Z795 8),(R Z4264 u84 84),(R Z7426 u104 104),(R u8 Z795 8)⟩,⟨Z1631,Z5279,Z1631,Z1631⟩,⟨(R u44 Z2454 44),Z6124,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3259,(R Z7013 u104 104),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3550,Z7113,(R u1 Z45 1)⟩,⟨(R Z1146 u85 85),Z4542,(R (R (R Z7568 u21 21) u85 85) u98 98),(R Z1146 u85 85)⟩,⟨(R u101 Z1901 101),Z5453,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2703 37),(R (R Z6426 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z480,Z3776,(R (R Z7215 u21 21) u85 85),Z480⟩,⟨(R u91 Z1378 91),Z5010,(R Z7665 u104 104),(R u91 Z1378 91)⟩,⟨(R u44 Z2175 44),Z5673,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2931 121),Z6885,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z688,Z4120,(R (R Z7329 u21 21) u85 85),Z688⟩,⟨Z1518,(R Z5139 u78 78),(R Z7810 u104 104),Z1518⟩,⟨Z2376,Z5844,Z2376,Z2376⟩,⟨(R u121 Z3149 121),Z6956,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u65 Z872 65),(R Z4312 u84 84),(R Z7450 u98 98),(R u65 Z872 65)⟩,⟨Z1652,(R Z5322 u84 84),Z1652,Z1652⟩,⟨(R u121 Z2523 121),(R Z6194 u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3291,Z7035,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u84 84),Z3594,(R Z7135 u98 98),(R (R u68 (R Z191 u66 66) 68) u84 84)⟩,⟨(R Z1196 u85 85),Z4593,(R (R Z7586 u21 21) u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1940 101),Z5479,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2776 u56 56),Z6476,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u91 Z541 91),Z3816,Z7242,(R u91 Z541 91)⟩,⟨(R u27 Z1395 27),(R Z5072 u78 78),Z7702,(R u27 Z1395 27)⟩,⟨(R u44 Z2231 44),Z5699,(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨(R u57 Z2947 57),Z6902,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z749,(R Z4160 u78 78),(R Z7374 u104 104),Z749⟩,⟨(R Z1550 u78 78),(R Z5165 u78 78),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2411,Z6042,Z2411,Z2411⟩,⟨Z3184,(R Z6974 u104 104),Z3184,Z3184⟩⟩,⟨⟨(R (R Z932 u66 66) u84 84),Z4358,Z7477,(R (R Z932 u66 66) u84 84)⟩,⟨Z1735,(R Z5358 u84 84),Z1735,Z1735⟩,⟨Z2574,Z6276,Z2574,Z2574⟩,⟨(R u120 Z3308 120),Z7053,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3642,Z7162,(R u8 Z308 8)⟩,⟨(R u120 Z1231 120),Z4628,(R (R (R Z7607 u21 21) u85 85) u104 104),(R u120 Z1231 120)⟩,⟨(R u101 Z1997 101),Z5508,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2806,(R Z6556 u98 98),Z2806,Z2806⟩⟩,⟨⟨Z603,Z3864,Z7278,Z603⟩,⟨(R Z1446 u84 84),(R Z5091 u78 78),(R Z7754 u98 98),(R Z1446 u84 84)⟩,⟨Z2276,Z5753,Z2276,Z2276⟩,⟨(R u121 Z2979 121),(R (R Z6919 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z772,Z4216,Z7407,Z772⟩,⟨(R u91 Z1585 91),(R Z5192 u78 78),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2437,(R Z6072 u104 104),Z2437,Z2437⟩,⟨Z3204,(R Z6995 u98 98),Z3204,Z3204⟩⟩,⟨⟨Z1004,Z4420,(R (R Z7500 u21 21) u85 85),Z1004⟩,⟨Z1819,(R Z5387 u84 84),Z1819,Z1819⟩,⟨Z2627,Z6336,Z2627,Z2627⟩,⟨Z3390,(R Z7074 u104 104),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,(R (R Z7098 u21 21) u85 85),(R u65 Z28 65)⟩,⟨Z1134,Z4502,(R Z7543 u104 104),Z1134⟩,⟨(R u37 Z1888 37),Z5431,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R Z2670 u56 56),Z6394,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u1 Z411 1),Z3745,Z7196,(R u1 Z411 1)⟩,⟨Z1351,Z4688,(R Z7647 u98 98),Z1351⟩,⟨(R u44 Z2132 44),Z5619,(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨(R u120 Z2898 120),(R Z6628 u104 104),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z676,Z4064,(R (R Z7307 u21 21) u85 85),Z676⟩,⟨Z1506,(R Z5118 u78 78),Z7787,Z1506⟩,⟨Z2342,Z5799,Z2342,Z2342⟩,⟨(R Z3102 u108 108),Z6943,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z813,(R Z4276 u84 84),Z7431,Z813⟩,⟨Z1636,Z5295,Z1636,Z1636⟩,⟨Z2465,(R Z6140 u104 104),Z2465,Z2465⟩,⟨Z3264,Z7023,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3568,Z7117,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1158,Z4550,(R (R Z7573 u21 21) u85 85),Z1158⟩,⟨Z1905,Z5464,Z1905,Z1905⟩,⟨(R Z2722 u21 21),(R (R Z6434 u21 21) u85 85),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z485,Z3786,(R (R Z7221 u21 21) u85 85),Z485⟩,⟨(R u91 Z1382 91),Z5023,Z7675,(R u91 Z1382 91)⟩,⟨(R Z2217 u108 108),Z5679,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2935 121),Z6889,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z692,(R Z4130 u78 78),Z7337,Z692⟩,⟨Z1528,(R Z5150 u78 78),(R Z7815 u104 104),Z1528⟩,⟨(R Z2380 u78 78),Z5852,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3160,(R (R Z6960 u21 21) u85 85),Z3160,Z3160⟩⟩,⟨⟨Z894,Z4320,Z7458,Z894⟩,⟨Z1656,(R Z5328 u84 84),Z1656,Z1656⟩,⟨Z2541,Z6210,Z2541,Z2541⟩,⟨(R u120 Z3295 120),Z7039,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3614,Z7142,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1201,Z4598,(R (R (R Z7591 u21 21) u85 85) u98 98),Z1201⟩,⟨(R u37 Z1959 37),Z5487,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2780 120),Z6500,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3824,(R Z7252 u98 98),(R u91 Z554 91)⟩,⟨(R u27 Z1399 27),(R (R Z5077 u78 78) u84 84),Z7721,(R u27 Z1399 27)⟩,⟨(R u44 Z2235 44),Z5711,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2951 57),Z6906,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z754,(R Z4168 u78 78),Z7385,Z754⟩,⟨(R u27 Z1554 27),(R Z5173 u78 78),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2418,(R (R Z6050 u21 21) u85 85),Z2418,Z2418⟩,⟨Z3192,Z6979,Z3192,Z3192⟩⟩,⟨⟨Z936,Z4368,Z7483,Z936⟩,⟨Z1773,(R Z5367 u84 84),Z1773,Z1773⟩,⟨Z2589,(R (R Z6300 u21 21) u85 85),Z2589,Z2589⟩,⟨Z3326,Z7059,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3649,Z7168,(R Z349 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4644,(R (R (R Z7611 u21 21) u85 85) u104 104),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2009 u104 104),Z5542,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R Z2830 u56 56),(R Z6570 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z618,Z3874,Z7282,Z618⟩,⟨Z1470,(R Z5096 u78 78),(R Z7759 u98 98),Z1470⟩,⟨(R u37 Z2290 37),Z5758,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2998,(R Z6924 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z776,Z4228,(R (R Z7411 u21 21) u85 85),Z776⟩,⟨(R u91 Z1592 91),(R Z5201 u84 84),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u44 Z2441 44),Z6086,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3208,(R Z6999 u98 98),Z3208,Z3208⟩⟩,⟨⟨(R Z1013 u4 4),Z4436,Z7506,(R Z1013 u4 4)⟩,⟨Z1824,(R Z5398 u84 84),Z1824,Z1824⟩,⟨Z2641,Z6348,Z2641,Z2641⟩,⟨Z3412,Z7080,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,(R Z7085 u98 98),(R u1 Z5 1)⟩,⟨Z1107,Z4452,(R Z7514 u104 104),Z1107⟩,⟨(R u44 Z1835 44),(R Z5406 u84 84),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2647,(R Z6362 u98 98),Z2647,Z2647⟩⟩,⟨⟨(R u8 Z357 8),Z3670,(R Z7178 u98 98),(R u8 Z357 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4656,(R (R Z7622 u21 21) u85 85),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u57 Z2067 57),Z5570,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2839 120),Z6590,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z657,Z3880,Z7291,Z657⟩,⟨(R Z1494 u85 85),(R Z5103 u78 78),(R Z7770 u104 104),(R Z1494 u85 85)⟩,⟨(R u101 Z2311 101),Z5768,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6931,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4248,(R (R Z7417 u21 21) u85 85),(R u8 Z785 8)⟩,⟨Z1621,Z5216,Z1621,Z1621⟩,⟨(R u44 Z2447 44),Z6096,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3233,Z7005,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3512,(R (R Z7104 u21 21) u85 85),(R u65 Z33 65)⟩,⟨Z1139,Z4520,Z7555,Z1139⟩,⟨(R u101 Z1893 101),Z5444,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2679 120),(R (R Z6404 u21 21) u85 85),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3753,Z7203,(R u65 Z450 65)⟩,⟨Z1356,Z4708,Z7654,Z1356⟩,⟨(R (R Z2165 u98 98) u108 108),Z5641,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u120 (R Z2909 u104 104) 120),Z6666,(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨Z681,Z4088,Z7316,Z681⟩,⟨Z1511,(R Z5128 u78 78),(R Z7803 u104 104),Z1511⟩,⟨Z2353,Z5814,Z2353,Z2353⟩,⟨(R u57 Z3118 57),Z6948,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z828 u72 72),(R Z4288 u84 84),Z7439,(R Z828 u72 72)⟩,⟨Z1644,(R Z5313 u84 84),Z1644,Z1644⟩,⟨(R Z2484 u108 108),Z6166,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3271,Z7028,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,Z7127,(R u65 Z127 65)⟩,⟨Z1181,Z4568,(R (R (R Z7578 u21 21) u85 85) u98 98),Z1181⟩,⟨(R u37 Z1910 37),Z5470,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u101 Z2740 101),(R (R Z6446 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z509 u66 66),Z3794,(R Z7230 u104 104),(R Z509 u66 66)⟩,⟨(R u91 Z1388 91),(R Z5058 u78 78),(R Z7691 u98 98),(R u91 Z1388 91)⟩,⟨(R u44 Z2224 44),Z5690,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2940 121),Z6895,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z728,(R Z4146 u78 78),(R (R Z7354 u98 98) u104 104),Z728⟩,⟨Z1537,(R Z5156 u78 78),Z7839,Z1537⟩,⟨Z2392,Z5861,Z2392,Z2392⟩,⟨Z3174,(R (R Z6966 u21 21) u85 85),Z3174,Z3174⟩⟩,⟨⟨Z906,Z4334,(R Z7464 u104 104),Z906⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5337 u84 84),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2558,Z6236,Z2558,Z2558⟩,⟨(R u120 Z3301 120),Z7044,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3620,(R Z7148 u104 104),(R u8 Z261 8)⟩,⟨(R u8 Z1207 8),Z4614,(R (R (R Z7596 u21 21) u85 85) u98 98),(R u8 Z1207 8)⟩,⟨(R u37 Z1970 37),Z5494,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2792 120),(R (R Z6537 u98 98) u104 104),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z565,Z3841,Z7263,Z565⟩,⟨(R u27 Z1404 27),(R (R Z5083 u78 78) u84 84),(R Z7740 u98 98),(R u27 Z1404 27)⟩,⟨(R u44 Z2241 44),Z5735,(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R u57 Z2956 57),Z6912,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z760,(R Z4184 u78 78),Z7399,Z760⟩,⟨(R u27 Z1565 27),(R Z5180 u78 78),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2430,Z6060,Z2430,Z2430⟩,⟨Z3197,Z6986,Z3197,Z3197⟩⟩,⟨⟨(R u91 Z977 91),Z4388,(R (R Z7492 u21 21) u85 85),(R u91 Z977 91)⟩,⟨Z1800,(R Z5375 u84 84),Z1800,Z1800⟩,⟨Z2594,Z6316,Z2594,Z2594⟩,⟨Z3372,Z7067,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,Z7090,(R u1 Z15 1)⟩,⟨Z1111,Z4472,(R Z7526 u98 98),Z1111⟩,⟨(R u37 Z1875 37),(R Z5411 u84 84),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2656,(R Z6370 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u8 Z367 8),Z3692,Z7185,(R u8 Z367 8)⟩,⟨Z1329,Z4668,(R (R Z7630 u21 21) u85 85),Z1329⟩,⟨(R u121 Z2102 121),Z5596,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2886 120),(R Z6612 u104 104),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R Z668 u78 78),Z3885,Z7296,(R Z668 u78 78)⟩,⟨(R Z1499 u85 85),(R Z5108 u78 78),(R Z7774 u104 104),(R Z1499 u85 85)⟩,⟨(R u101 Z2320 101),Z5781,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3052,Z6935,Z3052,Z3052⟩⟩,⟨⟨(R u8 Z791 8),(R Z4256 u84 84),(R (R Z7421 u21 21) u85 85),(R u8 Z791 8)⟩,⟨Z1628,Z5249,Z1628,Z1628⟩,⟨Z2451,Z6114,Z2451,Z2451⟩,⟨Z3251,(R Z7010 u104 104),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3538,Z7109,(R u1 Z42 1)⟩,⟨(R Z1143 u85 85),Z4530,Z7560,(R Z1143 u85 85)⟩,⟨(R u101 Z1897 101),Z5449,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 Z2690 120),(R (R Z6414 u21 21) u85 85),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z472,Z3762,Z7210,Z472⟩,⟨(R u27 Z1364 27),Z4728,(R Z7662 u104 104),(R u27 Z1364 27)⟩,⟨(R (R Z2169 u98 98) u108 108),Z5667,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2923 57),Z6704,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z685,Z4104,(R (R (R Z7322 u21 21) u85 85) u98 98),Z685⟩,⟨Z1515,(R Z5135 u78 78),(R Z7807 u104 104),Z1515⟩,⟨Z2366,Z5821,Z2366,Z2366⟩,⟨(R u121 Z3138 121),Z6953,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u1 Z840 1),(R Z4302 u84 84),(R (R Z7445 u98 98) u104 104),(R u1 Z840 1)⟩,⟨Z1649,(R Z5319 u84 84),Z1649,Z1649⟩,⟨(R u57 Z2490 57),Z6180,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3280,Z7032,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84),Z3589,(R Z7132 u98 98),(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84)⟩,⟨Z1193,Z4584,(R (R Z7583 u21 21) u85 85),Z1193⟩,⟨(R u37 Z1914 37),Z5474,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2771,(R Z6462 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u27 Z518 27),Z3811,Z7235,(R u27 Z518 27)⟩,⟨(R u91 Z1392 91),(R Z5066 u78 78),Z7699,(R u91 Z1392 91)⟩,⟨(R u44 Z2228 44),Z5695,(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨(R u121 Z2944 121),Z6899,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z739,(R Z4154 u78 78),(R Z7371 u104 104),Z739⟩,⟨(R Z1547 u78 78),(R Z5162 u78 78),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2404,Z6036,Z2404,Z2404⟩,⟨Z3180,(R (R Z6970 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z918,Z4346,Z7474,Z918⟩,⟨Z1726,(R Z5354 u84 84),Z1726,Z1726⟩,⟨Z2564,(R Z6262 u104 104),Z2564,Z2564⟩,⟨(R u120 Z3305 120),Z7049,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z3637,Z7158,(R (R Z296 u66 66) u72 72)⟩,⟨(R u8 Z1218 8),Z4622,(R (R Z7602 u21 21) u85 85),(R u8 Z1218 8)⟩,⟨(R u37 Z1974 37),Z5500,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2796,(R Z6550 u98 98),Z2796,Z2796⟩⟩,⟨⟨(R u68 Z593 68),Z3860,(R Z7269 u104 104),(R u68 Z593 68)⟩,⟨(R u91 Z1426 91),(R Z5088 u78 78),(R (R Z7745 u98 98) u104 104),(R u91 Z1426 91)⟩,⟨(R u44 Z2245 44),Z5750,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u121 Z2976 121),Z6916,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z768,Z4204,(R Z7403 u104 104),Z768⟩,⟨(R u27 Z1572 27),(R Z5186 u78 78),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2434,Z6068,Z2434,Z2434⟩,⟨Z3201,Z6991,Z3201,Z3201⟩⟩,⟨⟨(R Z985 u84 84),Z4404,(R (R Z7497 u21 21) u85 85),(R Z985 u84 84)⟩,⟨Z1814,(R Z5382 u84 84),Z1814,Z1814⟩,⟨Z2618,(R Z6320 u104 104),Z2618,Z2618⟩,⟨Z3378,Z7071,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R (R Z7095 u21 21) u85 85),(R u65 Z25 65)⟩,⟨Z1115,Z4488,(R Z7540 u104 104),Z1115⟩,⟨(R u37 Z1880 37),Z5425,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2663,Z6380,Z2663,Z2663⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3729,Z7191,(R u8 (R Z374 u4 4) 8)⟩,⟨Z1345,Z4682,(R Z7643 u98 98),Z1345⟩,⟨Z2117,Z5608,Z2117,Z2117⟩,⟨(R u120 Z2892 120),(R Z6620 u104 104),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z673,Z3942,Z7303,Z673⟩,⟨Z1503,(R Z5114 u78 78),Z7784,Z1503⟩,⟨Z2336,Z5790,Z2336,Z2336⟩,⟨(R Z3099 u108 108),Z6940,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u8 Z797 8),(R Z4268 u84 84),Z7428,(R u8 Z797 8)⟩,⟨Z1632,Z5282,Z1632,Z1632⟩,⟨Z2455,(R Z6130 u98 98),Z2455,Z2455⟩,⟨Z3260,(R Z7014 u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z88,Z3563,Z7114,Z88⟩,⟨Z1147,Z4544,(R (R Z7569 u21 21) u85 85),Z1147⟩,⟨(R u101 Z1902 101),Z5461,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u37 Z2706 37),(R (R Z6428 u21 21) u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z481,Z3780,(R (R Z7216 u21 21) u85 85),Z481⟩,⟨(R u91 Z1379 91),Z5013,(R Z7666 u104 104),(R u91 Z1379 91)⟩,⟨Z2181,Z5674,Z2181,Z2181⟩,⟨(R u121 Z2932 121),Z6886,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z689,(R Z4124 u78 78),(R (R Z7330 u21 21) u85 85),Z689⟩,⟨Z1519,(R Z5141 u78 78),(R Z7811 u104 104),Z1519⟩,⟨(R Z2377 u78 78),Z5845,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u121 Z3150 121),Z6957,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4314,(R Z7453 u104 104),(R Z878 u85 85)⟩,⟨Z1653,(R Z5324 u84 84),Z1653,Z1653⟩,⟨(R u121 Z2525 121),(R Z6196 u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u120 Z3292 120),Z7036,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84),Z3595,(R Z7137 u104 104),(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84)⟩,⟨(R Z1197 u85 85),Z4594,(R (R Z7587 u21 21) u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1941 101),Z5480,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2777 u56 56),Z6480,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3818,(R Z7248 u98 98),(R u91 Z544 91)⟩,⟨(R u27 Z1396 27),(R (R Z5073 u78 78) u84 84),Z7703,(R u27 Z1396 27)⟩,⟨(R u44 Z2232 44),Z5700,(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨(R u57 Z2948 57),Z6903,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z751,(R Z4162 u78 78),(R Z7376 u104 104),Z751⟩,⟨(R Z1551 u78 78),(R Z5169 u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2414,Z6044,Z2414,Z2414⟩,⟨Z3186,Z6976,Z3186,Z3186⟩⟩,⟨⟨(R (R Z933 u66 66) u84 84),Z4360,Z7478,(R (R Z933 u66 66) u84 84)⟩,⟨Z1736,(R Z5360 u84 84),Z1736,Z1736⟩,⟨Z2580,Z6294,Z2580,Z2580⟩,⟨Z3309,Z7056,Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z326,Z3644,Z7163,Z326⟩,⟨(R u120 Z1236 120),Z4632,(R (R (R Z7608 u21 21) u85 85) u104 104),(R u120 Z1236 120)⟩,⟨(R u101 Z1998 101),Z5514,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2817,(R Z6560 u98 98),Z2817,Z2817⟩⟩,⟨⟨(R u68 Z605 68),Z3866,Z7279,(R u68 Z605 68)⟩,⟨Z1457,(R Z5092 u78 78),(R Z7755 u98 98),Z1457⟩,⟨(R u37 Z2278 37),Z5754,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2980 121),Z6920,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z773,Z4220,Z7408,Z773⟩,⟨(R u91 Z1586 91),(R Z5193 u84 84),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2438,Z6080,Z2438,Z2438⟩,⟨Z3205,(R Z6996 u98 98),Z3205,Z3205⟩⟩,⟨⟨(R Z1010 u4 4),Z4424,(R Z7502 u98 98),(R Z1010 u4 4)⟩,⟨(R u44 Z1820 44),(R Z5388 u84 84),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2630,Z6340,Z2630,Z2630⟩,⟨Z3394,Z7076,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3495,(R (R (R Z7099 u21 21) u85 85) u104 104),(R u65 Z29 65)⟩,⟨Z1135,Z4504,(R Z7544 u104 104),Z1135⟩,⟨(R u101 Z1889 101),Z5432,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2673 u56 56),Z6396,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3746,Z7198,(R u65 Z434 65)⟩,⟨Z1352,Z4690,(R Z7648 u98 98),Z1352⟩,⟨Z2135,Z5623,Z2135,Z2135⟩,⟨(R u120 Z2900 120),Z6654,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z677,Z4072,Z7308,Z677⟩,⟨Z1507,(R Z5120 u78 78),Z7788,Z1507⟩,⟨Z2345,Z5800,Z2345,Z2345⟩,⟨(R Z3103 u108 108),Z6944,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z822,(R Z4278 u84 84),Z7432,Z822⟩,⟨Z1640,Z5296,Z1640,Z1640⟩,⟨Z2471,Z6146,Z2471,Z2471⟩,⟨Z3265,Z7024,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3569,(R Z7118 u98 98),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1169 u21 21),Z4552,(R (R Z7574 u21 21) u85 85),(R Z1169 u21 21)⟩,⟨(R u37 Z1906 37),Z5465,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u101 Z2729 101),(R (R Z6438 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z488,Z3787,(R (R Z7224 u21 21) u85 85),Z488⟩,⟨(R u91 Z1383 91),Z5029,Z7678,(R u91 Z1383 91)⟩,⟨(R Z2219 u108 108),Z5680,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2936 121),Z6890,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z694,(R Z4132 u78 78),Z7340,Z694⟩,⟨Z1530,(R Z5151 u78 78),Z7833,Z1530⟩,⟨(R Z2381 u78 78),Z5854,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3166,(R (R (R Z6961 u21 21) u85 85) u98 98),Z3166,Z3166⟩⟩,⟨⟨Z896,Z4322,Z7459,Z896⟩,⟨Z1657,(R Z5330 u84 84),Z1657,Z1657⟩,⟨Z2547,Z6218,Z2547,Z2547⟩,⟨Z3297,(R (R Z7040 u21 21) u85 85),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3615,Z7143,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1202,Z4600,(R (R (R Z7592 u21 21) u85 85) u98 98),Z1202⟩,⟨(R u37 Z1960 37),Z5488,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2781 120),Z6512,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u91 Z555 91),Z3830,(R Z7253 u98 98),(R u91 Z555 91)⟩,⟨(R u27 Z1400 27),(R (R Z5078 u78 78) u84 84),(R (R Z7733 u98 98) u104 104),(R u27 Z1400 27)⟩,⟨(R u44 Z2236 44),Z5718,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2952 57),(R Z6907 u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z755,(R Z4170 u78 78),Z7387,Z755⟩,⟨(R u27 Z1558 27),(R Z5175 u78 78),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2420,(R (R Z6052 u21 21) u85 85),Z2420,Z2420⟩,⟨Z3193,Z6980,Z3193,Z3193⟩⟩,⟨⟨(R u27 Z941 27),Z4372,Z7486,(R u27 Z941 27)⟩,⟨Z1786,(R Z5368 u84 84),Z1786,Z1786⟩,⟨(R Z2590 u98 98),Z6304,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3327,(R Z7060 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3661,Z7173,(R Z350 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4646,(R (R Z7618 u21 21) u85 85),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u8 Z2020 8),Z5545,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R u120 Z2833 120),(R Z6572 u104 104),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z621,Z3875,Z7286,Z621⟩,⟨(R Z1473 u21 21),(R Z5097 u78 78),(R Z7761 u98 98),(R Z1473 u21 21)⟩,⟨(R u37 Z2291 37),Z5759,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6926,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z777,Z4230,(R (R Z7412 u21 21) u85 85),Z777⟩,⟨(R u91 Z1596 91),(R Z5205 u84 84),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u44 Z2442 44),Z6088,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3209,(R Z7000 u98 98),Z3209,Z3209⟩⟩,⟨⟨(R Z1014 u4 4),Z4440,Z7507,(R Z1014 u4 4)⟩,⟨(R u44 Z1826 44),(R Z5400 u84 84),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2642,(R (R Z6350 u21 21) u85 85),Z2642,Z2642⟩,⟨Z3415,Z7081,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,Z7086,(R u1 Z6 1)⟩,⟨Z1108,Z4460,Z7516,Z1108⟩,⟨(R u68 Z1854 68),(R Z5407 u84 84),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2649,(R Z6364 u98 98),Z2649,Z2649⟩⟩,⟨⟨(R u8 Z361 8),Z3689,(R Z7180 u104 104),(R u8 Z361 8)⟩,⟨Z1307,Z4662,(R (R Z7623 u21 21) u85 85),Z1307⟩,⟨(R u121 Z2093 121),Z5574,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2840 120),Z6592,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z660,Z3881,Z7293,Z660⟩,⟨(R Z1495 u85 85),(R Z5104 u78 78),(R Z7771 u104 104),(R Z1495 u85 85)⟩,⟨(R u101 Z2313 101),Z5769,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6932,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4250,(R (R Z7418 u21 21) u85 85),(R u8 Z786 8)⟩,⟨Z1622,Z5219,Z1622,Z1622⟩,⟨(R u44 Z2448 44),Z6098,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3234,Z7006,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3514,(R (R Z7105 u21 21) u85 85),(R (R u65 Z34 65) u66 66)⟩,⟨Z1140,Z4524,Z7556,Z1140⟩,⟨(R u101 Z1894 101),Z5445,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2684 120),(R (R Z6406 u21 21) u85 85),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z455,Z3754,(R Z7205 u98 98),Z455⟩,⟨Z1357,Z4722,Z7655,Z1357⟩,⟨(R Z2166 u108 108),Z5656,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u120 (R Z2910 u104 104) 120),Z6680,(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨Z682,Z4092,Z7317,Z682⟩,⟨Z1512,(R Z5129 u78 78),(R Z7804 u104 104),Z1512⟩,⟨Z2354,Z5816,Z2354,Z2354⟩,⟨(R u121 Z3132 121),(R Z6949 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z4290 u84 84),Z7440,(R (R Z829 u72 72) u78 78)⟩,⟨Z1646,(R Z5315 u84 84),Z1646,Z1646⟩,⟨(R Z2485 u104 104),Z6168,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3274,Z7029,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3577,(R Z7128 u98 98),(R u65 Z129 65)⟩,⟨Z1182,Z4572,(R (R Z7579 u21 21) u85 85),Z1182⟩,⟨(R u37 Z1911 37),Z5471,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R Z2748 u85 85),(R (R Z6448 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z3799,Z7232,(R (R Z510 u66 66) u78 78)⟩,⟨(R u91 Z1389 91),(R Z5063 u78 78),(R Z7693 u98 98),(R u91 Z1389 91)⟩,⟨(R u44 Z2225 44),Z5691,(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨(R u121 Z2941 121),Z6896,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z729,(R Z4148 u78 78),(R Z7356 u98 98),Z729⟩,⟨Z1539,(R Z5158 u78 78),Z7840,Z1539⟩,⟨Z2394,Z6030,Z2394,Z2394⟩,⟨Z3176,(R (R Z6967 u21 21) u85 85),Z3176,Z3176⟩⟩,⟨⟨Z908,Z4336,(R Z7465 u104 104),Z908⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5338 u84 84),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2560,Z6252,Z2560,Z2560⟩,⟨Z3302,(R Z7045 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z272,Z3632,(R Z7149 u104 104),Z272⟩,⟨(R u8 Z1209 8),Z4616,(R (R (R Z7597 u21 21) u85 85) u104 104),(R u8 Z1209 8)⟩,⟨(R u37 Z1971 37),Z5496,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2793 120),(R (R Z6538 u98 98) u104 104),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u44 Z578 44),Z3854,(R Z7266 u104 104),(R u44 Z578 44)⟩,⟨(R u91 Z1421 91),(R (R Z5085 u78 78) u84 84),(R (R Z7742 u98 98) u104 104),(R u91 Z1421 91)⟩,⟨(R u44 Z2242 44),Z5736,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2973 121),Z6913,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z761,(R Z4188 u78 78),Z7400,Z761⟩,⟨(R u27 Z1566 27),(R Z5181 u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2431,(R Z6062 u98 98),Z2431,Z2431⟩,⟨Z3198,Z6988,Z3198,Z3198⟩⟩,⟨⟨(R u91 Z979 91),Z4396,(R (R (R Z7493 u21 21) u85 85) u104 104),(R u91 Z979 91)⟩,⟨Z1801,(R Z5376 u84 84),Z1801,Z1801⟩,⟨Z2600,(R Z6317 u104 104),Z2600,Z2600⟩,⟨Z3373,Z7068,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3449,Z7091,(R u1 Z16 1)⟩,⟨Z1112,Z4476,(R Z7531 u104 104),Z1112⟩,⟨(R u37 Z1876 37),(R Z5415 u84 84),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2657,(R Z6371 u104 104),Z2657,Z2657⟩⟩,⟨⟨(R u8 Z368 8),Z3694,Z7187,(R u8 Z368 8)⟩,⟨Z1330,Z4670,(R (R Z7632 u21 21) u85 85),Z1330⟩,⟨(R u121 Z2106 121),Z5601,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2887 120),(R Z6614 u104 104),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z669 u78 78),Z3886,(R Z7297 u98 98),(R Z669 u78 78)⟩,⟨Z1500,(R Z5109 u78 78),(R Z7775 u104 104),Z1500⟩,⟨(R u101 Z2322 101),Z5786,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u44 Z3066 44),(R Z6936 u98 98),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u8 Z792 8),(R Z4258 u84 84),(R (R Z7422 u21 21) u85 85),(R u8 Z792 8)⟩,⟨Z1629,Z5251,Z1629,Z1629⟩,⟨(R u44 Z2452 44),(R (R Z6118 u21 21) u85 85),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3257,(R Z7011 u104 104),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3539,(R Z7110 u104 104),(R u1 Z43 1)⟩,⟨(R Z1144 u85 85),Z4532,Z7564,(R Z1144 u85 85)⟩,⟨(R u101 Z1898 101),Z5451,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2697 u84 84),(R (R (R Z6418 u21 21) u85 85) u104 104),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z475,Z3763,Z7212,Z475⟩,⟨(R u27 Z1374 27),Z4730,(R Z7663 u104 104),(R u27 Z1374 27)⟩,⟨Z2170,Z5669,Z2170,Z2170⟩,⟨(R u57 Z2929 57),Z6708,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z686,Z4112,(R (R (R Z7324 u21 21) u85 85) u104 104),Z686⟩,⟨Z1516,(R Z5136 u78 78),(R Z7808 u104 104),Z1516⟩,⟨Z2367,Z5840,Z2367,Z2367⟩,⟨(R u121 Z3143 121),Z6954,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4304 u84 84),(R Z7447 u98 98),(R u65 Z859 65)⟩,⟨Z1650,(R Z5320 u84 84),Z1650,Z1650⟩,⟨(R u121 Z2516 121),(R (R Z6182 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3283,Z7033,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3591,(R Z7133 u98 98),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1194,Z4588,(R (R Z7584 u21 21) u85 85),Z1194⟩,⟨(R u37 Z1915 37),Z5475,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2774 u56 56),(R Z6464 u104 104),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3813,Z7236,(R u27 Z522 27)⟩,⟨(R u91 Z1393 91),(R Z5067 u78 78),Z7700,(R u91 Z1393 91)⟩,⟨(R u44 Z2229 44),Z5696,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2945 121),Z6900,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z745,(R Z4156 u78 78),(R Z7372 u104 104),Z745⟩,⟨Z1548,(R Z5163 u78 78),Z1548,Z1548⟩,⟨Z2406,Z6038,Z2406,Z2406⟩,⟨Z3181,(R Z6972 u98 98),Z3181,Z3181⟩⟩,⟨⟨Z927,Z4348,Z7475,Z927⟩,⟨Z1733,(R Z5356 u84 84),Z1733,Z1733⟩,⟨Z2565,(R Z6264 u104 104),Z2565,Z2565⟩,⟨Z3306,Z7050,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z300,Z3639,Z7159,Z300⟩,⟨(R Z1223 u56 56),Z4624,(R (R Z7603 u21 21) u85 85),(R Z1223 u56 56)⟩,⟨(R u101 Z1995 101),Z5506,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2797,(R Z6552 u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u68 Z596 68),Z3861,(R Z7270 u104 104),(R u68 Z596 68)⟩,⟨(R u91 Z1427 91),(R Z5089 u78 78),(R (R Z7746 u98 98) u104 104),(R u91 Z1427 91)⟩,⟨(R u44 Z2247 44),Z5751,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u121 Z2977 121),Z6917,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z770,Z4206,Z7405,Z770⟩,⟨(R u91 Z1580 91),(R Z5190 u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2435,(R Z6070 u104 104),Z2435,Z2435⟩,⟨Z3202,(R Z6992 u98 98),Z3202,Z3202⟩⟩,⟨⟨Z993,Z4412,(R (R Z7498 u21 21) u85 85),Z993⟩,⟨Z1817,(R Z5383 u84 84),Z1817,Z1817⟩,⟨Z2620,Z6328,Z2620,Z2620⟩,⟨Z3380,(R Z7072 u98 98),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R (R Z7096 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z1132,Z4490,(R Z7541 u104 104),Z1132⟩,⟨(R u37 Z1881 37),Z5428,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2667,Z6390,Z2667,Z2667⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),Z3742,(R Z7192 u98 98),(R u8 (R Z378 u4 4) 8)⟩,⟨Z1347,Z4684,(R (R Z7644 u98 98) u104 104),Z1347⟩,⟨(R u44 Z2128 44),Z5610,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u120 Z2894 120),(R Z6624 u104 104),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z674,(R Z4052 u78 78),Z7304,Z674⟩,⟨Z1504,(R Z5115 u78 78),Z7785,Z1504⟩,⟨Z2339,Z5793,Z2339,Z2339⟩,⟨Z3100,Z6941,Z3100,Z3100⟩⟩,⟨⟨Z809,(R Z4270 u84 84),Z7429,Z809⟩,⟨Z1634,Z5283,Z1634,Z1634⟩,⟨Z2459,Z6134,Z2459,Z2459⟩,⟨Z3262,(R Z7015 u104 104),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3564,Z7115,(R u1 Z101 1)⟩,⟨Z1148,Z4546,(R (R (R Z7570 u21 21) u85 85) u104 104),Z1148⟩,⟨(R u101 Z1903 101),Z5462,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u37 Z2708 37),(R (R Z6430 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z483,Z3783,(R (R (R Z7217 u21 21) u85 85) u98 98),Z483⟩,⟨(R u91 Z1380 91),Z5014,Z7673,(R u91 Z1380 91)⟩,⟨Z2207,Z5677,Z2207,Z2207⟩,⟨(R u121 Z2933 121),Z6887,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z690,(R (R Z4126 u78 78) u84 84),Z7334,Z690⟩,⟨Z1520,(R Z5146 u78 78),(R Z7812 u104 104),Z1520⟩,⟨(R Z2378 u78 78),Z5850,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3155,Z6958,Z3155,Z3155⟩⟩,⟨⟨Z883,Z4316,Z7455,Z883⟩,⟨Z1654,(R Z5325 u84 84),Z1654,Z1654⟩,⟨(R u121 Z2529 121),(R Z6202 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3293,Z7037,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3596,Z7139,(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1198 u85 85),Z4596,(R (R (R Z7588 u21 21) u85 85) u98 98),(R Z1198 u85 85)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5481,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2778,(R Z6494 u98 98),Z2778,Z2778⟩⟩,⟨⟨(R u91 Z546 91),Z3822,(R (R Z7249 u98 98) u104 104),(R u91 Z546 91)⟩,⟨(R u27 Z1397 27),(R (R Z5074 u78 78) u84 84),Z7704,(R u27 Z1397 27)⟩,⟨(R u44 Z2233 44),Z5705,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2949 57),(R (R Z6904 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z752,(R Z4164 u78 78),Z7383,Z752⟩,⟨(R Z1552 u78 78),(R Z5171 u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2415,Z6046,Z2415,Z2415⟩,⟨Z3187,Z6977,Z3187,Z3187⟩⟩,⟨⟨(R Z934 u66 66),Z4362,Z7481,(R Z934 u66 66)⟩,⟨Z1737,(R Z5361 u84 84),Z1737,Z1737⟩,⟨Z2585,Z6296,Z2585,Z2585⟩,⟨(R u120 Z3310 120),Z7057,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3645,Z7166,(R Z347 u72 72)⟩,⟨(R u120 Z1242 120),Z4638,(R (R (R Z7609 u21 21) u85 85) u104 104),(R u120 Z1242 120)⟩,⟨(R u101 Z1999 101),Z5525,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2824,(R Z6562 u98 98),Z2824,Z2824⟩⟩,⟨⟨(R u68 Z608 68),Z3868,Z7280,(R u68 Z608 68)⟩,⟨(R Z1468 u21 21),(R Z5093 u78 78),(R Z7756 u98 98),(R Z1468 u21 21)⟩,⟨(R u37 Z2285 37),Z5755,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2981 121),Z6921,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z774,Z4222,Z7409,Z774⟩,⟨(R u91 Z1590 91),(R Z5194 u84 84),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2439,Z6082,Z2439,Z2439⟩,⟨Z3206,(R Z6997 u98 98),Z3206,Z3206⟩⟩,⟨⟨Z1011,Z4428,Z7503,Z1011⟩,⟨Z1821,(R Z5390 u84 84),Z1821,Z1821⟩,⟨Z2632,Z6342,Z2632,Z2632⟩,⟨Z3395,Z7078,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3508,(R (R Z7101 u21 21) u85 85),(R u65 Z30 65)⟩,⟨Z1136,Z4508,(R Z7545 u104 104),Z1136⟩,⟨(R u101 Z1890 101),Z5433,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2674 120),Z6398,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3747,Z7199,(R u65 Z437 65)⟩,⟨Z1353,Z4692,(R Z7649 u98 98),Z1353⟩,⟨Z2150,Z5625,Z2150,Z2150⟩,⟨(R u120 Z2903 120),Z6656,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z678,Z4076,Z7309,Z678⟩,⟨Z1508,(R Z5124 u78 78),Z7789,Z1508⟩,⟨Z2348,Z5801,Z2348,Z2348⟩,⟨Z3105,Z6945,Z3105,Z3105⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z4280 u84 84),(R Z7434 u98 98),(R (R Z824 u72 72) u78 78)⟩,⟨Z1641,Z5297,Z1641,Z1641⟩,⟨Z2477,Z6152,Z2477,Z2477⟩,⟨Z3267,Z7025,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3570,Z7119,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1170 u21 21),Z4556,(R (R Z7575 u21 21) u85 85),(R Z1170 u21 21)⟩,⟨(R u37 Z1907 37),Z5466,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u101 Z2732 101),(R (R Z6440 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z501,Z3789,(R (R Z7225 u21 21) u85 85),Z501⟩,⟨(R u91 Z1384 91),Z5033,Z7679,(R u91 Z1384 91)⟩,⟨(R Z2220 u108 108),Z5684,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2937 121),(R Z6891 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z695,(R Z4136 u78 78),(R Z7343 u98 98),Z695⟩,⟨Z1531,(R Z5152 u78 78),Z7834,Z1531⟩,⟨Z2382,Z5855,Z2382,Z2382⟩,⟨Z3167,(R (R Z6962 u21 21) u85 85),Z3167,Z3167⟩⟩,⟨⟨Z898,Z4324,Z7460,Z898⟩,⟨Z1658,(R Z5331 u84 84),Z1658,Z1658⟩,⟨Z2553,Z6224,Z2553,Z2553⟩,⟨(R u120 Z3298 120),Z7041,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3616,Z7144,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1203,Z4604,(R (R (R Z7593 u21 21) u85 85) u98 98),Z1203⟩,⟨(R u37 Z1961 37),Z5491,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2784,Z6526,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z557 91),Z3833,(R Z7257 u104 104),(R u91 Z557 91)⟩,⟨(R u27 Z1401 27),(R (R Z5079 u78 78) u84 84),(R Z7735 u98 98),(R u27 Z1401 27)⟩,⟨(R u44 Z2237 44),Z5719,(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨(R u57 Z2953 57),Z6908,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z757,(R Z4178 u78 78),Z7395,Z757⟩,⟨(R u27 Z1559 27),(R Z5176 u78 78),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2421,Z6054,Z2421,Z2421⟩,⟨Z3194,Z6981,Z3194,Z3194⟩⟩,⟨⟨(R u27 Z945 27),Z4378,(R (R Z7489 u21 21) u85 85),(R u27 Z945 27)⟩,⟨Z1787,(R Z5370 u84 84),Z1787,Z1787⟩,⟨(R Z2591 u98 98),Z6306,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3337,Z7062,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z352,Z3663,(R (R Z7175 u21 21) u85 85),Z352⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4648,(R (R Z7619 u21 21) u85 85),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u8 Z2029 8),Z5548,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u120 Z2834 120),Z6578,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z640,Z3876,Z7287,Z640⟩,⟨Z1476,(R Z5099 u78 78),(R Z7762 u98 98),Z1476⟩,⟨(R u101 Z2304 101),Z5761,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6928,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z778,Z4232,(R (R (R Z7413 u21 21) u85 85) u98 98),Z778⟩,⟨(R u91 Z1597 91),Z5213,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2443,Z6090,Z2443,Z2443⟩,⟨Z3210,(R Z7001 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R Z1015 u4 4),Z4444,Z7509,(R Z1015 u4 4)⟩,⟨(R u44 Z1829 44),(R Z5401 u84 84),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2644,Z6353,Z2644,Z2644⟩,⟨Z3417,(R (R Z7082 u21 21) u85 85),Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38256 ok38256)
