import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s34561 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 846761396367867930) (lf 57349)) (node (lf 1368103) (lf 963877533915988008) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 7379535384781250838556) (lf 680003) (lf 680003)) (node (lf 134705543946405) (lf 16577429564) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7600842271574514024582) (lf 3342661) (lf 891820483057057840) (lf 7600842271574514024582)) (node (lf 130853629116558) (lf 900827139937992756) (lf 130853629116558) (lf 130853629116558)) (node (lf 1925327) (lf 9298059819944828796958) (lf 1925327) (lf 1925327)) (node (lf 1957999) (lf 1153052358504087662) (lf 1957999) (lf 1957999))) (node (node (lf 12416458905) (lf 3449251) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 1035937874786959432) (lf 1515577) (lf 1515577)) (node (lf 14832804051) (lf 9372080988917983051816) (lf 14832804051) (lf 14832804051)) (node (lf 16980549861) (lf 11006705700) (lf 16980549861) (lf 16980549861))) (node (node (lf 8191075032088930599054) (lf 878304192388087836) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100906021021) (lf 7084252369413516525592) (lf 139100906021021) (lf 139100906021021)) (node (lf 105181121531399715726917660) (lf 1144016568389992506) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 139104664527037) (lf 15972810856) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1335431) (lf 3178789) (lf 999887084515049504) (lf 1335431)) (node (lf 7046766631) (lf 878300894926897196) (lf 7046766631) (lf 7046766631)) (node (lf 8412634141899923931268) (lf 8486403079600620503068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108012517094375590) (lf 15973376110) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14161240211) (lf 3277139) (lf 1153042459476590640) (lf 14161240211)) (node (lf 483379) (lf 1144021519816441908) (lf 483379) (lf 483379)) (node (lf 15906513101) (lf 7084324435803647606824) (lf 15906513101) (lf 15906513101)) (node (lf 17248936173) (lf 140747018862606) (lf 17248936173) (lf 17248936173))) (node (node (lf 33537319477275) (lf 3506559) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526425) (lf 1117009268907638868) (lf 12953526425) (lf 12953526425)) (node (lf 12618104422856248672278) (lf 900814489917128748) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515496) (lf 13288128560) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 4362346525) (lf 1135014318951071772) (lf 4362346525) (lf 4362346525)) (node (lf 9298023808193998979228) (lf 6862900449926877265948) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332689936415) (lf 9371900862525073948744) (lf 53332689936415) (lf 53332689936415)) (node (lf 141304358887647) (lf 7231862345302922264590) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13221666949) (lf 3309873) (lf 8707745996286051516448) (lf 13221666949)) (node (lf 90068884532266470469812234) (lf 1116999921515298860) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1646665) (lf 1144000075715575836) (lf 1646665) (lf 1646665)) (node (lf 13282196222757233557544) (lf 98417296932900) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 99516071190661) (lf 3375457) (lf 1153029265337155652) (lf 99516071190661)) (node (lf 134702859460773) (lf 1135009370007896122) (lf 134702859460773) (lf 134702859460773)) (node (lf 14966989007) (lf 837761896110571560) (lf 14966989007) (lf 14966989007)) (node (lf 811091) (lf 10335109146) (lf 811091) (lf 811091))) (node (node (lf 103914654638229) (lf 878304192119652376) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227824150620029082) (lf 1144031966183538774) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711852233) (lf 837765194645454894) (lf 16711852233) (lf 16711852233)) (node (lf 16980599003) (lf 140750105870396) (lf 16980599003) (lf 16980599003))) (node (node (lf 105563922071704) (lf 900827138461597726) (lf 105563922071704) (lf 105563922071704)) (node (lf 12819325103) (lf 8412471988117571960860) (lf 12819325103) (lf 12819325103)) (node (lf 70925010329633) (lf 9298185950421209350228) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023611969) (lf 8117261028144852451348) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 598057) (lf 3522875) (lf 846766896878944292) (lf 598057)) (node (lf 15839232173) (lf 95666840535086) (lf 15839232173) (lf 15839232173)) (node (lf 876621) (lf 9297915704756752678942) (lf 876621) (lf 876621)) (node (lf 13429720636300764741676) (lf 1071964475467087940) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10268893319) (lf 3244397) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123072213014) (lf 1035935129564659776) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 102157552558725185994768402) (lf 954855486422417448) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9224480056518695862450) (lf 107762877497376) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86441664234464075638292494) (lf 1116999920173121560) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 68723839311925) (lf 1135032463510175844) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846135515) (lf 9150485882748046737466) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672658419772) (lf 120960238452816) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 125906229436579) (lf 774711497837576203) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228421268019740704) (lf 9297933718055750565916) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1876069) (lf 9372081032898448162936) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 7231970434992514236436) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286727) (lf 3522841) (lf 1062934181702926362) (lf 286727)) (node (lf 11342766243) (lf 1026927928699289640) (lf 11342766243) (lf 11342766243)) (node (lf 1859779) (lf 8486340029205837201436) (lf 1859779) (lf 1859779)) (node (lf 1099004218327990436) (lf 16577511494) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 3288604687) (lf 3260743) (lf 1071964470836232240) (lf 3288604687)) (node (lf 26941189365801) (lf 963877534721294388) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925339) (lf 9298113863140357341214) (lf 1925339) (lf 1925339)) (node (lf 13503584176538449985582) (lf 90169483231246) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 85231410240267290920763402) (lf 3187075) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120639541) (lf 1135017066589290568) (lf 8120639541) (lf 8120639541)) (node (lf 121510330785941) (lf 9297969755648862617644) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443547829) (lf 12616957994) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140077751713934) (lf 900827138327379996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557073053) (lf 7084324427007554584600) (lf 106115557073053) (lf 106115557073053)) (node (lf 1135028616763703500) (lf 9372062984415078187066) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 9445872513900345131196) (lf 140753461313646) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597579) (lf 3424553) (lf 936836688792387616) (lf 1597579)) (node (lf 7046832169) (lf 878307491996762156) (lf 7046832169) (lf 7046832169)) (node (lf 56630687899719) (lf 954848889352650780) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 1112479277846396948) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 46731190542357) (lf 3408215) (lf 8117450201319434911804) (lf 46731190542357)) (node (lf 1466515) (lf 900827140340645946) (lf 1466515) (lf 1466515)) (node (lf 1062970472298815684) (lf 9150359772062875484200) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 140753462198480) (lf 9932455956) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 51131384569883) (lf 878287699444989976) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622809) (lf 1144030866671910996) (lf 16711622809) (lf 16711622809)) (node (lf 14430134471) (lf 963864884700430380) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259417144) (lf 852016) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6509830169) (lf 878294296917508126) (lf 6509830169) (lf 6509830169)) (node (lf 4362592287) (lf 711654509474201628) (lf 4362592287) (lf 4362592287)) (node (lf 140202699612319) (lf 1135017065582428232) (lf 140202699612319) (lf 140202699612319)) (node (lf 140203773386943) (lf 990869989521489934) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 581639) (lf 3473717) (lf 9445723845626832846880) (lf 581639)) (node (lf 59926672416811) (lf 1144021519279570988) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874311) (lf 9371972895929856196636) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960547) (lf 1071955128611618852) (lf 7449960547) (lf 7449960547))) (node (node (lf 6641530511650192507012) (lf 3514795) (lf 8191345275000580702288) (lf 6641530511650192507012)) (node (lf 9002857885867424759972) (lf 900825483422728203) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16040714439) (lf 7379562412976084877352) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 108861986488346) (lf 2007267) (lf 2007267))) (node (node (lf 846764701413228692) (lf 900827138058944536) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738222026805) (lf 126456924258400) (lf 35738222026805) (lf 35738222026805)) (node (lf 136353804878024) (lf 9298113871936450363438) (lf 136353804878024) (lf 136353804878024)) (node (lf 17114816699) (lf 122058944790596) (lf 17114816699) (lf 17114816699))) (node (node (lf 1017911383462019235) (lf 86870747512862) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114325167) (lf 9371702679952213475356) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600452128) (lf 9298185951520720978006) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 70926620958785) (lf 7231844334202947633172) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 221195) (lf 3326269) (lf 990882084955062308) (lf 221195)) (node (lf 26941189349391) (lf 1035935128356700206) (lf 26941189349391) (lf 26941189349391)) (node (lf 647179) (lf 9150359766565317345310) (lf 647179) (lf 647179)) (node (lf 16980484331) (lf 1112503470458011718) (lf 16980484331) (lf 16980484331))) (node (node (lf 14429708439) (lf 3211631) (lf 14429708439) (lf 14429708439)) (node (lf 1515671) (lf 1135014321366990912) (lf 1515671) (lf 1515671)) (node (lf 14698602707) (lf 9298122875837170237480) (lf 14698602707) (lf 14698602707)) (node (lf 8121131093) (lf 122056528871456) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606352326811) (lf 1144021517937393688) (lf 122606352326811) (lf 122606352326811)) (node (lf 33538661785629) (lf 1117019164512288870) (lf 33538661785629) (lf 33538661785629)) (node (lf 14967070875) (lf 8412670162993851039802) (lf 14967070875) (lf 14967070875)) (node (lf 141304224768221) (lf 130855843250256) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 99517145063557) (lf 878297596123529256) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115557171361) (lf 7822203199355556839452) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930430971941) (lf 16577101844) (lf 59930430971941) (lf 59930430971941)) (node (lf 3318163) (lf 882786897804951572) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277083) (lf 8191291202118238208026) (lf 77978150488493595035746308)) (node (lf 11745419427) (lf 1116999921246863400) (lf 11745419427) (lf 11745419427)) (node (lf 97926090784102505085681668) (lf 7822284264148849655836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616135) (lf 16577593424) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 663601) (lf 3244363) (lf 108858631045168) (lf 663601)) (node (lf 3288719401) (lf 1026927929504596020) (lf 3288719401) (lf 3288719401)) (node (lf 5436448837) (lf 9298185920734395400222) (lf 5436448837) (lf 5436448837)) (node (lf 17114718439) (lf 107761669537806) (lf 17114718439) (lf 17114718439))) (node (node (lf 102815008792731) (lf 3416479) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825541145) (lf 963886877818667092) (lf 3825541145) (lf 3825541145)) (node (lf 16443416773) (lf 9150422824656682041388) (lf 16443416773) (lf 16443416773)) (node (lf 1040503) (lf 14764703786) (lf 1040503) (lf 1040503))) (node (node (lf 35736342749209) (lf 107212853477404) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100905971885) (lf 7084360455804573614104) (lf 139100905971885) (lf 139100905971885)) (node (lf 9298154428528259072156) (lf 1135012667535917120) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445872510601273245884) (lf 8117234003248553295886) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 1062937480237809696) (lf 7158066364012550996100)) (node (lf 11342758052) (lf 963877534184423468) (lf 11342758052) (lf 11342758052)) (node (lf 127008023060679) (lf 9298113862040845713436) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273269289) (lf 1062947928283119636) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 83418980732527781374738436) (lf 3539287) (lf 891820485338775620) (lf 83418980732527781374738436)) (node (lf 93089501971846011145191444) (lf 963877535123947578) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449747535) (lf 783718700582027304) (lf 7449747535) (lf 7449747535)) (node (lf 17181819088) (lf 108861583835156) (lf 17181819088) (lf 17181819088))) (node (node (lf 51131384569877) (lf 878294296514854936) (lf 51131384569877) (lf 51131384569877)) (node (lf 34638576050203) (lf 1026938375871692886) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976631495) (lf 1116987273641721900) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153058410315284664) (lf 107764756545596) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 106113677910173) (lf 878297595452440606) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341883) (lf 9371657643955939688476) (lf 8523341883) (lf 8523341883)) (node (lf 1144036915530088606) (lf 9371972920119112007752) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9445881518900173848766) (lf 8707745986390446866446) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 882795691481841700) (lf 13355835527)) (node (lf 33538393350181) (lf 864786795295408174) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047028805) (lf 9372062967922403770396) (lf 7047028805) (lf 7047028805)) (node (lf 15906726115) (lf 140749501890602) (lf 15906726115) (lf 15906726115))) (node (node (lf 7822230220957683957892) (lf 3539301) (lf 1071977664976060508) (lf 7822230220957683957892)) (node (lf 516153) (lf 954870336271843392) (lf 516153) (lf 516153)) (node (lf 16040714383) (lf 9371810772940340330536) (lf 16040714383) (lf 16040714383)) (node (lf 2023651) (lf 10335617050) (lf 2023651) (lf 2023651))) (node (node (lf 990895282853224596) (lf 963877532842246168) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 33539064504365) (lf 138551552344160) (lf 33539064504365) (lf 33539064504365)) (node (lf 136353670561944) (lf 7379535397975390371892) (lf 136353670561944) (lf 136353670561944)) (node (lf 2072701) (lf 140750642741316) (lf 2072701) (lf 2072701))) (node (node (lf 55528894308389) (lf 1035935127282958366) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738221944865) (lf 7084324429206577840156) (lf 35738221944865) (lf 35738221944865)) (node (lf 1859683) (lf 1135032458745249888) (lf 1859683) (lf 1859683)) (node (lf 17249067257) (lf 6936714443421567451156) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1171471) (lf 3440961) (lf 122052099309610) (lf 1171471)) (node (lf 61026049810447) (lf 1135014320159031342) (lf 61026049810447) (lf 61026049810447)) (node (lf 99740291233317385855844362) (lf 7379535385880762466334) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 15906676941) (lf 990906279244038224) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214797333) (lf 3482023) (lf 2214797333) (lf 2214797333)) (node (lf 1466519) (lf 954873085252239432) (lf 1466519) (lf 1466519)) (node (lf 1744981) (lf 1144006672785342504) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 140748226822176) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606352326799) (lf 878294296783290396) (lf 122606352326799) (lf 122606352326799)) (node (lf 95509714830349899919622172) (lf 1144040762276560998) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1810525) (lf 9371900854828492554298) (lf 1810525) (lf 1810525)) (node (lf 139105067049149) (lf 129757136912476) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 125906229502117) (lf 878304193193394216) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 9150368772665060474908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 107598678058756990325784612) (lf 16577200160) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3482023) (lf 990873288862040084) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 8191093047033168429088) (lf 1335429)) (node (lf 15503515783) (lf 1144021519011135528) (lf 15503515783) (lf 15503515783)) (node (lf 125908377215173) (lf 9371810766343270563868) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526567) (lf 1466472) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1812127763) (lf 3178833) (lf 114356189265968) (lf 1812127763)) (node (lf 4362477613) (lf 1116999922052169780) (lf 4362477613) (lf 4362477613)) (node (lf 7315497029) (lf 9372080983420424912926) (lf 7315497029) (lf 7315497029)) (node (lf 140203773485231) (lf 122055320911886) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 8043618171440365453450) (lf 3359103) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622761) (lf 1026937276360065108) (lf 12416622761) (lf 12416622761)) (node (lf 121510330671253) (lf 9150449846254446313516) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089207) (lf 15972810794) (lf 2089207) (lf 2089207))) (node (node (lf 53330676293663) (lf 1035935127148740636) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401697964) (lf 1134990677303361560) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69825498701915) (lf 9372062987713613070400) (lf 69825498701915) (lf 69825498701915)) (node (lf 115457138711704186634747966) (lf 720654008523685902) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2483200005) (lf 3408175) (lf 8191201133424225517600) (lf 2483200005)) (node (lf 32438747504683) (lf 1026927928967725100) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486466157489772093634) (lf 1026906483659112476) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66527500509225) (lf 1112511164086730778) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 99516339626131) (lf 3342685) (lf 990899677141106756) (lf 99516339626131)) (node (lf 103916265447589) (lf 1026927929907249210) (lf 103916265447589) (lf 103916265447589)) (node (lf 7449862223) (lf 7379508369780556333096) (lf 7449862223) (lf 7449862223)) (node (lf 958547) (lf 129752305074196) (lf 958547) (lf 958547))) (node (node (lf 121506840682651) (lf 878297595049787416) (lf 121506840682651) (lf 121506840682651)) (node (lf 94905178124557991190806554) (lf 1117010368419266646) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14430150809) (lf 9150611975841031946284) (lf 14430150809) (lf 14430150809)) (node (lf 8523833435) (lf 122058407919676) (lf 8523833435) (lf 8523833435))) (node (node (lf 88521290514584) (lf 878304192522305566) (lf 88521290514584) (lf 88521290514584)) (node (lf 12953575611) (lf 7379454319987958022172) (lf 12953575611) (lf 12953575611)) (node (lf 53332690051153) (lf 9372081006510169096264) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023841377) (lf 5903651739295679725588) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2751668231) (lf 3359035) (lf 936838887815643172) (lf 2751668231)) (node (lf 130304812884133) (lf 954858787842981934) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399365) (lf 7379454321087469649950) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 1112511166368432188) (lf 1941613) (lf 1941613))) (node (node (lf 5838675991) (lf 3539303) (lf 5838675991) (lf 5838675991)) (node (lf 516135) (lf 107215269396544) (lf 516135) (lf 516135)) (node (lf 14027448521) (lf 8486403086197690269736) (lf 14027448521) (lf 14027448521)) (node (lf 2056403) (lf 90170691190816) (lf 2056403) (lf 2056403))) (node (node (lf 52229017165847) (lf 1026927927625547800) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570860077) (lf 1035953271707844708) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241869851) (lf 9371846808334429126708) (lf 6241869851) (lf 6241869851)) (node (lf 70926889492541) (lf 13288407110) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 95119098552483) (lf 1135014319085289502) (lf 95119098552483) (lf 95119098552483)) (node (lf 96716463925156082222497824) (lf 774704904257503260) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15772475619) (lf 1144052852273938528) (lf 15772475619) (lf 15772475619)) (node (lf 141304224751809) (lf 846758097832984596) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 783713206178758790) (lf 3195205) (lf 999920069864292394) (lf 783713206178758790)) (node (lf 131403384938639) (lf 878304193998700596) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925325) (lf 9150422816960100646942) (lf 1925325) (lf 1925325)) (node (lf 15906480301) (lf 1112518865231642718) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805780631) (lf 3252619) (lf 10805780631) (lf 10805780631)) (node (lf 1368215) (lf 109964249792584) (lf 1368215) (lf 1368215)) (node (lf 51132995510293) (lf 9150620980841263448104) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980582645) (lf 107763145932836) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606218076303) (lf 878297595318222876) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472891) (lf 1144050657881211000) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555767837) (lf 1026922976333529146) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224653533) (lf 129757271130206) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8412490009117514285188) (lf 900827139132686376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620096901280) (lf 7084360458003596869660) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 125909316706469) (lf 417840) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178761) (lf 720660605996105754) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90117) (lf 3375385) (lf 891797393312710682) (lf 90117)) (node (lf 3154452519) (lf 92368305651752) (lf 3154452519) (lf 3154452519)) (node (lf 1614019) (lf 7822257242551085383708) (lf 1614019) (lf 1614019)) (node (lf 1099008066820260036) (lf 13154803780) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 270351) (lf 3162439) (lf 936856480001851440) (lf 270351)) (node (lf 130854635823246) (lf 954862086377865268) (lf 130854635823246) (lf 130854635823246)) (node (lf 1695883) (lf 9371846796239801221150) (lf 1695883) (lf 1695883)) (node (lf 69826438291503) (lf 81373390077966) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 828750302635278484) (lf 3473785) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362543157) (lf 1035937878545055816) (lf 4362543157) (lf 4362543157)) (node (lf 14295916741) (lf 783720899605282860) (lf 14295916741) (lf 14295916741)) (node (lf 16980549845) (lf 129753378816036) (lf 16980549845) (lf 16980549845))) (node (node (lf 8191210140627843104918) (lf 864776899690758172) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557138605) (lf 8486204919017992585240) (lf 106115557138605) (lf 106115557138605)) (node (lf 105181121517887267174711324) (lf 9298185936127558189114) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 139104664395965) (lf 17180917864) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597575) (lf 3309861) (lf 846764694902800416) (lf 1597575)) (node (lf 3288670245) (lf 837764098019508268) (lf 3288670245) (lf 3288670245)) (node (lf 8412670170696942895236) (lf 9150485866255372320796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720617126) (lf 16577839214) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7748434236364146507923) (lf 3391829) (lf 129749620686896) (lf 7748434236364146507923)) (node (lf 1482931) (lf 864793392365174842) (lf 1482931) (lf 1482931)) (node (lf 14832738501) (lf 7379472340983537303592) (lf 14832738501) (lf 14832738501)) (node (lf 16040960209) (lf 84672327663636) (lf 16040960209) (lf 16040960209))) (node (node (lf 51129505521691) (lf 3539327) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711688377) (lf 1135023663659057236) (lf 16711688377) (lf 16711688377)) (node (lf 12618104419007622332438) (lf 9371846803936382615596) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 113643749955258445950943288) (lf 13959299120) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6509830173) (lf 1144000076588236828) (lf 6509830173) (lf 6509830173)) (node (lf 1564735) (lf 7379409283991684235292) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 9298122893429356281928) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358756543) (lf 738668411193950222) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 13221798021) (lf 3375413) (lf 8781532972581023940640) (lf 13221798021)) (node (lf 1417261) (lf 1135001673426501676) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 8486529180390187106332) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 882803944261713956) (lf 1925227) (lf 1925227))) (node (node (lf 117110136316053) (lf 3408225) (lf 8191291226307494019142) (lf 117110136316053)) (node (lf 134702859460757) (lf 1135014320964337722) (lf 134702859460757) (lf 134702859460757)) (node (lf 16040730831) (lf 9150422822457658785832) (lf 16040730831) (lf 16040730831)) (node (lf 111830139851395718072385586) (lf 10335158298) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121506840682645) (lf 864774700667502616) (lf 121506840682645) (lf 121506840682645)) (node (lf 1126003273486450842) (lf 125353654517856) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14295834777) (lf 9297996778346138517550) (lf 14295834777) (lf 14295834777)) (node (lf 16980598971) (lf 108864805060676) (lf 16980598971) (lf 16980598971))) (node (node (lf 2885984291) (lf 954870333990141982) (lf 2885984291) (lf 2885984291)) (node (lf 12819325087) (lf 8486258964412544385052) (lf 12819325087) (lf 12819325087)) (node (lf 70925010313297) (lf 9298276022413756923988) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889590881) (lf 8191048004439824875540) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4899282969) (lf 3178813) (lf 8117450188125295378468) (lf 4899282969)) (node (lf 129754989961380) (lf 107214061436974) (lf 129754989961380) (lf 129754989961380)) (node (lf 647235) (lf 7379472335485979164702) (lf 647235) (lf 647235)) (node (lf 13429788191944845393964) (lf 1112519962998456388) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 14429659287) (lf 3260781) (lf 14429659287) (lf 14429659287)) (node (lf 1515699) (lf 1116998270033264704) (lf 1515699) (lf 1515699)) (node (lf 14430150867) (lf 9298113868637915480104) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 108862389141536) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572614550798358) (lf 1134990678310223896) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738221912093) (lf 1144039659006836836) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832853147) (lf 9298059835337991585850) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792889672658288700) (lf 122059750096976) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99517413531813) (lf 774711504212951080) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691421857) (lf 9371720694350722990108) (lf 106115691421857) (lf 106115691421857)) (node (lf 57731139264581) (lf 12013649934) (lf 57731139264581) (lf 57731139264581)) (node (lf 3227907) (lf 8117414150532183326740) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286739) (lf 3162395) (lf 8117414153830718210074) (lf 286739)) (node (lf 11745435815) (lf 1035920282600914984) (lf 11745435815) (lf 11745435815)) (node (lf 1613893) (lf 9150422815860589019164) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 13959299123) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5436219407) (lf 3293511) (lf 1153029265336860720) (lf 5436219407)) (node (lf 35737416622125) (lf 98965375418420) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794187) (lf 9298122870339612098590) (lf 1794187) (lf 1794187)) (node (lf 16040943847) (lf 9529802766) (lf 16040943847) (lf 16040943847))) (node (node (lf 85232590831888008332066826) (lf 3219847) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543145) (lf 1135017070347386952) (lf 4362543145) (lf 4362543145)) (node (lf 14832804037) (lf 7084387488397454164012) (lf 14832804037) (lf 14832804037)) (node (lf 16443416757) (lf 13153894442) (lf 16443416757) (lf 16443416757))) (node (node (lf 1318945) (lf 954870333855924252) (lf 1318945) (lf 1318945)) (node (lf 139101174472877) (lf 774702705234247704) (lf 139101174472877) (lf 139101174472877)) (node (lf 995415378645057692) (lf 9372080998813587701818) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 9445872513900345000124) (lf 5682263785514463297550) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1335443) (lf 3457321) (lf 990879885126139936) (lf 1335443)) (node (lf 89464347826477860678582308) (lf 900827139401121836) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 98530627489893313900199942) (lf 8412670146501176623132) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498665) (lf 98416223141908) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 46732801155093) (lf 3424599) (lf 882808888037507132) (lf 46732801155093)) (node (lf 1482805) (lf 954865384912748602) (lf 1482805) (lf 1482805)) (node (lf 1695823) (lf 9297933724652820332584) (lf 1695823) (lf 1695823)) (node (lf 17181819116) (lf 9932505108) (lf 17181819116) (lf 17181819116))) (node (node (lf 33537319477269) (lf 711652313336627224) (lf 33537319477269) (lf 33537319477269)) (node (lf 9150449853405299277976) (lf 117657073090646) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14967038151) (lf 9150548925446248644652) (lf 14967038151) (lf 14967038151)) (node (lf 17249018101) (lf 15838576688) (lf 17249018101) (lf 17249018101))) (node (node (lf 53330676293657) (lf 774706006654812190) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523358271) (lf 8412426952121298173980) (lf 8523358271) (lf 8523358271)) (node (lf 140202699579551) (lf 1144024264971386952) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881521099734106334) (lf 999877188910448654) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764852231) (lf 3506485) (lf 1062937480238268448) (lf 4764852231)) (node (lf 33538124898341) (lf 810743599766863918) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436416071) (lf 9150620974244193681436) (lf 5436416071) (lf 5436416071)) (node (lf 8255299691) (lf 135804584968234) (lf 8255299691) (lf 8255299691))) (node (node (lf 7822122132367603810436) (lf 3391845) (lf 8781650092559614853200) (lf 7822122132367603810436)) (node (lf 9002857885867424759956) (lf 900825487919087680) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 13893165199) (lf 864783493874843688) (lf 13893165199) (lf 13893165199)) (node (lf 2007251) (lf 114359544709146) (lf 2007251) (lf 2007251))) (node (node (lf 990879889489084564) (lf 954846693215076376) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738222026797) (lf 136348770959456) (lf 35738222026797) (lf 35738222026797)) (node (lf 117661972889752) (lf 9298122879135705120814) (lf 117661972889752) (lf 117661972889752)) (node (lf 16846250171) (lf 13154189380) (lf 16846250171) (lf 16846250171))) (node (node (lf 1351717) (lf 107212987695134) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 6420241642551826022428) (lf 17114325151) (lf 17114325151)) (node (lf 12987084341976450695200) (lf 9150621006130030886998) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304359002361) (lf 8117288049742616723476) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 352267) (lf 3350935) (lf 999889284209819684) (lf 352267)) (node (lf 61026184060971) (lf 1116988374428614702) (lf 61026184060971) (lf 61026184060971)) (node (lf 745539) (lf 9297933719155262193694) (lf 745539) (lf 745539)) (node (lf 15906726061) (lf 1112511167039520838) (lf 15906726061) (lf 15906726061))) (node (node (lf 14429642887) (lf 3285391) (lf 14429642887) (lf 14429642887)) (node (lf 2023609) (lf 1144019867797536832) (lf 2023609) (lf 2023609)) (node (lf 14430134419) (lf 1026913080728879144) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 10738270240) (lf 8121131061) (lf 8121131061))) (node (node (lf 88521357582479) (lf 711654512359882780) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570810925) (lf 1135033559263707238) (lf 68723570810925) (lf 68723570810925)) (node (lf 14698569883) (lf 8486457139288823463994) (lf 14698569883) (lf 14698569883)) (node (lf 141304224768189) (lf 140751448047696) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 125906229469349) (lf 810740301231980584) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197728417) (lf 7895990175650529263644) (lf 141300197728417) (lf 141300197728417)) (node (lf 57731139018789) (lf 12013748250) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326211) (lf 8707745989688981749780) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3293467) (lf 738678302637850656) (lf 1106053)) (node (lf 15503515811) (lf 1134999474403246120) (lf 15503515811) (lf 15503515811)) (node (lf 97926681079912863791333380) (lf 864776896805077020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 14765416540) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436219425) (lf 3260747) (lf 1062958370958917680) (lf 5436219425)) (node (lf 4362477615) (lf 1035926879670681652) (lf 4362477615) (lf 4362477615)) (node (lf 6241787981) (lf 9298194927933650157598) (lf 6241787981) (lf 6241787981)) (node (lf 16040911023) (lf 108861181181966) (lf 16040911023) (lf 16040911023))) (node (node (lf 6862900449933387776138) (lf 3441021) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639529) (lf 116557561462868) (lf 8120639529) (lf 8120639529)) (node (lf 14295802005) (lf 9297996777246626889772) (lf 14295802005) (lf 14295802005)) (node (lf 974951) (lf 14898937898) (lf 974951) (lf 974951))) (node (node (lf 53328528793625) (lf 1026906486276390940) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100905971869) (lf 7379562404179991855128) (lf 139100905971869) (lf 139100905971869)) (node (lf 1135028616360984732) (lf 1144019866924875840) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 2089087) (lf 693632411162066958) (lf 2089087) (lf 2089087)))) (node (node (node (lf 172037) (lf 3309867) (lf 1071944679626768416) (lf 172037)) (node (lf 12349415590) (lf 94567328907308) (lf 12349415590) (lf 12349415590)) (node (lf 118210990497927) (lf 9371900838335818137628) (lf 118210990497927) (lf 118210990497927)) (node (lf 66527500738633) (lf 1112518860265586708) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 83418980840616371454885892) (lf 3178845) (lf 936856481612562500) (lf 83418980840616371454885892)) (node (lf 93091568025198314593337380) (lf 102263910301754) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6375989319) (lf 9150368779262130241576) (lf 6375989319) (lf 6375989319)) (node (lf 17181802704) (lf 114359142055956) (lf 17181802704) (lf 17181802704))) (node (node (lf 10478164998020239958036) (lf 774702708119928856) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 94902964506261946789871642) (lf 1035945571368353878) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9076798001593970114710) (lf 1135001672419639340) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 108864268189756) (lf 2056315) (lf 2056315))) (node (node (lf 106113677910169) (lf 810734803673841694) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228243487) (lf 6346436651858344083484) (lf 4228243487) (lf 4228243487)) (node (lf 1144036915530023070) (lf 9150620998433449492552) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 9408965512754617893054) (lf 8191345238716696985614) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355901063) (lf 3424567) (lf 936838887815594020) (lf 13355901063)) (node (lf 59926672416805) (lf 878307492130979886) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047094345) (lf 9372080982320913285148) (lf 7047094345) (lf 7047094345)) (node (lf 16846266603) (lf 135802839924784) (lf 16846266603) (lf 16846266603))) (node (node (lf 7822230220957885309060) (lf 3359079) (lf 1071978764487688286) (lf 7822230220957885309060)) (node (lf 466967) (lf 963875882702389312) (lf 466967) (lf 466967)) (node (lf 1712209) (lf 7822320299542938452008) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 129752707727386) (lf 2023635) (lf 2023635))) (node (node (lf 1302559) (lf 83572212629528) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 139647305891936) (lf 33539064504349) (lf 33539064504349)) (node (lf 1794139) (lf 9297996781644673400884) (lf 1794139) (lf 1794139)) (node (lf 70926889607261) (lf 114362497499206) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 55528894341157) (lf 1116979578335592478) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862567473) (lf 7379472334386467536924) (lf 70922862567473) (lf 70922862567473)) (node (lf 6913040483) (lf 1144040757645852768) (lf 6913040483) (lf 6913040483)) (node (lf 141304358969537) (lf 7231862348601457147924) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 3154370575) (lf 3522881) (lf 6979715114) (lf 3154370575)) (node (lf 91276186993368266130636814) (lf 1144009972192886830) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1695949) (lf 7822257243650597011486) (lf 1695949) (lf 1695949)) (node (lf 15906676909) (lf 1062963873282097232) (lf 15906676909) (lf 15906676909))) (node (node (lf 10330428900450345598996) (lf 3359091) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564839) (lf 963880280748900424) (lf 1564839) (lf 1564839)) (node (lf 51132995625029) (lf 8486529186987256873000) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852564565) (lf 11006197796) (lf 7852564565) (lf 7852564565))) (node (node (lf 122608365609119) (lf 774704907143184412) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557187765) (lf 1135043454868357240) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725987057755) (lf 963872581281824826) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719085) (lf 130856648556636) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125906229436549) (lf 864783496760524840) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933595545760) (lf 9297942725255005323292) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 107598678076771388835266596) (lf 12013830180) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3514795) (lf 999880488116797460) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 738678306798600224) (lf 1597573)) (node (lf 8486285992611741450374) (lf 783720902490964012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377247941) (lf 7822320292945868685340) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 2023528) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10134659219) (lf 3211601) (lf 999920069864292400) (lf 10134659219)) (node (lf 4362477609) (lf 1135006071473012788) (lf 4362477609) (lf 4362477609)) (node (lf 7315628109) (lf 6420241649148895789096) (lf 7315628109) (lf 7315628109)) (node (lf 140203773452463) (lf 9530310670) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8043618172539877081226) (lf 3383707) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622745) (lf 1035944471856726100) (lf 12416622745) (lf 12416622745)) (node (lf 9003002017000365523092) (lf 9298023798844391161900) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023655) (lf 17180917802) (lf 2023655) (lf 2023655))) (node (node (lf 2214830105) (lf 1116978478823964700) (lf 2214830105) (lf 2214830105)) (node (lf 9298023808194401697948) (lf 6198817663272125448220) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332690001999) (lf 9372081002112122585152) (lf 53332690001999) (lf 53332690001999)) (node (lf 115457138711704186634616894) (lf 6936696425724523053070) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630683653) (lf 3440943) (lf 7305793446681575456800) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 1035922481624170540) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7896134315035445444742) (lf 1035913683048071196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196222757368004680) (lf 1112510064977739808) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 117108525670547) (lf 3162463) (lf 8707854102468317904964) (lf 117108525670547)) (node (lf 101716973625493) (lf 1035935129162006586) (lf 101716973625493) (lf 101716973625493)) (node (lf 6375989263) (lf 9371756729744811786280) (lf 6375989263) (lf 6375989263)) (node (lf 958515) (lf 130851816718356) (lf 958515) (lf 958515))) (node (node (lf 103914386186389) (lf 810731505138958360) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001394393243) (lf 1135024763170685014) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711868617) (lf 9298276000423524368428) (lf 16711868617) (lf 16711868617)) (node (lf 8523833403) (lf 12617318460) (lf 8523833403) (lf 8523833403))) (node (node (lf 864779649745649816) (lf 864777999202385950) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575599) (lf 7822176177757792567324) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329693) (lf 1026937269984690260) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841345) (lf 693635709696950292) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 335877) (lf 3391803) (lf 990882084149395492) (lf 335877)) (node (lf 12617883812) (lf 954870335063883822) (lf 12617883812) (lf 12617883812)) (node (lf 114362699792580) (lf 7822176178857304195102) (lf 114362699792580) (lf 114362699792580)) (node (lf 68726792429613) (lf 1112497972765573188) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5838725143) (lf 3309929) (lf 5838725143) (lf 5838725143)) (node (lf 516119) (lf 1026926277485690944) (lf 516119) (lf 516119)) (node (lf 14027432137) (lf 9150485872852442087464) (lf 14027432137) (lf 14027432137)) (node (lf 2056371) (lf 10737762336) (lf 2056371) (lf 2056371))) (node (node (lf 52228882915351) (lf 1035911486507892760) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723570860061) (lf 1117018061242564708) (lf 68723570860061) (lf 68723570860061)) (node (lf 6376087579) (lf 7379562422871689527354) (lf 6376087579) (lf 6376087579)) (node (lf 70926889361469) (lf 129755660517446) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 99517145063587) (lf 1144001175226662923) (lf 99517145063587) (lf 99517145063587)) (node (lf 96718788228421268288241712) (lf 8412490002516081475612) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15504007331) (lf 9150621013826612281444) (lf 15504007331) (lf 15504007331)) (node (lf 17249050817) (lf 990873288056324116) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 927828394254614662) (lf 3227973) (lf 140746079141930) (lf 927828394254614662)) (node (lf 131404458745999) (lf 864790093830291508) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679499) (lf 9297996769550045495326) (lf 1679499) (lf 1679499)) (node (lf 139104127590605) (lf 1112519964743286878) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 101715631349909) (lf 3375481) (lf 101715631349909) (lf 101715631349909)) (node (lf 2023591) (lf 1026930675532202056) (lf 2023591) (lf 2023591)) (node (lf 12544308438262509879364) (lf 9371981909726180720680) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712114405) (lf 108862657576996) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606218043535) (lf 810733704162213916) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100906021045) (lf 1144052853146370172) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725987057693) (lf 1035930175722487866) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653501) (lf 130856782774366) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8412526037914533249156) (lf 954855489308098600) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1597507) (lf 9150395794262824747036) (lf 1597507) (lf 1597507)) (node (lf 134706081079493) (lf 1466416) (lf 134706081079493) (lf 134706081079493)) (node (lf 3326217) (lf 6936696432321592819738) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3408153) (lf 990876586591256602) (lf 155653)) (node (lf 6912548903) (lf 107213658783784) (lf 6912548903) (lf 6912548903)) (node (lf 1630403) (lf 837755299040804892) (lf 1630403) (lf 1630403)) (node (lf 1099008066820260004) (lf 16577495108) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 401423) (lf 3211591) (lf 107759119401008) (lf 401423)) (node (lf 1071961176664227982) (lf 954870335466537012) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794243) (lf 954849988864278558) (lf 1794243) (lf 1794243)) (node (lf 13503584176538450182222) (lf 84671925010446) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1269787) (lf 3506553) (lf 1269787) (lf 1269787)) (node (lf 3825639465) (lf 1117002668079775816) (lf 3825639465) (lf 3825639465)) (node (lf 14295916693) (lf 6862999537914772619308) (lf 14295916693) (lf 14295916693)) (node (lf 16980549813) (lf 130852890460196) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191210140627843104910) (lf 878307490923020316) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557138589) (lf 6346436649659320827928) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103053766813) (lf 9298194943326812946490) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104127525053) (lf 130857722298476) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1204363) (lf 3326245) (lf 882793492458635296) (lf 1204363)) (node (lf 57727649128485) (lf 878304193461829676) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172895966150788) (lf 9298059818845317169180) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 17181335680) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1220629) (lf 3490133) (lf 130849266532400) (lf 1220629)) (node (lf 1532083) (lf 878307492936286266) (lf 1532083) (lf 1532083)) (node (lf 15906480325) (lf 774711501327269928) (lf 15906480325) (lf 15906480325)) (node (lf 17248936145) (lf 87970862596116) (lf 17248936145) (lf 17248936145))) (node (node (lf 33537051025429) (lf 107213658325003) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416524441) (lf 1135023667417153620) (lf 12416524441) (lf 12416524441)) (node (lf 12618104422856248573974) (lf 954857685445673004) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515448) (lf 14764703792) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 53330676293661) (lf 1144021518205829148) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592315) (lf 7822131141761518780444) (lf 4362592315) (lf 4362592315)) (node (lf 69825364418591) (lf 9371909869724328706120) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204578824415) (lf 8707601871202370748430) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 107763146588293) (lf 3391797) (lf 8191345248612301635616) (lf 107763146588293)) (node (lf 26941055131685) (lf 1135014320024813612) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259987013) (lf 9150611967044938924060) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 1112496871106445348) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525670533) (lf 3440993) (lf 8781587036667273412678) (lf 117108525670533)) (node (lf 134702322458773) (lf 1144016569262653498) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027448463) (lf 9297996775047603634216) (lf 14027448463) (lf 14027448463)) (node (lf 2023669) (lf 103364428267546) (lf 2023669) (lf 2023669))) (node (node (lf 121508719763613) (lf 878307490654584856) (lf 121508719763613) (lf 121508719763613)) (node (lf 1126004372998078618) (lf 125357412614240) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711852185) (lf 9371846805035894243374) (lf 16711852185) (lf 16711852185)) (node (lf 17114816747) (lf 114362363281476) (lf 17114816747) (lf 17114816747))) (node (node (lf 11208532131) (lf 963857191004717086) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 9150341751067296202780) (lf 17114325179) (lf 17114325179)) (node (lf 70925010313249) (lf 9372081013107238862932) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889590849) (lf 6051252713483388846100) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9740205152083657146372) (lf 3277117) (lf 8191237164420267802660) (lf 9740205152083657146372)) (node (lf 129754989961380) (lf 1026916381881040942) (lf 129754989961380) (lf 129754989961380)) (node (lf 745551) (lf 7895981169550786134046) (lf 745551) (lf 745551)) (node (lf 13429788191944442740780) (lf 1153057307447263300) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10671546515) (lf 3309933) (lf 10671546515) (lf 10671546515)) (node (lf 1564857) (lf 1116999922857476160) (lf 1564857) (lf 1564857)) (node (lf 14698586323) (lf 963862685677174824) (lf 14698586323) (lf 14698586323)) (node (lf 8389599349) (lf 114359947362336) (lf 8389599349) (lf 8389599349))) (node (node (lf 86441664369572614550765582) (lf 1135014318682636312) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723839311917) (lf 1144039662764933220) (lf 68723839311917) (lf 68723839311917)) (node (lf 14967070931) (lf 9371846811632964010042) (lf 14967070931) (lf 14967070931)) (node (lf 114852565098911132447113276) (lf 13959495760) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 95119098552453) (lf 878296496611885096) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744829) (lf 6862972507520915324956) (lf 141300197744829) (lf 141300197744829)) (node (lf 57731139264549) (lf 16577052686) (lf 57731139264549) (lf 57731139264549)) (node (lf 3260675) (lf 846758100785922068) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548883) (lf 3195163) (lf 8191201130125690634266) (lf 548883)) (node (lf 11342766215) (lf 1035935127954047016) (lf 11342766215) (lf 11342766215)) (node (lf 55531042054213) (lf 9297996768450533867548) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820014244) (lf 13960110160) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 401441) (lf 3162443) (lf 990900775847247920) (lf 401441)) (node (lf 3288719405) (lf 107214464090164) (lf 3288719405) (lf 3288719405)) (node (lf 1925259) (lf 1026907583170740254) (lf 1925259) (lf 1925259)) (node (lf 17114718443) (lf 9529851918) (lf 17114718443) (lf 17114718443))) (node (node (lf 85232590957989897477251082) (lf 3375485) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543129) (lf 1144024265844047944) (lf 4362543129) (lf 4362543129)) (node (lf 16443482325) (lf 7379535393577343860780) (lf 16443482325) (lf 16443482325)) (node (lf 9298276040562678857908) (lf 13288128554) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 2214846493) (lf 963877533110681628) (lf 2214846493) (lf 2214846493)) (node (lf 139101174472861) (lf 9297933715856727310360) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135028616763703452) (lf 9371846814931498893376) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872513899808129212) (lf 5903624714399380570126) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597587) (lf 3162411) (lf 999887084515098656) (lf 1597587)) (node (lf 101166412513444) (lf 954857688331354156) (lf 101166412513444) (lf 101166412513444)) (node (lf 98531217785703672605851654) (lf 8486457122796149047324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 135799618535444) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46732801187861) (lf 3473751) (lf 9445615774628938547260) (lf 46732801187861)) (node (lf 33538930286613) (lf 954870335869190202) (lf 33538930286613) (lf 33538930286613)) (node (lf 5436465223) (lf 9371720700947792756776) (lf 5436465223) (lf 5436465223)) (node (lf 15973843152) (lf 103364025614356) (lf 15973843152) (lf 15973843152))) (node (node (lf 51129505521685) (lf 878288798956634136) (lf 51129505521685) (lf 51129505521685)) (node (lf 1531963) (lf 117660831187030) (lf 1531963) (lf 1531963)) (node (lf 14967038103) (lf 9298122878036193493036) (lf 14967038103) (lf 14967038103)) (node (lf 16712114361) (lf 15972810800) (lf 16712114361) (lf 16712114361))) (node (node (lf 6510092321) (lf 878296495940796446) (lf 6510092321) (lf 6510092321)) (node (lf 4228341807) (lf 9150296715071022415900) (lf 4228341807) (lf 4228341807)) (node (lf 1144036915530088654) (lf 8486529204579442917448) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 9445881521099734106302) (lf 8117414147233648443406) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10134610055) (lf 3522869) (lf 1153009474127855648) (lf 10134610055)) (node (lf 59926403964965) (lf 878300895061114926) (lf 59926403964965) (lf 59926403964965)) (node (lf 7047028807) (lf 9298194926834138529820) (lf 7047028807) (lf 7047028807)) (node (lf 7449960491) (lf 12013338666) (lf 7449960491) (lf 7449960491))) (node (node (lf 7822230220957885309074) (lf 3424613) (lf 999920070535397468) (lf 7822230220957885309074)) (node (lf 9002839869819446395028) (lf 900827140743299136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16040845519) (lf 9150449844055423057960) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 120956614574106) (lf 2007219) (lf 2007219))) (node (node (lf 990895282853224602) (lf 954870333587488792) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738222026781) (lf 136352529055840) (lf 35738222026781) (lf 35738222026781)) (node (lf 136353804877976) (lf 1135002771931267118) (lf 136353804877976) (lf 136353804877976)) (node (lf 16846119099) (lf 129755526299716) (lf 16846119099) (lf 16846119099))) (node (node (lf 29140078370853) (lf 1026907585788018718) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 6641602571436743295004) (lf 1581121) (lf 1581121)) (node (lf 12987084341976450596896) (lf 9298276023513268551766) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249067261) (lf 8707583860102396117012) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1171595) (lf 3375425) (lf 103358119936042) (lf 1171595)) (node (lf 61026184060967) (lf 1116999921649516590) (lf 61026184060967) (lf 61026184060967)) (node (lf 876611) (lf 9371720695450234617886) (lf 876611) (lf 876611)) (node (lf 139104127639781) (lf 1071965574978715718) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7895918115861830975622) (lf 3309935) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 1144021520621748288) (lf 1564851) (lf 1564851)) (node (lf 14698569875) (lf 1116985074618466344) (lf 14698569875) (lf 14698569875)) (node (lf 8389566565) (lf 129753110380576) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606352326807) (lf 878288799225069596) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570810909) (lf 1135033563021803622) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846119067) (lf 9150539925943575281722) (lf 16846119067) (lf 16846119067)) (node (lf 139105067180253) (lf 122060555403356) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 125905424130181) (lf 878300894658461736) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197695649) (lf 783712103512260636) (lf 141300197695649) (lf 141300197695649)) (node (lf 59930162274341) (lf 16577151002) (lf 59930162274341) (lf 59930162274341)) (node (lf 3416479) (lf 8117504222524730900500) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 3326235) (lf 738678303040503840) (lf 1138821)) (node (lf 11745419399) (lf 1135014319756378152) (lf 11745419399) (lf 11745419399)) (node (lf 97926681115943859833552900) (lf 9150449837458353291292) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108203214755541699262988326) (lf 16577691740) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1812111379) (lf 3293515) (lf 990906273405468720) (lf 1812111379)) (node (lf 35737416605737) (lf 1035935128759353396) (lf 35737416605737) (lf 35737416605737)) (node (lf 7315529805) (lf 9298275992726942973982) (lf 7315529805) (lf 7315529805)) (node (lf 17114718415) (lf 114358739402766) (lf 17114718415) (lf 17114718415))) (node (node (lf 8043492070650799079562) (lf 3506557) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120639513) (lf 116561319559252) (lf 8120639513) (lf 8120639513)) (node (lf 16443416725) (lf 7379562415175108132908) (lf 16443416725) (lf 16443416725)) (node (lf 974935) (lf 852010) (lf 974935) (lf 974935))) (node (node (lf 4362346527) (lf 1026927927893983260) (lf 4362346527) (lf 4362346527)) (node (lf 139100905906333) (lf 7822284261949826400280) (lf 139100905906333) (lf 139100905906333)) (node (lf 1826911) (lf 9371981922920320254016) (lf 1826911) (lf 1826911)) (node (lf 70927023726687) (lf 6936669404126758780942) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 303109) (lf 3326251) (lf 7231970441589584003104) (lf 303109)) (node (lf 12349415588) (lf 107213927219244) (lf 12349415588) (lf 12349415588)) (node (lf 127007083520135) (lf 963856088607408156) (lf 127007083520135) (lf 127007083520135)) (node (lf 66527500738601) (lf 806232304564568090) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 83418980840616371656237060) (lf 3195229) (lf 8707800059272789360708) (lf 83418980840616371656237060)) (node (lf 93091568025198314593337364) (lf 107214866743354) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449731143) (lf 9297942731852075089960) (lf 7449731143) (lf 7449731143)) (node (lf 1007733) (lf 120956211920916) (lf 1007733) (lf 1007733))) (node (node (lf 88521223397525) (lf 878296495538143256) (lf 88521223397525) (lf 88521223397525)) (node (lf 94905178124558541550665770) (lf 1035945575126450262) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14430150857) (lf 1144008871808598060) (lf 14430150857) (lf 14430150857)) (node (lf 8523849851) (lf 114361826410556) (lf 8523849851) (lf 8523849851))) (node (node (lf 106113677893785) (lf 878300893987373086) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341871) (lf 6420223628153316507676) (lf 8523341871) (lf 8523341871)) (node (lf 1144036915261587614) (lf 9371981927318366765128) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 2105473) (lf 9445723835731228196878) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13356032135) (lf 3506487) (lf 990882084149346340) (lf 13356032135)) (node (lf 59927477755949) (lf 900815592314437678) (lf 59927477755949) (lf 59927477755949)) (node (lf 13490512069) (lf 6346436652957855711262) (lf 13490512069) (lf 13490512069)) (node (lf 16040943843) (lf 135804450734128) (lf 16040943843) (lf 16040943843))) (node (node (lf 1237015) (lf 3424615) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 963877535526600768) (lf 516147) (lf 516147)) (node (lf 6510223433) (lf 900812290893873192) (lf 6510223433) (lf 6510223433)) (node (lf 2023603) (lf 130852219371546) (lf 2023603) (lf 2023603))) (node (node (lf 52229017165851) (lf 107212585041944) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860085) (lf 139651063988320) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376104027) (lf 7822284277342989189172) (lf 6376104027) (lf 6376104027)) (node (lf 68727731888189) (lf 120959567364166) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 88253503491431971867082756) (lf 1116999920575774750) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862567457) (lf 7822194192156302082076) (lf 70922862567457) (lf 70922862567457)) (node (lf 15504023779) (lf 1135043453861691488) (lf 15504023779) (lf 15504023779)) (node (lf 17249067201) (lf 8117306064141126238228) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 81605370723245044522893318) (lf 3547567) (lf 108858631045162) (lf 81605370723245044522893318)) (node (lf 91277957943850287122169894) (lf 1144021519413788718) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679555) (lf 7896044219945569435678) (lf 1679555) (lf 1679555)) (node (lf 16980484301) (lf 1112519963803762768) (lf 16980484301) (lf 16980484301))) (node (node (lf 88520954929301) (lf 3391859) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564823) (lf 109957605818379) (lf 1564823) (lf 1564823)) (node (lf 51132995624981) (lf 9150611973642008690728) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852564533) (lf 11006246948) (lf 7852564533) (lf 7852564533))) (node (node (lf 87421577519247) (lf 878296495806578716) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557187757) (lf 1135043458626453624) (lf 106115557187757) (lf 106115557187757)) (node (lf 68725718605909) (lf 9298122885732774887482) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719069) (lf 140752253354076) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6641602578041397330052) (lf 878307491728326696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1153027620231151776) (lf 9371729701549977747484) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 130307497681093) (lf 1466410) (lf 130307497681093) (lf 130307497681093)) (node (lf 3547567) (lf 1062930883168501780) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 8707601881097975398432) (lf 1138823)) (node (lf 1384489) (lf 878297596391964716) (lf 1384489) (lf 1384489)) (node (lf 8412670172896167502018) (lf 900805693824106524) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846534) (lf 15839158380) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10403094675) (lf 3244369) (lf 120953259130928) (lf 10403094675)) (node (lf 11215908654132681343016) (lf 1135014320561684532) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14027432133) (lf 6641602578033813061672) (lf 14027432133) (lf 14027432133)) (node (lf 140203773255855) (lf 129751902421006) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1286173) (lf 3408255) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 1035944475614822484) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 9371810775139363586092) (lf 1761367) (lf 1761367)) (node (lf 2023639) (lf 12616958000) (lf 2023639) (lf 2023639))) (node (node (lf 35736342732825) (lf 1116999920441557020) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808194401632412) (lf 6346391615862070296604) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 69825498701911) (lf 954873078608461896) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457138711701987074490430) (lf 8117288046444081840142) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4630814725) (lf 3178801) (lf 8191237162221244547104) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 1035935128222482476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486430125394151096454) (lf 1116978477548699676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282128667113555558440) (lf 1112511164489383968) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 99516339658901) (lf 3318163) (lf 999906876395864132) (lf 99516339658901)) (node (lf 134702591025317) (lf 1116994971498381370) (lf 134702591025317) (lf 134702591025317)) (node (lf 7449731087) (lf 7379535391378320605224) (lf 7449731087) (lf 7449731087)) (node (lf 1007699) (lf 140747421515796) (lf 1007699) (lf 1007699))) (node (node (lf 121506572230805) (lf 878300893584719896) (lf 121506572230805) (lf 121506572230805)) (node (lf 855787295844221082) (lf 1135024766928781398) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14430052505) (lf 9372062976718496792620) (lf 14430052505) (lf 14430052505)) (node (lf 17114833147) (lf 129754989428796) (lf 17114833147) (lf 17114833147))) (node (node (lf 105563922088092) (lf 878307491057238046) (lf 105563922088092) (lf 105563922088092)) (node (lf 12953575583) (lf 7895963154052764991516) (lf 12953575583) (lf 12953575583)) (node (lf 53332690051105) (lf 1117009263874277460) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023808609) (lf 6936669407425293664276) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 335897) (lf 3440955) (lf 7231970443788607258660) (lf 335897)) (node (lf 129754989961380) (lf 963865987097739310) (lf 129754989961380) (lf 129754989961380)) (node (lf 647245) (lf 756691605259616286) (lf 647245) (lf 647245)) (node (lf 13429788191944845590604) (lf 1112511166905303108) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10268893331) (lf 3178861) (lf 10268893331) (lf 10268893331)) (node (lf 319511) (lf 1026927930309902400) (lf 319511) (lf 319511)) (node (lf 114912791199944) (lf 9298059825442386935848) (lf 114912791199944) (lf 114912791199944)) (node (lf 1859795) (lf 10737811488) (lf 1859795) (lf 1859795))) (node (node (lf 52228882915343) (lf 1035935126880305176) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221977645) (lf 1117018065000661092) (lf 35738221977645) (lf 35738221977645)) (node (lf 14967087323) (lf 9298023806540972556346) (lf 14967087323) (lf 14967087323)) (node (lf 68726792364093) (lf 130855172161606) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 125905424130211) (lf 1144001176099864606) (lf 125905424130211) (lf 125905424130211)) (node (lf 96718788228421268288241696) (lf 8486276978811053899804) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15772442787) (lf 9372081021903331885156) (lf 15772442787) (lf 15772442787)) (node (lf 17249018049) (lf 882786895388868628) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 927837190347636870) (lf 3260741) (lf 882808885621522480) (lf 927837190347636870)) (node (lf 104465350049934) (lf 878307492533633076) (lf 104465350049934) (lf 104465350049934)) (node (lf 1695939) (lf 9371783745845017919518) (lf 1695939) (lf 1695939)) (node (lf 139104127590573) (lf 130853897093224) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10805780629) (lf 3408249) (lf 10805780629) (lf 10805780629)) (node (lf 2023575) (lf 1026930679290298440) (lf 2023575) (lf 2023575)) (node (lf 12544308438262509879316) (lf 9298275998224501112872) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114389) (lf 114360215797796) (lf 16712114389) (lf 16712114389))) (node (node (lf 122608365592719) (lf 878300893853155356) (lf 122608365592719) (lf 122608365592719)) (node (lf 103916399599773) (lf 1144052856904466556) (lf 103916399599773) (lf 103916399599773)) (node (lf 68725718556701) (lf 1116994970223116346) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224522429) (lf 140752387571806) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8412526040113556504708) (lf 954870334661230632) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 9297969746852769595420) (lf 565315) (lf 565315)) (node (lf 134706081079461) (lf 974896) (lf 134706081079461) (lf 134706081079461)) (node (lf 3162383) (lf 8117288053041151606810) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155655) (lf 3490073) (lf 999883785980215322) (lf 155655)) (node (lf 6912598055) (lf 1026913083346157608) (lf 6912598055) (lf 6912598055)) (node (lf 1728707) (lf 8412553052910864777244) (lf 1728707) (lf 1728707)) (node (lf 1062975421309026468) (lf 13289021510) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 663567) (lf 3227975) (lf 1062957271447273520) (lf 663567)) (node (lf 1071961176664227982) (lf 963869285632622644) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1925315) (lf 9150539910550412492830) (lf 1925315) (lf 1925315)) (node (lf 13503516619794991923246) (lf 87970459942926) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 32437673631771) (lf 3539321) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639449) (lf 1117002671837872200) (lf 3825639449) (lf 3825639449)) (node (lf 121510330785989) (lf 7084360466799689891884) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443547861) (lf 393258) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140627843072142) (lf 900805696709787676) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139101174472885) (lf 7084306412609045069848) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103053717661) (lf 9298276008120105762874) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131228) (lf 140753327095916) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335435) (lf 3375401) (lf 891800691847594016) (lf 1335435)) (node (lf 7046766629) (lf 864785695783780396) (lf 7046766629) (lf 7046766629)) (node (lf 1630279) (lf 9371846795140289593372) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 806234503185203220) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 29139004497941) (lf 3359063) (lf 140746079141936) (lf 29139004497941)) (node (lf 1466531) (lf 900822189384204346) (lf 1466531) (lf 1466531)) (node (lf 15906611405) (lf 8412490009113151242280) (lf 15906611405) (lf 15906611405)) (node (lf 17248919761) (lf 90169885884436) (lf 17248919761) (lf 17248919761))) (node (node (lf 51129237069845) (lf 138551552344075) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622825) (lf 1144030862913814612) (lf 16711622825) (lf 16711622825)) (node (lf 14967038163) (lf 9298113870836938735660) (lf 14967038163) (lf 14967038163)) (node (lf 13872496543863466164280) (lf 14898937904) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4362346521) (lf 756691608145297438) (lf 4362346521) (lf 4362346521)) (node (lf 4362592303) (lf 7895918118056491204636) (lf 4362592303) (lf 4362592303)) (node (lf 105784551419033653416149022) (lf 1117002666804510792) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140204578824383) (lf 78068547141646) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 122887) (lf 3424565) (lf 8707854082677108604960) (lf 122887)) (node (lf 33538393350187) (lf 1144008872681259052) (lf 33538393350187) (lf 33538393350187)) (node (lf 4899528773) (lf 9298185919634883772444) (lf 4899528773) (lf 4899528773)) (node (lf 7315742763) (lf 1062947929356861476) (lf 7315742763) (lf 7315742763))) (node (node (lf 117110136348821) (lf 3490145) (lf 8781650087062056714310) (lf 117110136348821)) (node (lf 6936804533563976614036) (lf 1144021520219095098) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14966972615) (lf 9371783751342576058408) (lf 14966972615) (lf 14966972615)) (node (lf 2056437) (lf 107762474844186) (lf 2056437) (lf 2056437))) (node (node (lf 121508719730837) (lf 900803497686532120) (lf 121508719730837) (lf 121508719730837)) (node (lf 1548349) (lf 126453166162016) (lf 1548349) (lf 1548349)) (node (lf 16711753881) (lf 954858784957300782) (lf 16711753881) (lf 16711753881)) (node (lf 17114816731) (lf 120959433146436) (lf 17114816731) (lf 17114816731))) (node (node (lf 15235063971) (lf 963877533244899358) (lf 15235063971) (lf 15235063971)) (node (lf 12819226783) (lf 9297915703657241051164) (lf 12819226783) (lf 12819226783)) (node (lf 12987084341976450695248) (lf 1135024762163822678) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 70926889394241) (lf 720657307058569236) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 122891) (lf 3309885) (lf 882795693897973796) (lf 122891)) (node (lf 1433647) (lf 1026927929101942830) (lf 1433647) (lf 1433647)) (node (lf 876623) (lf 774706003769131038) (lf 876623) (lf 876623)) (node (lf 15906726117) (lf 936857586157355078) (lf 15906726117) (lf 15906726117))) (node (node (lf 14429642899) (lf 3342701) (lf 14429642899) (lf 14429642899)) (node (lf 1515687) (lf 1135012668542779456) (lf 1515687) (lf 1515687)) (node (lf 14295916691) (lf 9150548923247225389096) (lf 14295916691) (lf 14295916691)) (node (lf 8121131109) (lf 120957017227296) (lf 8121131109) (lf 8121131109))) (node (node (lf 88521357615247) (lf 1143997877564981272) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311901) (lf 1117019160754192486) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846151899) (lf 954865382027067450) (lf 16846151899) (lf 16846151899)) (node (lf 141304224768237) (lf 129756331606096) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 125905692598437) (lf 783718703467708456) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744801) (lf 7379481341585722294300) (lf 141300197744801) (lf 141300197744801)) (node (lf 59930430971973) (lf 12013699092) (lf 59930430971973) (lf 59930430971973)) (node (lf 3293443) (lf 8117450179329202356244) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548899) (lf 3244315) (lf 8117504225823265783834) (lf 548899)) (node (lf 15503532199) (lf 1116985075893731368) (lf 15503532199) (lf 15503532199)) (node (lf 97926681115943860034904130) (lf 9371783744745506291740) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892455) (lf 13959618640) (lf 1892455) (lf 1892455))) (node (node (lf 663585) (lf 3195211) (lf 999907975236206640) (lf 663585)) (node (lf 35737416622121) (lf 1026919680415924276) (lf 35737416622121) (lf 35737416622121)) (node (lf 8634058124478226382986) (lf 1134993975838244894) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16040943791) (lf 103363622961166) (lf 16040943791) (lf 16040943791))) (node (node (lf 85232590957988797898440714) (lf 3391869) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120705081) (lf 1144024269602144328) (lf 8120705081) (lf 8120705081)) (node (lf 14832803989) (lf 837764095133827116) (lf 14832803989) (lf 14832803989)) (node (lf 991351) (lf 13959299114) (lf 991351) (lf 991351))) (node (node (lf 53328528793629) (lf 85771235885084) (lf 53328528793629) (lf 53328528793629)) (node (lf 103915996946589) (lf 9371720692151699734552) (lf 103915996946589) (lf 103915996946589)) (node (lf 1135028616763637916) (lf 1116998268757999680) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 9335178535360133824700) (lf 6936642382528994508814) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597603) (lf 3195179) (lf 87967909937184) (lf 1597603)) (node (lf 101166412513444) (lf 954870334929666092) (lf 101166412513444) (lf 101166412513444)) (node (lf 113812943986823) (lf 9150539909450900865052) (lf 113812943986823) (lf 113812943986823)) (node (lf 66527500754985) (lf 846758101792555028) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 83417800140907063963435012) (lf 3490135) (lf 7674737355146901635140) (lf 83417800140907063963435012)) (node (lf 33538661720085) (lf 963872584167505978) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376005711) (lf 7379481348182792060968) (lf 6376005711) (lf 6376005711)) (node (lf 140753462198480) (lf 107762072190996) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 51131384602653) (lf 756688309610414104) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064422427) (lf 1026938372113596502) (lf 33539064422427) (lf 33539064422427)) (node (lf 14430036119) (lf 9371909854331165917228) (lf 14430036119) (lf 14430036119)) (node (lf 17249018041) (lf 17180917808) (lf 17249018041) (lf 17249018041))) (node (node (lf 88521357631641) (lf 783713205909569566) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228341791) (lf 9297870667660967264284) (lf 4228341791) (lf 4228341791)) (node (lf 1004422578034032798) (lf 9150611991234194735176) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 9445881521099733975230) (lf 882783599270068238) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 90163175047204) (lf 11208351879)) (node (lf 59927477723179) (lf 837765197531136046) (lf 59927477723179) (lf 59927477723179)) (node (lf 5436416069) (lf 9298275991627431346204) (lf 5436416069) (lf 5436416069)) (node (lf 16040960235) (lf 130853897093162) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230218758660702340) (lf 3457381) (lf 8707863122861712195676) (lf 7822230218758660702340)) (node (lf 9002857884217955877012) (lf 954868683447631936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14966972559) (lf 9298023796645367906344) (lf 14966972559) (lf 14966972559)) (node (lf 2056439) (lf 122056126218266) (lf 2056439) (lf 2056439))) (node (node (lf 990895282651873428) (lf 963853892469833752) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 68723839311931) (lf 138547794247776) (lf 68723839311931) (lf 68723839311931)) (node (lf 136353804779672) (lf 7084387492795500675124) (lf 136353804779672) (lf 136353804779672)) (node (lf 9372081034554964132026) (lf 130855037943876) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 55528357437477) (lf 1026927928028200990) (lf 55528357437477) (lf 55528357437477)) (node (lf 70922862583841) (lf 6862963500321660567580) (lf 70922862583841) (lf 70922862583841)) (node (lf 12987084341976316379168) (lf 9372081014206750490710) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 141304359002305) (lf 738671705970737172) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1269899) (lf 3408193) (lf 120952453464106) (lf 1269899)) (node (lf 61026184060943) (lf 1135002772938129454) (lf 61026184060943) (lf 61026184060943)) (node (lf 876635) (lf 9297942726354516951070) (lf 876635) (lf 876635)) (node (lf 16980484325) (lf 1153030368271532102) (lf 16980484325) (lf 16980484325))) (node (node (lf 1253401) (lf 3342703) (lf 1253401) (lf 1253401)) (node (lf 1466535) (lf 954873081494143048) (lf 1466535) (lf 1466535)) (node (lf 8043744303020015894674) (lf 1134999473396383784) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566549) (lf 130852622024736) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014166282383) (lf 756690508633669660) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570745373) (lf 1144040758518464614) (lf 68723570745373) (lf 68723570745373)) (node (lf 9224371956933029675162) (lf 9298113878533520130106) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180221) (lf 14764802140) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 99517413499013) (lf 837761898996252712) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194305118368) (lf 8412499009715336232988) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 107598678076773038304280612) (lf 12013797408) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3449251) (lf 8191345242015231868948) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 7231862355198526914592) (lf 1204357)) (node (lf 15503581351) (lf 1144006673658003496) (lf 15503581351) (lf 15503581351)) (node (lf 125907840344261) (lf 9298023790048298139676) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526599) (lf 16577708126) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5570207763) (lf 3342667) (lf 999913472794427440) (lf 5570207763)) (node (lf 3288703017) (lf 1116991672963498036) (lf 3288703017) (lf 3288703017)) (node (lf 6241755205) (lf 9372062969021915398174) (lf 6241755205) (lf 6241755205)) (node (lf 17114718383) (lf 120955809267726) (lf 17114718383) (lf 17114718383))) (node (node (lf 8043618172539944263818) (lf 3539325) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526453) (lf 1026937272601968724) (lf 12953526453) (lf 12953526453)) (node (lf 134705007206597) (lf 864785692898099244) (lf 134705007206597) (lf 134705007206597)) (node (lf 2040055) (lf 15838576682) (lf 2040055) (lf 2040055))) (node (node (lf 6509830175) (lf 1035913685531148316) (lf 6509830175) (lf 6509830175)) (node (lf 7084401006900703232156) (lf 9371846792941266337816) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690034775) (lf 9298276011418640646208) (lf 53332690034775) (lf 53332690034775)) (node (lf 115457138711704186634747998) (lf 8117261024846317568014) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 565253) (lf 3359023) (lf 7674692299359418548256) (lf 565253)) (node (lf 25841543503907) (lf 1026915282369413164) (lf 25841543503907) (lf 25841543503907)) (node (lf 127008023044231) (lf 9371909845535072895004) (lf 127008023044231) (lf 127008023044231)) (node (lf 57731139051561) (lf 936847139119169562) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 99516071190675) (lf 3277149) (lf 8191345268403510935620) (lf 99516071190675)) (node (lf 93091568007182266614972436) (lf 1026922978950807610) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5302181903) (lf 9371729708147047514152) (lf 5302181903) (lf 5302181903)) (node (lf 958563) (lf 9932963860) (lf 958563) (lf 958563))) (node (node (lf 103914654638235) (lf 783709907374686232) (lf 103914654638235) (lf 103914654638235)) (node (lf 94905178124558541550665754) (lf 1117010364661170262) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711868629) (lf 8486529189186280128556) (lf 16711868629) (lf 16711868629)) (node (lf 8389615675) (lf 120958896275516) (lf 8389615675) (lf 8389615675))) (node (node (lf 864779649745649816) (lf 837756401438113822) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8523341855) (lf 6862945485923151052828) (lf 8523341855) (lf 8523341855)) (node (lf 9371950412022486253726) (lf 9298276015816687157320) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023841401) (lf 1062927584633618446) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 891803995751956615) (lf 3522871) (lf 882795691481890852) (lf 891803995751956615)) (node (lf 59927477723173) (lf 900827139535339566) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027399367) (lf 6862945487022662680606) (lf 14027399367) (lf 14027399367)) (node (lf 16846282987) (lf 135804584968240) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080579607) (lf 3457383) (lf 2080579607) (lf 2080579607)) (node (lf 417815) (lf 105562445185088) (lf 417815) (lf 417815)) (node (lf 12396644407632502292552) (lf 8412616109902717845544) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2056419) (lf 140747824168986) (lf 2056419) (lf 2056419))) (node (node (lf 18144022421519) (lf 1026904287253135384) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064438813) (lf 1035953267949748324) (lf 33539064438813) (lf 33539064438813)) (node (lf 6241869907) (lf 9298023803242437673012) (lf 6241869907) (lf 6241869907)) (node (lf 70926889492573) (lf 122059079008326) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88255274378863047984037892) (lf 1134993976845107230) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 70922862469153) (lf 7895981168451274506268) (lf 70922862469153) (lf 70922862469153)) (node (lf 15772459235) (lf 1144050653250650208) (lf 15772459235) (lf 15772459235)) (node (lf 17249050873) (lf 738671709728833556) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 96217938911367) (lf 3178821) (lf 1062963868517138474) (lf 96217938911367)) (node (lf 91277957943850287122137102) (lf 837768496066019380) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1794253) (lf 837756398552432670) (lf 1794253) (lf 1794253)) (node (lf 16980484269) (lf 135804585050206) (lf 16980484269) (lf 16980484269))) (node (node (lf 10268893333) (lf 3539315) (lf 10268893333) (lf 10268893333)) (node (lf 2023615) (lf 109960491696200) (lf 2023615) (lf 2023615)) (node (lf 64327672045637) (lf 9298185926231953539112) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852433461) (lf 103365099356196) (lf 7852433461) (lf 7852433461))) (node (node (lf 105014032031887) (lf 783712106397941788) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187741) (lf 1144050654123114616) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725987057749) (lf 9371909862027747311674) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719037) (lf 14899019870) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8412526040113757855906) (lf 900812293779554344) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1153027620231119008) (lf 6862999529118679597084) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 130307497681061) (lf 2023466) (lf 130307497681061) (lf 130307497681061)) (node (lf 3383707) (lf 720660605593452570) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 87964151791648) (lf 1204359)) (node (lf 57727112241189) (lf 810742500255236140) (lf 57727112241189) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 8412616103305648078876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846502) (lf 16577822828) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14161191059) (lf 3260753) (lf 1071977664975962160) (lf 14161191059)) (node (lf 434227) (lf 1144013270727770164) (lf 434227) (lf 434227)) (node (lf 14832771277) (lf 6862963506918730334248) (lf 14832771277) (lf 14832771277)) (node (lf 9372022478413690945710) (lf 130851414065166) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18143888236565) (lf 3441023) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526441) (lf 1117009265149542484) (lf 12953526441) (lf 12953526441)) (node (lf 52232641470535) (lf 7896107278036934131756) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039929) (lf 13153894448) (lf 2039929) (lf 2039929))) (node (node (lf 53328528777241) (lf 1134992877333479452) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298010295745849426076) (lf 6420178592157042720796) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 53332690001951) (lf 9298113886230101524552) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358985951) (lf 8191075022739054264334) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 11074183301) (lf 3211569) (lf 882793494874718240) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 1116987274916986924) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8486466157489704943750) (lf 1134992876326617116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757367775272) (lf 98417296883748) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 117108525703317) (lf 3342687) (lf 1062957271447568452) (lf 117108525703317)) (node (lf 103915996881045) (lf 1116999922454822970) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027448519) (lf 7822257249148155150376) (lf 14027448519) (lf 14027448519)) (node (lf 1007667) (lf 87971265249306) (lf 1007667) (lf 1007667))) (node (node (lf 121508719730843) (lf 837753102903230488) (lf 121508719730843) (lf 121508719730843)) (node (lf 1126004373065261234) (lf 1144031962425442390) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711868569) (lf 9372080991117006307372) (lf 16711868569) (lf 16711868569)) (node (lf 16980599019) (lf 130854501072956) (lf 16980599019) (lf 16980599019))) (node (node (lf 105563922088088) (lf 900806796221415454) (lf 105563922088088) (lf 105563922088088)) (node (lf 17114341567) (lf 756690505747988508) (lf 17114341567) (lf 17114341567)) (node (lf 70925010329681) (lf 1135023662652194900) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023808577) (lf 7674539170375017906196) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 598041) (lf 3506491) (lf 8191201135623248773156) (lf 598041)) (node (lf 15839109284) (lf 963877534318641198) (lf 15839109284) (lf 15839109284)) (node (lf 745549) (lf 9150341752166807830558) (lf 745549) (lf 745549)) (node (lf 13429788191944845590572) (lf 135802840219716) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10671562903) (lf 3195245) (lf 10671562903) (lf 10671562903)) (node (lf 974871) (lf 1035933476740448320) (lf 974871) (lf 974871)) (node (lf 5839167571) (lf 9371846801737359360040) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 103364830920736) (lf 1859763) (lf 1859763))) (node (node (lf 86440483642843358226989070) (lf 1116976279800709144) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 35738221977629) (lf 1135032459752079460) (lf 35738221977629) (lf 35738221977629)) (node (lf 14832853203) (lf 900822186498523194) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672658419804) (lf 140750776959046) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 99517413499043) (lf 1144021518340046878) (lf 99517413499043) (lf 99517413499043)) (node (lf 96718788228421268288176160) (lf 9150359765465805717532) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8634112179769926238370) (lf 9372063008604333998182) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 1157564759124410560) (lf 990873288056373268) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 927837191354310794) (lf 3293509) (lf 999902477677985840) (lf 927837191354310794)) (node (lf 130854635823270) (lf 900818890849321012) (lf 130854635823270) (lf 130854635823270)) (node (lf 1794255) (lf 9298023791147809767454) (lf 1794255) (lf 1794255)) (node (lf 9298226494919463764140) (lf 140749501890664) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12416393365) (lf 3424633) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361316282518) (lf 1035937872303685643) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12544308438262509764628) (lf 9372062974519473537064) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712114357) (lf 120957285662756) (lf 16712114357) (lf 16712114357))) (node (node (lf 7010483411371519295630) (lf 837755301926486044) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100906021037) (lf 6346382606463792283672) (lf 139100906021037) (lf 139100906021037)) (node (lf 105180088500219139439820828) (lf 1135009369001033786) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 139104664527069) (lf 15838576744) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8412526040113757855876) (lf 963862688562855976) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 581699) (lf 7084387479601361141788) (lf 581699) (lf 581699)) (node (lf 130307497435301) (lf 2023472) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227925) (lf 84665616908314) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p34561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc0368b3305ba29ec49d87c101ae2a7c8b689b285bb1c5c398832906460b744fb894285bb1c5c39882df05ba0b6c17287c1137e1f04194830105ca0b8c38b806f1602251c4b386310e7a0d143d687af127e1a0434b85270b5624dc370892b06920a3c2e8819907b2184c43690f59236234a4dfc0d7137e018c58649bf8e7a1ebc2d58063137d2cce037806d22b6035c5998ae713ae1f040c485ab16f52cce3e389f695e72c8c3e38ace94bb2a6c3e38a7a9297149437f894b150e14ec29f8a0f94fe018c49d494b804e1bfc00a86fb03f61bf437c8525091611ec0128a5d0a7614fc2c480cf22fe2bcc507894a95e72bcc0e8895700c62bea579caf312ae258c4a385770c6e41a2579c0ab1faa15dc8c44aef92ce1ee44b1452d804e00743d687af0d2e1a44296917494bb009c37f80150df607ec37e86f90d8e1c5c292848b08f62c445978b3b03a22cac2c487c70f7215dc5698b3f20d20efc31587ad0d222cca306c525065218342a08a0b8a6e2bcc031894e93ff282c52e460d8a4a27fc194860d12962c4429d8a0f80c62bba505c28f07b127fe18e832912762a1c29d806314fd1836292860d0e260174580460d86460b9c172852500da283c4ff8ad3154e183410190f514b927fe29289ff16020c8c29d8a0b13ed43be30486030ce607d2505c53b0a4a283c4ff8b0101561bdc18082e70e2e282c36b861f22fa1a443e387c121de1d0c5bd4a0f93fe0ca45074a0b85ca0b8c03783450a4a27fc58080ab0dee0c04173806d141643bc559860d0406298487ac693050d43be14f87c103562b140798349100e0ad43f9884a94170b9438b8a0a96030ca419182e50e2e250c4ad8aaf92a6456c3e089670e7a282e34887ac93ff0ca419182e505c601bc10289ff0c1a282c553c2e505c601bc55783450e921d0c59f87bb1675283e4ad8b330a76018c5804a0b941624fc8ad87430689282e17282e300de14ec0318af7154e1f041a28749161927fe194832315a6250c29d89f780c62b2a306c6f7053e0ca43968323060211ec0148015074a0d24170884f0fee210c15a82b30156072c0e681d1129e24cc4ab853b083e456c33e860c8a4b01bc5078717140643d44f9915d0f821be450b87310e7a0b8c172830106520c743d787ad068a24bc4f585950d2e1a444f781ab053e279c50583a50e26081c29289ff0a6e16ac4fd89a70156035c079885585c243bc40145258e26036417088550fe622bc872852513f610a42a089f6a1eb280c38b806f004e007419187310d8e1b3437186fb0df21bf437f8a07142627ec4f587b9053e285c1df87af0f5a0d142ca86970d2227bc505821b0e6e1c4c2e982ff01aa14b44ff84df21ea43928cbc2170d26188a8cac6f90e61464e1df873d232346143d7518f80ba259a8c6c0611619462e03789a313ba29cc5238ac5020e0d5c800c2392001236636d82fe82db435c3fa88d881db009400e852d02da03b28c4c0631611461e5958b4708522bda8c2c48b090601bc0368029004e007400a85af01ba06cc0bf51838e120b328b0c05d22c146064af8063160945fe4a9917d80c62bda8bdc0a71fa145e60bf85aea2ef01744b1517584360bfa8b9cea502463ad28b8c7f3100d45be02e895ea2db16ac0c4516b8a7a45a65a5848b09062b8c88a87c70e322dcc39e87ab0f5a0f2c2d75167854a1c643a486e0a2cb45940e781cd151d459651b81d1143d458e56d81cf144d0a0e38985d3050545860308946a2bf0a8c16442cd85460b328aeca1313e61f1c501515b92a6258c3e38942a2b33bd48abcf0722ab09347955153875a454611c8737066b0a8419a514f96b6283c013801503f228fc0e782891de94536013801504c2097c0fd838307222b8c8a5c7c716e545260369123a246451e04380851e45451650780611609450e48d88a6a2831cf43d6513f80c2283a141c4290c290a0614082f3050544f607e8143038144ee0e2821aa27321f4400c8eb100144de2b18114858f0a8c16347918f221b1c3c65135854a1d0c1a15133854a0cf2898ce87011e3a52897c3a707c20b84877886c8c0f1c6c10985db0c3d0fe630386c90c190fd61fc82e507e933366688ccb0f7a3332896c09d022944ae3838602a2530c9411951278a5610ea892d1070bce236e43f863d0fd31fa446d51239d2a02447465121a20a441c88fc8e1223b23e443d511b863e08cc88cc2f307e1445e38a852484ef09dc170883b1202214a21ec405087944565bb8b4b0f822b8a889c31f064a06fa888ce8d011a3a1a118c23105ce08d206ec0df01ba16bc2458030a21f01b403e510d842e175430f510b947618bc4f1423d80d608f2884c9091059441e1fe84990bce00dc20951058932179c3305103862e0fca880c8eb116d43fe1fe84990bda00f420948338fd220ca87ec64f091d43ee43f8823917a208a417c90b105d43e62b4848ea1ef1934135823ca1eb1b0c454891111e9220e4848882a1e7191c33050f185c2210c877c91b109d1ff648487fca1db242440550eb898a01f2874c5770dde1d8a463c8c9118d439e1d282a104720d2c19a50e589be1482871c71b041e0bfa870c3c50e920d0286fc1dd03da00c286ec3a903320f82312c2170c49436e181829f03a60d741594dcb8e261c546e550d986060d241ed50d78ba6184a86ac1d903ca00c2390c70f0e41) (ReplayFast.packedGroup 6 0x5b48a24e39963e2a5c012801513360344056857d14fd2c46013801521dd2bbe0b68b1115de2cee29e914496671c0433786030dae1e1a577cb1102da14945a584830052007459b8aef15c644548b487c716e61a4434b873d16ce10fc535828f1646152459987870e0245348a74b3388f600a400a866f0d46109422d4b238a862c14214863121212bbe5a581b50366266c5778579163e2c6e2a19144962305b48b78524960314d458249478796251a507c347060a0a7c15882b5039a1bc451f8b730716070216bc16d00de283c4cd8b0105ae053c1c98385115b2dcc57187c716950b5e580816d141e266c16b82a3091611ec013801514ba05142c4870505960b3c18b91150e7a22b43c44b018a4a05b45078b0113352c26382878a960302f48b74a878fea21ca507c11d05ae122c23d858b02da0b5c58f8a0f150d2bce08f8ecc94ff01bc53f4a0f82da0b5c58f8aaf02da283c58282a30a4a009c00e805d12be0c6c29e80f915de06cc8b591150e320f2c348869722e92bbe59b8b4b0916120c4e985af0b3e3db2543ca87155f15e45a54aa7a2e63a8a543cee703462d2a53fd1731f812976245847b00de052c0a483930b11283e0b6913e9417175430149f787720cf216bc16d0a4a0b5c59b85350a7246024dfc06312bd251e037806d01d245b2188c3170e160a8c0138015128d0b5e0b68b4b0546122c241806f0a3a0b5c17b86cf0e320d142d68b77222a2af43dc859d16e6392c71c8387065e396216bc16d16961c2c1518525004e005416b831706222ddc3dc8b73128f0e1c16482cb0a1e1e44456c66f0cee07e2188c7150e1601b41df88ad12be03644df87ad0e922af4188828114d50c461508311062e0a8c10183ad05c2213c42887f70fda200c42d894707e60b2c0c580a501e526fe1df8b4b091611ec34b8a6b12c60e1c1c1838506e62dcc51f899b0b1e2af414482390af641ba4b1c31707e1251e1d68347070e0e0c5b99151147d22b61df83170a3a1c2c1518483005200740618543230a0b2c582843b0f620e0c1b986910d2e28fc55e8b6714d608e4214863120e90b5e28e8b4b0e160a8c2418029003a2b8c88a91690f8e1a4434b8b7316ce10fc53582d700ba257c061854305962c141c8837b085218c451f8abd047241d216bc31b22dd05b6292816d079e0b5c2a08545141d0b5e1e7816d05ae147438b85250916120c037806d151622b437d873105ca0ba41918a7b14ba1f0454f866f0e7a1e1c3c487af136645e2456c3cf15162a0c28e8029004a122c2778717091a009c54789470a8e24ec06c88ad0e620b8c172832314f629743e08a9f0e7a1b843d686910bbd22b638a87170d8e1be452e8a9b0f722a7c1df87ad0f5e1a04348859515264394102862b21ae22b446bc8f111ad251e1e78a8f005211ec00a842515162a0c38b848b0a9629fc1948637081a1cc437c8a9b0b1215dc85c47538e2e1bec4a582e70e610f3e38b86ff063a1cc20b6c0270556005438b89470e621bec0fd86fd0df21b8c36686c70a4a0c1414f82d70e2a01bc1e7875312c62c8c58b87b903a22c9c1df83450f5a2aac340869106aa2c6c15982050c5605b442649638a4a0b5c38b89470e621b8c37d86f90dfa009c155801503f61d4c1e7847b0052109436686c70a3a00744b18b5f0f722d8c1df87ad0f5e1a4434b918504360bfc07683f692c711ec24585890a3a1c5c0e88a8712c6151c58487b9161a0efc8c8496383a20c141558025002a033c4df896315de15dc1df87ad20d218ac4adc69112b526fe14f871501b202ac15b8fd5108616ec3fb89f68ea711ec245858900520054212830505560a7c38a802516262d0c5a784df03a22a1c57b8547019e254c05582b71faa3f5c7e988430ea6178c47943cf805211ec00a8425060a0aac14f8715004a26fc5058b1316862d3c0e88361056621143f68805150e2bdc2a380cf22b603640558fd701e60f3c1104a0b937e00a423d8015084a0c143e38af316be0744505915b0a8e2c24543c637081a419a505c29f01b202ac0d582b713ff253c07949bf88f6122c2c48029002a10941558025159e2b5c56d8ae703a215dc831840d1596151c067915b01563f524a3c525060a0aac16b87150a3a1c5c245848300de01b4012801505c60b9417483230e5a0ca44a38541019e26fc5678ad712861bdc05580d913fe2a8c5058aeb150e1cf43d785950b5e43940bf88a703161fdc40180f2950f2b3c37b8ad7091611ec037858915ce15dc7f88fc11fb60cc41104a0b8e2a147424584830f2616741d885ad04423fca4ffc06f068a1d0c3a48ae70f722baa4dfc51d05d20b94171805d137d23ce3fb88f30d8527de45390e49367122c23d89b2937f00a4012848b09de1234241847b00de01b4013915b12a62abc3e089670e7a1b843d785df0b5e19bc0bf87870f1226ce0a2858a929f1834402494b8baa18824a3c32922c2149249bc86f0c1b244442242dd8e921eba110c305053e089c11090f1056d0b6e3fb884f05c10b5e38b894b0e62183416d82d7063a0ca4191830105ca149416e85410a762c445438ad3129e2cac37b80ab154e1f1c3e081ab06922cec59f82b50e7a21143d687ed0d2e21bc4ff42dd8e2e252c398860d0652149450582dc85bf21c4480882885bb1c5c398832922fe1c5c39883290a960c7419182e905ca)) (q (ReplayFast.packedGroup 6 0x278c4998a23143e07d405383530cde45947e8467d804e005412d867d03f5392e5888a469c5f0a8c18b82ca856338bc1584b05960a161c4b98b118cee0982582c027002a290c12d82610ce607ea0cfc48b08f601bc0cf81490b1e44d45828b111c960fd47174e4b80de05245458953131e2acc05383531d592c460379135029201b415182cb05ca0ba418b817f1c5e254c4c78ab315ae27240ce834d162138be3de87c915d6289c58dc73d0cee1e22582c06f08f6122c0a4858f226a01b4013801504862c1415182cf059607e417282e9062e05fc58d87bd0f922bac59dc73d164719bc3c44b1b80de254c4c78ab315ae27241b1819d1623041c7fd4b05848601bc23d848b0292163c89a8027002a07d45828a031516254c4c781cd105245ea582c06f02921f241fa8a7b12862c444c1482986d20d444bf419f843e161c3b88785105224bc501896f0f92067c4f98387160a27aa414c3470e1e0c4c4148aef16362a2c4a98a33131e0a7c37580a707160ad456b8845033a1fb47e38fc91f9a23f4323872700c6448258dc3130f7a1f24580838b12e624cc50f8b11833e2c160538ea496030d1c037806d14f6289c575894313060a7c375837f014e067c55182b51f72211408387ed137620141e5817f01aa03ca577c387072229fe51387c9146520a61898347091a00a4013824314fe0a8c1c3837b15de254c5598ad7131e1efc0ce83a5052a2d4c1ec871910e21b843f7882916020b3417287ad0d220fe42ef4b018626009c00a81cb03f217545a3862f040a08aa577c2a30486009c00a87bd0f922bac4a18aa313061c640cf86e115de0b340fc85d515be18bc7754aef8e3201bc03682e505d21eb40bf86971376294408382391fed29fe1218347004e00540fa8af30f9229fc53d837915dd2bce54587f30c6a0fe45a14aef8f7a29fc49d8a7712f62a7c0cf8719077e1eb434b8a4b15cf08e476d4a7f839a1fcc31a83f91326255c0cf80a71f89087e1a3848b08f6163c16b8389043e283c1c2816c941f280c3e18a1282db22b40b687f2915b2a2c3e18a9a8fe70c4c387829f0dd60734292c72705660cc630688fc85af0ac45a787c515ad0ac63e187c915cd087e51987c3148505b6317863502da1f0c5a18aef168d05b65af8aef16d503fe0378027002a14940b682d7152e0a7c18280ff0ae2087c158833116961fcc28785870a1605245b983470de21f1c571838906ee28fc0fa8abd039a1cdc15988470fde244c3b286590cb60fe45ad47f39696257c54b848b08f601bc0138025002a2c7c0678589015605241c6839515c628fc0fa81ab039a3f12198c52502da0b5c54b80ff043e0ac4245847b00de0cc43f9884f8292143c2c447f381fe0cc4427816d05ae2a5c5b98525043e0ac4245847b004e00543f98a3f03ea07345a585890f721f1c28685390a862ddc5718b05077e2bcc8c2901b0b8241aa3f9c21f07121fca427c48b08f6142c2c447f382da22b4198c52502da0b5c54b80ff043e0ac4182829f00de01b42c38b4b163e1bdc1988347071a0e041ca8ae3222a2af451f83a5039a0a5415988450fda21bc1ec819913a6037c1e5817e866305b407f821f0a4a0b5c54b82b100de44d455e833106920fd4571433182da01bc10f852505ae2a5c07f82b1029202942c38b1f0dee15c4182829f056a212c3f988a509fa137c59d8b3685630c1414f806f031605145a5916f035e06d44e98ae30f8e0ea414d8b730b0e44d458f8abd0dee0d241ec886f0fda211415981cb039a074451f8b5b0cfa098a10fc0ff0a4a05b416b8a97060a122c23d899b162229fc0c5858b0b1e142c2868b1b12be029c10f8a0f108a1fb440280f301b2018c5808b36843f2a5c0538305053e01bc89a8abd06a63f947178fd91f7a2bcc1988b050a6a2cdc06c80f3100620143fb87ed109e2114170821f05612c6e07f847b0916162c0b68b1a9623009400a850f01a129fe0b6899b00de01b453f8b4b033e063c0d2895f13a62b8c06f83bd02fd0616245847b0b1506060c082f5030929fe0b6899b01fe0b5c54b8a7f1d492bce318863716ce2d6c577c5d5162129fe2418029003a02b40538b1f12be142c29c854308762c147718eeb088a3b8207fc16d00de2bbc07f814b133626fc5a58a7f155f3b9c553c1271d7d29fe03785c515e526fe0378aa681ff29fc0b68525155e2c144df852502da0b5c5778a7f155e2c1407f8a970916120c037806d0052009400e80151336032429c80f716962cdc21d8b231c72392c2d68b77226a06042ce8abd13a60d4c0c79038964714e459b8ae322d2445434b869114d62d9c1478b229c972cdc5a58a970916120c037806d004e00541c58a3f03ea073471c85ad16ee06042ce89d3031e406271cc719232503fe012801516e626fc06480ff16961ee43e38b7715c60efc1fb49bf817e26fa557ca7f0a4a05b42a1916e94ff2bbc292816d05ae392c54b8305163e1bdc53f80a5053e01bc012801501a205341a382b510861fdc41b8e3916e60e345718395147e0a541c08abd074a033c29e91690d02445472c8b67040a1a5c535823904e929fe037814b133602b45578a7e9cb301bc0128015019e034429e814d071a45a434891149c732a5c58f86f7053e01bc01280151c72052c0a680a5019e0d1c29e82b516962cdc425857709be1fcc45284fc9c97) (ReplayFast.packedGroup 6 0x1ef4076819f0e3e009400a82d7144e27cc575867706261cf43c68787072a2bbc38180c90a9a2c044a381ba81db03fc0768b3b12ce283e57587c916a5259e07f80ed05ae067c38f873d02da280c4a98ad712ce18e431a8b1b15ee2d0c2a684191665259e14a83130e1e22b454587050f161e1c1a3837b072619bc559898f16860e940ce86e707b21c9c46ac8711197240447f48ad86ba1fca0b6c0ff05ae1cf4121806f0f9227cc0b68a7b0cfa1fcc1a38351226a2a8a33ec7190c5e18d456f8adb0ba31a442ea861f05e61eb20b6c3130e7a1c64387848b09060a8c38287870cb219bc8b18adb0c6a1b9c39388fd0fda232c2f785d10ba61b8456f86910f5a1eac1e585270b5d03b60cf80ff0cfa03b4549816d0f86259c54989a314de0efc38c8a0f062619f41a388ad11aa0a7c37581cd0fe6267c159862f06ee210c5b58ac10fee1a4411c83ad10b21eb4399833482db03fc0768a93141e067c33e83470e3e2d3c45687f30c7218d458d8af716861534383841902d92d3e549896786e6259a58dc7190c7218bc31a8af7168e2d0c34885d508621872579c0d901ae2cac4a389c89527286c5a987b7169d286e3e187bd16f5259e5078fb90f862b044d1896714dd268e0368e2a92cf0a2411c8f06925f009c00e86910d2e086a46ac11d141e19f41a38243004e009400a81f5019222b41cf8967125e0ee438c87490f5903b607f819f0cfa0d1c1218027004a00541c6838706f207d406480ed12ce1c641df873d11aa1eb44bf892f14ed259e00a80250192256c4b387bd12a6268c545496792ce2a7c4d1c0a7039a3a9a4adc98f0f7a268a46ac015004a032438c83bf0e7a1eb446a87f3125e18bc348899691ab1a04189870f0d221a5c5498a4b0c5e08141448239075a09d441b883b0fee1fbc47d88d50e4e1adc309492f839a1fcc3178ea7014e256a076c015004a03fc0cf867d071a0e1c0648379125e280c4b789eb0f7a029c50b89bf077e1cf41f480ec8cfb090c0378027002a27dc7dc87c30f7a286c50989ef142e1e4439e867d0cde1e2c0a781f9140e1c144b789eb06ae28ee0e98ef694373ee43e187bd13ee286c5608ac5077e2bca50dcfb90f861ef450d8a3b077e45dc579c7190486009c00a87910e7a19bc3c587ad03f21c1434891651e0218bc31a8b569477090c013801513462dec1ab87910cde07e45b181cf1ded286e8c7806f029e45dc33ec025002a1cf43c587030e0a033a110c9c914c2041c800419f81fe1c7c245847b004a00540cf858b0b12153411081470286033c382867d14360c5c1f983bf1f721ef45794a1b8486009c00a8b3b14361f244f9894315d61cf44a38789137619bc0c981f922c63b6250dcb3b0486009c00a8a0312a62b5c5a9873d128e1e244e4866f032207e45a181cf1db119f623d848b0b121c141fa8b3b14ba28cc58d8b52844303fc38f819f0a9a1c7423d848b0b12162c387806f044224ec0a491351f8a06c47dc87bd0cfa278c4998a23148e26ac18982a10e7a0efc3d680d7075e1a0434886971476286c102829100e609da33ec2610efe38bc33e4fc5967629745a98a7f928e06fa52ec027002a1f241588a270e0a1c043bf81fb04c524ee1c6839514fd088607f871f033e153423d848b0b12162c0378027002a090c49d814914ba0d1c1c6838103ea2cec11087c914f62b3c4f9894315d6073405589471f8a26ce0c989ba84431c7c2a6870f14062c4c4a98b5315662a2c56b86e9128e1fcc05583a51392035c110493b92761ef47dc493b88f6122c2c489b312763ee27ded171120924ee3e4893b0e7a2bce8c78a16927701bc89a8243004e00547de877f127619bc0fc8af3059f0a8c167493b80de44d41218027002a38bc0fa893b00ba27bc4f589fb06a219bc0558fc7140d24ee497893b127e0d443f9866f0c6a255a7dec06f226a1e2438287011fa224bc49d893f1f7a255a7e8c243004e00540fa805d13de27ac4fd8a0706a202ac7e3c1d31fa13ef631a8b0586a21fca579c243004e00540fa8acf13e6250c5518a7b22c602ac1a88fd0833f03fc280850f0a1614340cf8b05028a087c3b8878515e6070259dc7bd0f7e2b5a579c34701fe1c3c0138015070e0e2c1bc83e307d207d45798973143e24cc51980a7053e0c2437587bd056a291c42287190fda1eb447e869122161c9a579c0ff16761ef45798a029677456403680ed05122cec3f98a9f149638ae34b8280967701b4317863507f22d5c5328b630d220a02076c027003a24bc4f789eb142e25bc38c87af014e1eb407686910d2e086c4f382ff047238aa582c027002a2c141218fbd1c5e07d44fb8fc70f861ef459d8a1313d6285c7ec873d0f123bdc33781d3140d2cee1218027002a07d47f28b3b1fb23bda7f2cfe502d927de03782a513ed3f660378587226a20a47ec897a9fcb01bc54d8b7b06a20efc8998ac09fb30d5c53b4b3b848607348b28b3b153d3f5639e87889f8f090c013801503ea280c4a98ab3151607341a88fd102da029c2c3898e9f7b01bc16b8587226a3ef403791350486009c00a87bd0f922bac4f98aa313061cf41ab87890cde07e48b18adb0c6a41827deca0315ae2acc14a834b1e392c165828fb992a601745014e59905623c44814b05891611ec3e187bd056238bc582811d0b1e01bc89a8027002a392c39e87890cfa))) (q (q (ReplayFast.packedGroup 6 0x209e38b87f3864e1cc20cfc0ed063e067c110c7170e61067e18f848b090601bc5a58abd152e266c5bb835307e20ef44e985b30b46041c806416d8e0605b43c587910e7a067a0b6c0ed0e0605b418f806f226a1fcc39e876d12b6209c4148ab306a60fc413083bd077608845194829863e1ef41f88261077a0eec8c547f38e0605b43c487f3033f256c0cf882795161ef454f419f80de44d40138015033e1ef4562866f0cee0d4c72581fd14762d8a0cfc06f226a009c00a8ab306a6067a3f9c0ed0cfb0c7c2e8c3bf07e105b60b6821f95161f2453d416d92ce1cf43c4806f226a009c00a816d15662b5c1a4819f8cde19dc0fe8b43147628ca0b6c06f226a009c00a87c90562090c414866f15b603fe0fe8a3a81db01bc07f870f01da087c296819f0f92174433e896713e61cf4189816d226a2a8c3f88a7b0dd61c9c47e87ed108a20ac4c1882706a61c0c3f982b090571bac3e4806f226a2a8c15089f3062605240a680a514ba073415b4827959e29ec245847b004a00544c1858b01a20d4c2bc80ad1fc51fc6245847b05461c1418d82cb0f1602f435bc0c30b1505b610f80ff0cfa259c39e8719033e1f244f985d10a5a03b4245848308f600a4013801d002a1adc53d82a30e0a0c6c1c98aef072205b42c585010a1e14e42a186e1059a2b4c21d8acb03f2175456f84291eb11ade1a383130e1e122c23d86eb0fe61c9c49d88fd13061fb442282b51436162c2a18a468cfb174407f819f0a5a087c0768b6b0fe21ef450b83f5153e0d1c1c58a268c0b278c45345d181fe067c3e487bd0a5a087c076848b090601bc03685d116d6285c31c862f0c6a2c345b78b630a7a1c6c2ea87010cde16b459f8603030211544ee91970b3e29cc0cb80731f3d17464b389f30e7a19f20cfc21f01fe009c00a8a030ba2209c35b862f0c6a2d1c5a185d50e0219bc30281f50716067a413c21f0a5a17443f8c38707e91ade5018a8b0d6e27dc0cf8ab3160a28ca35bc34707161fcc51945d181fe280c189821f01da1c3c4b38ad70e321cf44d585d116361adc39388ff12061fbc3f88871105608ac4138a8b115a07445198b43134619dc3808a610f120d1c1ca898f0342234e1d383d8904f072c245847b05461c1418d8a0f059202f40618aef0b16073c3c3866f16851ade189870f0d6e1b8c37386e90dd62d0c5898a8b0cde14e42a182a30636030c50787870396140411586e1104e17543fb8b47230e234c30a452d843e03b407f852d12ce27bc5018ad713f61cf42e88a9296370a3c4d18a608ba31c643178635168e17445a14a93853626ac18980fd02021c3c39389030fe220ac11581cb141e2a2c4568a330cee097a507c705059927ee4f780ff140603b43748b130a8627ea4d5c06d040208141018b47135629824f7c21f01fe14b44b380ed0f9227cc4f7853d148d27be569873d13e619f418991490e1e120c23d84dd0a862b3c374872711f61fdc45389ef130606bc4dd859f01b643924f7c48b08f604742bc858b1edd259e59d8a0e8a5b03b407e821f01fe122c241847b004e005450981b5036614b41bc838b03ea27bc5498e39229213742a184590b16259c59991651d4e2c6c3de8a8b015a2c4a58dca9f015a2c9a549c48308f63f024f7c21f01da03fc241847b12b627ae7e08e38934f14f426e452d81da06cc0da8101043e03fc245847b134e256c71c83bf0e7a14e4296858b0f15269e07681b5043e03f450980ff091611ec4d38e3913d6162c2a189ef14061ef450b49ef93de27ee0308af693df1ef48c649eb8f2227ac5498a1693d71ef45498a02934f27dc07681b3036a087c07e8a13091611ec29c858b1636259e0378a0313f627ac4d3896713dd2c6e10f847b01da06d424585390b161e4407e8a13152701bc01380150cde19dc0fd91651dee3a9c497c12502623b3210fc0ed01fe122c241847b05ae2a4c1908719077e087c58d8b4f16f63b640d9892f05fe1b6c3d78fc58b5e3f0629e8fb989ba4522497c0ff152603b416b83bf1db206cc4d187190916120c013801d125d3b6607680ff05ae2dac549492f843624bc3d887ad0b5e1b5c295861c96f703e407b89be96d70efc19083f6969f263c3e1899e937f286c4df4b1b81fe0b5c54983bf01da0c840da83f68a5b1c6424584830d8e1b343d7852d0b5d087e07f82d715260efc0768321091611ec2c785890a1614340da821f07e521361e2878c8feb1fd442642b5853e0ad2580c7190e7a1eaa575c28d14a1228e48888a2955f021c74b4a4780c22b2a50dc06f155e01bc50d4a278fe6291a50dc11f025a3b32509c2a3070e0c5c38282ca93c7246c47d49ab8d220f24143478d80de0c4615287490689067e1308027002a19cc0fd825a81db3ee4076819f01fe1f0c3de878d13560c4450d8a470716392a4d5ca1313c60e2c499c6770f210c4607f87c322ee1e341df87190e7a1eb4076819f01fe1c7c0138025002a1a444d5854d0e060c443c5878712760e2c33780c912e624cc88581f5143e45940538fd693571e341df87190e7a1eb434880ed033e03fc4a38a2713561c0c516c7870d464522513c3bf0e320a8c18b852c935701bc0138025002a033c4d58791029e19dc3378a2d12e6442c0fa8a1f22ca02b47eb49ab80de24ec1bc838b145a25cc51189ab143e259e0568579020e3f023c6c0ff0f92) (ReplayFast.packedGroup 6 0x2acc4e9c2930aee1f1c850487396e62d2c53587c7108f0a4c79743d985420374426806d050e24ec38c8327079e1cc437186fd0df621cc5378a9b0526211c1ec4873805211ec00a84250542213449d873713a621cc43a891713d6296458b8b1305261f1c853908b0bce1d824f5c87310ea245c4238a8b0f8e43a24e9c3dd07b21f1c1498a60908f21c448088470566072c11849bf90e621d448b497b8f8a25ea06ec18b00de00a40138015003a120c03689bf030216ac1e5817f01ba069c0d68952937f06540d689c8935724044234983869e260a4c7c0ab0569216648d8858925706644954191832206ac4e44983868e0d241a58a9b12b6290a4bdc30f0e1e1b9439288ff120221c41ee8347069e0d841b28a771446256e0f1825a92770e941d38a4e908b01bc1bd91348fdf18b43198b568f1b0324158c2bf046109de1078620846b0eec4df421f814e063e4ff82b481ff1c5c8ca40f781ee03b4013801501fe0c7c1c58387031e087c355418f81ee03fc1c3838b01da0c7c0138015031e087e33781fd0469063e07b80ff070e0e341c5837901da0c7c0c78347091a122c241847b004e005435984d3043e062c1f182310466072c0fe82fb0416083c380869f0e7a1ebc3c385950ae2162c13b8543056225fc53b829f0f190ac615082b10f1a292c50f87ed84720a34783478d86121bac15988450fda201446185c912a62bcc05380f28563263c4bd85c906121bac159860d118509de241847b09b9087e07680ff063e0fdc179823281ff03fc17982e50f1903fe07688a702da1cf438c818f01ee1234245847b0052009c3d6869101fe087c382839313560ac4516421f914e05b4426895b05421cf41a38277072e19dc12f81cb03ce1fbc10f86e70dd62a3a3f7c7ef0f922b6c3138ade8fdf2d0c3138b4684ef0d1c0a2893b12be260a07fc027005211ec245848d01da03dc453816d0e7a1c643d686910f5e120c3f785af0a4e26ac13b8677072a1acc07f89bb8a6a13724d5c73d0e320a8c38289bb0dc219bc2ef427781da229c0b686910d0221344ad82a100da0a1c39e818f01ee0d1c241847b072e24ec4c187010cde1e1c3598587028e269c13b89ab15d526ee39e871905461c141c986e10f0e177c2c5850b03d60fe213bc2a1068e0e5c49d89830e021e1c2c3814713562b7c528820704ed26ae03687c915162c4c4a989c914c202ac0c880731f1909de150870f14f629444a189bb061201cc1d680d704ed260e4d587c915b629ec4c18ade93572a2c5a18b4713071bac0e98627043d1fbe037806d02fe0ba417c878d846603b20c7c0ed114e01bc036818f02da1e34426895b0fde274c1e5817f128f0ba441dc2f904651fbe07688a71696063c57181990f1a01b40b6828714d61cf438c80f7091a01bc01480270fde28fc33b8391072a097c35580ff1336079c3488703020e177c3c38e350fef140437047ef80da08e40398f988f1b03b4453806d031e05b41438a6b0e7a03dc1a3818b0f1a0e4c1c8837b147e256c0de823915c60a2c1d3816d0e32251c1e59169166e1ebc34086910e2a16545b3820704ea20dc41c883b0fee1fb43f7886d10b622ac1ec90e705a61af4290478d831603b4453818f15c601b40b6828714d60e9c07b8347152e0a7c1818983037a0f2c3c683970cee097c0e581e716b61bd415988450fda21bc14983d893072b8c181818b074e05b439e8347028a0e541c08a3f12b60a2c1ec886d10de1fdc3f68859108a439c35a90db16b6257e380866f0f0d063e07688a701ee0c7c1bc838b071a0e1c55e8a3f13362a5c4c1895f031e1fc40d989ab12ce02b42a18b1e831f2ddc5a5848b09060fdc1de83bb0b66274c53585a3031e08e4810495f952e266c18f8025002a257c06480a7135627ac1de83f693d701b41f18e831d523aac1348a6b137f082c13e49ab96ee2d2c245848300de16cc4e985a3020e3f0a4c1c8a7152e266c18f806d050e0efc53583f704721fc44c1895f014e3aa24c1c48308f627aa10fc21f0a4b1c3c184852492cf120c23d8fb88fe3009400a82c981fa0322158c48b08f614042c5428787921a5c0cfc20b050d03de07b83cf01da03dc15183190e0a0b240f182cb00de44d4245847b00da067c39e867d0fe21e2c287858b0a9a050c4a3895b1c560ac24adcabd15461f2455942b192b60ac451f895f13a629ac571819105260d2c81142b18f920ac44dd8a51032e2b9a4adcad71466298414c834b047241b2456c6d90f1503de07680f7114f1c5c193919490571c0459140f781da03dc414c2f305ca08ca07fc48b08f6009400a858b01a220a207bc0ed033e1cf407f848b08f6009c00a80f70b161e2c3c887010cee07f41184829937e263c4c187c9133503de0cf873d0e321ebc076867d01fe03dc414848b090611ec0d78fc481ef122c241847b00de01b401280150292033c07b817f1f8920a653f854c833f03b488d816d92ce445207fc0ed00de009c00a870301fe161c3c58791029a1b3c39e819f02da259c18f866f0cee07f43f9c3f105e608b20cfc7f301d905b603791350916120c013801516962af454b8b77222a06c44e985b30cde19dc2d18b5b147e07f40e9835120bd03fe381806f226a03b4013801502da067c39e878910522af454b899b06a619bc33b8b5b01fe28fa414c7190fe5067e076819f222a)) (q (ReplayFast.packedGroup 6 0x2b062cd80051581207e464881e958312b425a8ee51ed212ac54b826104f6095457183d1158205342b48a0315ad2b8e0978f6095832f445ce8bd907de064c1908b7e800b166c0028ac095bf091c83b4ac1896e12b45608e95095a15747728f6715af12b4233845d04aa2b5c0a981791ed61d64551c66311ba24244058aa295af12ac54b85b30d2e291a002c59b095a3d9c2cd84b7095a2b040028e94958312cc2568f62800b166c12a845d08ce00143318a4711ba242440584ad0956288c0a981791dca2a8e23484651d9604840868a93865e3c3a523c4b5095a3da2002c59b096e12b474a859b000a1d4425a84b3095a3d8c2558f6908c7291c0bc8a22800b12dc2568e95096612b47b184a304aa12d425684ab08d2119c232846308ba3b947b48f451446054c0bc8ecb1eca048422285e7220a2374470890911f2202c43d810b000a104a2cdc59b1e652a2e24f855d1582162245ac8b51135291e0368a2302fa2a8a2cdc59b148e2a4a52cc2f507dd291e7ad859b1516291c3ac8a590d4a3d7a52cca591eb92b4e29a85ac948f291c2cd8a8b1eb61d647af86a51eba12f474947ff91f21ffa567c8cb11892b2e405890910ed22ae48088aa958b14d42d74a4789562a2c2cd8751093e15742c48a47158315740b885af0a6a29ca55ec55d0b1d2a8e2ae87a10b1216b438e84e30a6e14343ef83ef05c62a7c24784090dc244cc3a74a9f8cae19543704a9b82e2280a54bc06d00fd2a4e7ad875d1ea92a2e0488f52950709845e84a7f94f6431425c90c294f712c425790c68b37166c0428e9294ef050c2c54a73893e1372537c02d091d29ae3d485b294c31d0c19f4a4388121b82519c32107dd28b61978a2d06e220b448488628b4316ec2c0459b9e6601b404884ab08ce11745218a470b3604742d0816f02ce05ac7a98e071c123d6c76486630252049446e8f551d62242424f882d09ba28cc22090eb1eb2007c009804f05fe448407d8f431497146406545a18b360474521806d0956119c22e807b00fe007c7038f5b0cc62374484882d0b423b2408a81130ada0f0419f45a1895601b4519807e8b37291c521846908ce119422e859b02a6059c7ad8ec90cc62374484880b021a0cbc786459b948601b4255846908ce119422e807b00fe007c0268267149638247ad8ec90cc62374471890911d620b445b8a611eae0984786823f065a046c2b1856b1eaa14cc2c085a10b363192530ce070ad216cc08d83c914bb1d2419f4a5989723d5a525c4ab00da292c03f4a2d88d2119c5164a5188ee16cc527c3c904fd292e521846708ba3d6c3318a3322122372523c08d1dc52196471837111d62192521c2551eb528fe285858a947720b4484883c916b242c45a4a3388d2119c1338f0d145b0cbc11f4a278aba16ca511c55d1405287e04e8569022916de38e87190b6d286e38e87190b59285e17786df0c3d236e46d8412941f1434396854c902323ac4084a038f4216ca3b5c76b0eee1b824ffc72f0a9d27ee1f383ed05fd27de15482a7006127ce34b87de93df1cbc2a64841917a21024f1c1710b5d275e02084a30a32107a4dbc16b02de0bfa4d9c20521ad239645e88e4935f010c21145b18b6a11fc2d849a3890212242d746958d2a1a3424742dd8e320f1416e47af8e321eba4cfc327046525fe15180bd06360b2a4bbc06f067b0a9419e487981fa070216bc87905ae452c5a5496b80de01b449fc2e905ca062244bc89708e123fe423889a867b0f0c19e4807a0fe401c19790708a5b14b48a4478d80da08d2296cf0700da3a340378ec30a5a201c79789b308f6120c26e878d036223fc792814513ee3c743ac832f1e5626dc35180730502293a47fcf0700da3a340378ec30916120c3ab8f2b0d460a047968271135e29840ae87c31e4e29ac29d85ae8f1b3c1c0368e8d091611ec2c78f250eae3cac35182811e5a09c4530857b12ed14b64038f2f1366122c23d806f002a009447f8ec3127e06c40d9899f0b1e3c940938eab0f1a14b249fc06d1d1a01bc761848b0906275c0ae80731e4e29bc4d185b291ff3c744fb88fe900f26cc1f58f1d13ee201c47fcac100de3c1c1978ec2900f26cc1f589f7100e06c449f82610d4e4522403c9b3100e0fac4fb848b08f6163c47f896b02523c924b5c96b12fe0cbc4f1493f927e25fc1ac8972927f0d6c1b78a2291ff01bc761480787d601bc0da8ec313ee23fc4f1832f100e1f7455e480793ee23fc372880691ff26dc1978f06900f1c3c4fb87b5128601bc03689e3065e2acc49f80d7062a1c9447f890512022324462880701e60294891814f09a615c42e749e38916120c0368fa702ba41c43ea85b29367250c76e491993c624624a9c90b11bd0f66037806d07b124de49b82b49287062c0368083222124ae0e6904e832324ac56b819112a524ae4d9892b128526ce0d589b293d71bf441349e7877e1f541fb43378542041c19b49d385420cda4c1c06f00da0ba4172817e92f721b449dc91b123121e616b8ae290e70bd41fb4847921621e2398c0d9225d0f661e3827d05f205fa143c28701da3cbc14d82931346279a143c3cd109a01b4143893b01ba0f6443982d712f6211c53743d980da0a1c4268719064e0f3c39886fd13d6274c4c1830307b1274e23d848b0b122a6c5458a8313a6292a4f5c47b091616245608a4f1556) (q (ReplayFast.packedGroup 6 0x423f3c7e700211f8e3f180108fc31f840084ed980de01b40c04ecf87fa11442f38037166f126459b42778e3609da758c719228126be20189ae9d2b1c6c8cb494b8e36252a33ec7d50cf9392e03791369c731c6c886411780de045a089c06f022504660378118823701bc08d4e3588a2441a21fc405087d10e6202843880f301b403c408180da02023d5c7190f550d16152834486870a941a147b38e321eca3d6c7190f590456037811489df101c277441f8806107a3d8c7190f61028e15480a285970a8c16546218e361882312c71b0c49187638d861c9b971bd486d461f8e36187a311c71b0c4510ee202843a8bbf10242ef441d88061072212c4030849108e20184228843100c21041c9854e072203dc06d00f52dce03690ea8a671c742994a1788062dca03ec4d100f91b5636a8a1699fb1f5c45340f78f6a03da076c7b501d92dee3878dca96ef0bfc07d82bb01912dce02184a30a2e18042124b6f8992123a551c5611545275e202845513ad28fe2518a3e96d711cc23f858a91db22f44764b678946100c285842496af1e543444b4f899e15744f14b4b807e07e25a3c6450d112cee266855d0b5d2cde2098b27a23e1982591cf31163f179c79d47fb90d61fea13cc4030946142c021841e83ff1d742c041f783fe00640fb407d80da013c13c807c96370c5c19080c8961b13942b74af382ea0bfa551c55f0dc129fe53f84b3096a432a52ec8331025215e170887510ad2036485880c8b3700ac06743d18806127420f40058b3612dc1e880051d1d202e036856902f229722dbcedf1d8a048c79b400587a2166c00284b31e7101fe203848e800b0f44002859b095616dc03f8aa28b6f16dc1e880050b362a8c76f8f371e7a2b9c35283f50f223d041eb875710152bbe201804308412bae8548757215916de25580050b6e0f440468ede95cf09247844aa3896a3cfa54dca9b025204c47c54a9b9f2204947cb4a1f80de287a545c2a521c122de56c8aed0f7a2b9243dc8b711d621f222ec55d0b150f461e8859b096e3a74545859b000a0f4412a84b71d421d6422e84670cc6238447c887b096e12ac54d84dd0882116474d91211d212a6e25b849d1d22111c8838e9a9517166c25b84b5000a0f443528e9e94d70c7c0e04a5d954604524b1cf6d02523b3a1e8c0050b360f444b184b31ef129663a387ae94a31d74331496384aa12cc25584671eee11348908f4911bf127422c84dc907f33f467787bd1a0116d67fa84f9217d0f46255800507a220fc03fc06d02e201fc13d86a5145a16dc03d8013003e2b8c34b84770ad216d426e814f0a6a03f40df8963019d20fe2cd84b51f0a12ac00283d10b6e01b40b8807f04ce166c25a846708ba095452884dd1ee61d7433188df121620fc52c829d04523e0252cc4ab079a06f40df853d01fa16bc2b4814e94a312ac036817100f6013c528807e948f033c0a745b780da05c403f855d151616cc2db8ae30792291a4ddca5902050f462cd83d1011a26ea1a0c2a507860d024ddc4b31dd10f46002859b096a12dc25583d113762a6c52e8e87025e3a5a52ec11d14ba04865738121025e3b3252ec56902f201b408a81170b6629ac1548a5c95cf3b9c0948ebe95373bbc0978f729377047424f855d0b1e162c54d87030d4a1e243d289bb0b592b7e4f28a29051e287254dc11d1dde04840958e9f0aba01b476a8ebb02f244b2541c53b0b59288e36b86570c421a7a231c6970b650f462cd84b708c60f4474e44698b8a16021e8c46908c6288c77683d1160a001454d8179029a1a941fa8a82953712ac35283f515de2bcc2b4814d150511a6231859b096e3a742318b0509560014511846308d22c3435283f502f201b41e8855d093e2a6c5738f8715d62b7c2474b13854a0d02586c4631dd911a6002855d093e118c511859b096e12ac2d984691d392c161238f1695e711a42d94aef80da11dc571cae30b65118e046846295d7195c13087891a2e347437c87bd1a312b9e34a8adf84c228a254dc55d109e163a234c06d0d2e02040118694867f0a9419f44639446001423186a504aa0fd43c884691de20f4c405c2611a3511a63ac875d2091118e51180050b3612dc56f8e8702a6127c0bc825508d2119c232845d08c6198c46e8ebf1212202c086832f1db5118e255875108c62a6a56fc55d096e12ac2d98ae71d0d2a6e3ac8ef0948f1f348a04a238b3612d40468eee800b166c2568f350b3612dc25680051d2920b61e98370800b00142cd84b3095a20b40b88f62905b166c0028a4700da12cc256882d14463d8c08e8f61025204c47658a1f1d65288e7b1811d095615745118a6b145b06f40dc832107e120b62cd84ad09663d8c2cd84ad1ece166c54d8aeb095a2b7c03684ab08d2119c22e807b00fe3d8400f82670eba3c3c3318a2d11ba3b2c4848569023620b4196823e9583004c5604aeb895a12cc7b18a47095615742d98ae780da12ac571c69700fd2a6e2cd84ad09663d8c2cd8a4715c60f4c1e680050b3612b42558f6b153615a40df81bd01fa053a56fc25515bd2b8e25984ad1ec60f4c25684ab14463daa002c59b000a12b4046903691eb23d43614ad7804207e2560c02103e92a8e00f807a800b166c25984ad1ec6166c25b84ad1d2a166c2568f670b3612b40028ee508ce117412a8ac102a605e47b0875d1545) (ReplayFast.packedGroup 6 0x22ce45985809177046445d8114a39f131426e423f902620cc11f4f978272392a215c04b0855160e2b481690b5d02ce7cb80b306aa160a8e6c75d0b053f462ac8fd0a39721ec2c148b990d222e28e4c3eb0381471e0b981bea38b0cbc44b8835047d15fe208887b0afd470e262816700f547062488410a37f191c12051bd809210aa8ddc3cf03e946e63738720a36f1a4c8dac2170c3d201606c830701e6200c40291430c1a148435c82b493ef15a408b4741806227dc10882fe85bf0b7c1f0473f8e7e1d0424750db8082115486d51b3876a1e628d8c627119d46be009802103f946b613d816f152d46ae135823ea353100c251848ea34f1bac39351a58e76274a589c3b91625419e0289066a347036c2cf9116a3431cd43cc519f8dde0c341b0898ea33b1f341e486971d613ef637480f31f7a1c928cdc7bb23330eac1ee4db38d2a1eb24bfc39312fd36be382897e9b5b02ac079434182220d0266ccdad19b633643138cd69b5b36bc31a862f1b5936be6d9862b1b5d465e1d491958f8a0c3c39288d507b9464e39e87ae8b4315542d051918aba1334247518f95461db42c45165808645928b6c3ff22d946362dc84d6a317184431ec63d0fd2222a8c4c3cb0f65461e2e184d6a30b1d442c44fc3899e05c47e1518190a245fe46e86629347268c2d683cb0f5944de89b8ac491770f0c45d517d8272158c2c5517b820203e417f5179826a05a45625177899e05c403d517584ce2a5a28bc6530ca2145c28386e0a2e7214444c516f849a125432385e90cc2075c412c82511cd45b65798645229d45ae3d085b0a2d31de42c451658bfe2d9a0ebc1c303ad458e443889c9fef02547fb500182e2400259bc3fd166d45862b48186a217442c2474a1f82f2287a8a5c70922954036806810ea2bb1d0c58950fba1f6075a8adc22911ed422e25a908a82f705ec03d51558ace1594893485790ae241a8a8c64710a1453e443888ea29b14bc21d514b83e2457a8a2c647111944862899120a2830c24391513f85f209fa59bc5e7166d1d2624c841082ab02540aa43c58e920f143d651378786046282fc03b20bd44b62b6856b224f17d42fd86e0a24b142c890c455083d447e25c8850a22b13bc370511186360b2a886c17b02fa0bfa7fac5bd1fe9442e08c874b067d441e2ae8588a1f30784018415582aa43de2ad810aa1df134403d50eb809a013c17f4f8b808611dc2b6856b0c021092579c4b51f1505de0bb8af2a1cf429c24750e589be148427e88a3115143861e28749067d436e2528513083d436601081faa187101486150d780aa0bfa865c0950161431e29384ee9f8f193c0378fc694ff17fc53f50c5841609fa861c64f16dd42fe064870b019542b63a18340a153143c06650a78ca6194437050a195461b84329848ea1171934446507f8c662f1283bc403094a123a7ecc4b51fb141d629484ee969712945a5506f805607e25a5c5ff15dd034e5a582ca819b034c00b80cca0db04040e0506b8eda1b82336c1670101106625285f50bf6106455185910cda123a834c56b0dc101fe3bf876d154601fc370505f892e417a833c4cb221d418627c80b0a0bf13e4208504f808617fc2125049878a1d243d950378baa187a811c167029d408603d804d05fd40662898424a01b20442385001899e16ca7fbc55b112e205408545118ca61944281c5030a221b827fac5550afd3f662f584451fb13f9644188769fc717ac22884129fb3104c3088877110610b27ebc4a50bf619fc38184248fd71fac4404fd1812a049c085423d838608f27e3c4cd21f13f1629584389f87004c03d4fc1847a20d444b4fb9838a00c2491c86112453e7e0208424923704d448d46018bf21804370441589f210525bbc03f16ed3e6647686869f2f15647c6c095021d3e2e308842c9de310b4774c68715c723b44454ac5813a045253fc4a3008214642124a7b81ea03ec17f4a61899210ea511c4d1152d26ce26580510101246e04e80ca922300ac064490f8996014403d490b89a22b8a484c4cf1589236e1fe88da92031b3c51145258dd6149247cc7b5044123de228912491eb1c4c4d948f1848a4552475c4c7224d08ee035823a848301ac12048cf8e26435a30ac7130c29184e389861288230ff4208423f80d608fa466c06b21ed10561fe8414881f0ff4207441387fa104a19cc2a106710cce15083328a431c5429048c98e2a4392392c70f0e491ca638787288e471c3c39147278e1e1c9a291c7150a451e6e388879a8f3b1c443ce47978e221e5a3ccc7110f3104260348108821f01a4087410d80d20432216c3ff0859042e034810a85670a7c15942b7853e0ada03ac06700e910ae1ff842a917b0e9486c48bb854a298243ac87514fd202e267880a90eb12b453d486190ea218240bc875102d202643a880885c32404170486b920223323f5c86b0fd521a64358868906b21ac41a482590d6209240ac86b10292236485888c915f232445748a591922292450c8f1119d225648888f491272444487485b9222216a41bc91b106d206648d881890cf22f443344e191d613823f1c8f90fc5221e47c888690a3242442847e192121f82448c90911751b0e47b86c289c322842704471912611c2447c89108e12236447847090a722542384851911a11c2170c85305c11f9642882e080231f9400847eb8fd6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ed4436886f1276224c93290e90b460a1e1a3834f139a25dc55b419196862d8c56d83ab01da1ed424584830a6e151459785ad032216741f0897b0f35060607b8adb16c61c4407687b50916120c503828f04060c2c0c086bb0dca1bbc5ad8b170a6e151459785ad12ae0644398418181ee2b6c503830b051e2d8c1d580ed0f6a0ed44c9818103160f845a1886d127649942d189cd035e49aa0c0c3b5132603dc56d828f06162d8c1d5875101da1ed4037806d050e0d1c1ed886d127649942ca81811686168c4e643b581ee2b6c147830b16c60eac39a80ed0f6a0d9c1ed886f11261d8c2bd8b42850f122c23d806f109e0532134c71f0fbd03de5b1871101da1ed41348a65076a03dc180832306420c5c1f6831f13062d6c4ab8a8f140e27343728725053e080c06b885684d32d8c39a80ed0f6a01bc036878d0776281c3ee8b5b050209f437283130d020be439288fb12761e643cb83b70b2a495a07bcb63076a1cd43a880ed0f6a01bc03687dd16862d6c37280f7140e0c4c39288fb12761e6c2ca85a30b3a273459783bd01d2062207bc0ed0fba2d6c5a187b50a5a03dc54782692366247c46588ab0e4a1c84169831512ae09b410787ef15f6150c29e8b1723c62cba136c22f03c6497451b426980da09ac1378e8a81ef0ed438880ed0f6a01bc036829f0612435c47d893b0f321e6c13685950b460b6c4e680d5077a0622076d28101ee2d7c0768b630f722d0a076d283250203dc5af80ed091611ec0368287046a0c7c1df8a650a5a0fdc92e8a3707060e2454787f124ea264c5ad88f90dfa2c5c2c8857d015a3f6c1348f90850f4a0407b8286a5074a0407b928316c64a14143c28715b54a169418b63250219f40765283a50203dc5af80ed0f76446c56d5249a4922ada940c06d1d433a840428f2ea4ff1514064527d81b203ca93dc345073d0f661ec89cca4f31bc415a5277861e1b941a7873707ba26fe4df8760a4eb1f0c5a152738dd60aca938c31724df1c148af526d817a0522935c05d12ad49a637590d6a49301bc924526787921ec2932c7bb24c71cd43cd526180ba281a92fc3c1068949761468299052e299456d878d140d496e037837f2269496649d8798a4af06244e649978c5e265a8cac6e5232949561e49192a4a71df42c74a4b802a009452552518e761e6a927c3190e1207ac1664ed98e76168c3cd419183163b640c842df86160b7c115524d863a0b2a925c31d0dfe457a924c3c1226527162ce85a31389491e19187d30ba126ee19081b5137549163d181730b6548c62ac832f246229748d5524387120fd2466c1c3119949063c186e0821b156419792310016043291fc4870d3d475620291d488d70f4c23551ab8c9a46aa91ec31b058d3f162638fc4a41714ac90551458926451291dc04b15e548e645a8580a2e745cc26b4ad780262b5a216c4b508593ba625a8ee9085923be41a88eea46f175430e446d81de06fa235c75b06e10036235800d08da48c41979235902648ce4198240a4630cbc094810ea45f0c64163522d857e07d250fc13b143d48ae0a083eb07411a163268684a45317f42fb86e0a44f0fac358522586120ada8dfc4b1092223fe82f88ff230d45d6102861494df07145bb479d876e1e7230ac5d30c290cee037856d067629ba577c6471d9d214e24e8aee88e307e40fb81c705821b8211dc0690c8e093c197847110a62044419810f001646fa0ffc12f0b7a155424d81fe821b43b4884810d0476054c8ba51c1806e113c8e05223894e12243348590a42b12fc90a442d809210b2910c07b037e013402789faa43f45ec0df521d8d92146a90dd0f1233d48660b3890ea42f11dc26e521588ae1372909c171121d4846202845511d545a62ae84a722d136b61838daca41f036c46444ff8aee1bbc27f520d8e6a1e5a86bc3090e49014e02990d68d0b1e54342520b8aba131c2d6401980560064067459b807e166c0fe4d558456304672c8726972b18cc3934b9189be13f25c0cc11170202a40538d5497032e445c04b6f880a2dba5c8cb91015a2e52904c051099610ea903c32107e529be5378118a1b3004c86c520589821372901c331056d48062518424a3ff00fc067802b03f530465c08bf9015630427dbc4a308393ec6262807a9f5f1e143c186029f4b1ba43924fa387961ec27d0cfaf1f423e8c2f38fa49f5f3ebc2f585ed1f6d3ebe7d885e91f5d47b6300804308490d8e1b1836906ae353a5e8d1ed1a0e2f341a48bd09a0f47b41a683531a0d47b65e78d0506be342a689cf1d049e3c1a684d1ed1a3634241a48d12a3db47b468583551a0d47b61a783611a0943962cf90e48ccb030c8f6465f8cbe118433251fd8286146402080d0a3f71a4c21e50af88a642ba8fcc1450efa163244fc811113d47de78e82af1de947d67a2808b1d2147ce38e87170a9947c60738030a3df1c6c38c869ea3db1c2c166425784ae3c728f5cf2b1d3a022c7b351e984a23c0a8f3cf010bda3dfa35fc93b0e220ed48d986bf05b547962868aa28d871fd436151e38b3a23228f0c93b118101d602584b700e942be228844d215d477e12982551ded45063759140a3bb2164486425784ae3bd28edc03f0191476629984310aa1475e32284b110a1475602888eaa3a7211c82f51d18ab216028a2c555095e22322c9c06b228916362c684770b25) (ReplayFast.packedGroup 6 0x4aee93780cca2730eec13f47ef8c8a1fba078d05f227203c295cc2550eba4602938d2a124e14ade1df87b0821b04a408652b58e960d0a959c61b087d4ac60928f8ca55f02740c152ad838e177a955c6470492198a88fc06b223d435e03490d690cb0f4c43252a980a214ac21f52a783f600ac06852a5805607f2951c0911bfd4a86048808f1db94a7e46b8902a53323cc47d4f998c8a4a62209c4b50c22104a46dc38f03f5104e2f386450932104c59388db10fe0a247cc50d78ab2435a89fc2f5227d4a763ac929b90fe239432f4ff780d23fda80dc3bd07120fba398c5ed0bce406a11fc55b0e61042611f8108a53300f42f68253164d4a5e15182a703f54a562a18588a5270bcc0c152918c8e48c2947c13b02314a3606f82fe95e7220c579528b8c8a2c9a944c559025208ea943c3c104fd4a162d587dea50700ac0fa427b84f626ca92ec3c907761f7a830c4cb24b903c6091803701e2025483051d7899e05e48eb811aa1e70924879528184d61a228c0c6452301219612a875910ca198a434c86911cd49de87085b29feb04b47fa5275813a04ec8ed4ff589f23fd2939c563022d49c6772808d1e4548c60349230a2df15a48b74a43921e290c833526b84ce419a932c44f1eca11147a94783a3ca162c3c18aa2a3cb163c8f2858ca1f307cc87c506f802e41ba930c15122de05320bdc04d02f5497638d871d00a210fa92dc167022d488e25392230cfd2b2e82f8acb1fa1495e2f5884583862112928c71b087d428625390a0a49312c426b52318ab6214288fc5550c9a447a916c04916bd40462ac85552021489615482a50231481e07280df23b5478e267817900f5392e09c81671c96475e00f807aa35b027409d803f057e0342834c56d20d1469e23b91a5891219fa3f5c0490fd5466e2678171152d465e3088ee8a2f3006c01781f4a2eb0ae40fb516f813a046a8a0c473090219fa89ac70922bd4496890843ea04326dc81051218e3a03a417f50fb894e1e140a28abc96af12e45ab50e9857e07da422c03d108914b63dd852c921701b448545b7960216da145c6f70515437612392309a0f1f1493b468589721a121b1c3631a0d435e24a91d69f7b0c547de50cb8dca465a845c06b21153f662589186885700f47ec4331896e10aa076c3090661003e37680ec801b003c0064b958dce2e527f1c24915dd138601a8fe288031004270441580761052292c29f0a491e361de878ca18f0c24939504f8762494281cc62b22e940663759224a01b0c248d34ffb876246927edc4d123593ee62b290c69f23010489048f58c5623d2593c499164e104a76cc38724e1199618d866492ff1c144bf4daf8df6209a5b1c64d0481034e06981f696bf11145794b5b8ac604e42c74b4387760a12597c5550b4d2c5e384860295f729ec06448eb880a23aa56dc03f24592ade24f91ce951f05a42b481370229299624f921494870f1c13f4a378c22236a503c8cb10b9273605b8030937f14ac5a7499391e624343b14983880e290a0aac11f02a925ee078811f2195255e01a895692ef0ffc2aa84b310a1256e226916c92af089c8b749438082406247cc56922f1215e2b18139147d213e252904e909b128c8924845a1f6104a215c44708551fc6295854a8fdf155488f4799889a2bca3c6c1b3240d0cc6939833122811cc6034832f0c9a403234ec09d02251a6620280551f71106e20d8603094e146a2dbc7b105ba0efc1ce45378d321a74247452d8e6a26fc8cd43df9ff6057481c43db8e6e1d8a090c1210b6d0f662cf920e851702b42bc8b90850f1c2c061911084db1b9c31a819186261c8a076c36b03a60aca06ec06f01ba2d7c0c88347226a2adc0768a37069609b456d41a5862a3e92076c0dd16be03b40d287db15b5069606e8b5f03220d1c0379135156e0d24547834d132636bc4ab895b24c10646076819104da2b6c3da806d050e2adc1d281a510da216449d83db16c61cec19a87990d020a04532827104d63a320c8c0dd16be03b41ec806f01ba2d7c89a8ab70e7609b456d83a501da1ed40368b11146e3c740c8828b10da299449d82810d021e621edc0dd16be1f3407643d98f9a2d8a1dac50f059509b607680dd0fb62d7a0c8cb4301ba2d7c07687b5051629940c883b4834b0e945a180dd16be03b43da826d034a0ed61ee830f0fae2d6a0d2c0dd16be06940c8899314ca0e541458a36850f03745af80ed00de009c00a925b108a44d43a18345146e07f43bd83c122b20a2c532426d81ba2d7c07687b5074a22f41ef8a8f16860e4c0d2899281ef0ec476c40dd81da03dc06e87d515b5037607b80ed0fa203dc4268ab7074a0d3c5ad80dd23290606465872481ef03dc56d818114ca09b41a3834f249109b60c08a6516c603dc56d83ab0ea203b43da87df076a1cbc143830306162a3c503820b04da250c1ef4287876a2d0c0c08a6501ee2b6c5b1919b0323062c0cc83d8830303dc56d818103220d941438a36832303b407b87510fbe2d0c56d8b630e6a1ed40c882d3061a255c2a2853f162e2cbc87491e3228624320c8c0f715b60a4c0c843b581da03dc3a887df16862d8c56d83ab10da0ed449d8b1724ca14dc2ce8b2e850f0d1c1b0895b151d064607680f70ea21f7c5a18b6315b60eac39a87b503222c5c1da83db21ba0a1a1dacb6301ee2b6c1d5873501da)) (q (ReplayFast.packedGroup 6 0x1a163cc86110d0a222a9acc745091d09e622c8278a6af1a442d65355808203f4289891aa6a7167c79c535188ee16ba9a7c4d1269b01f47ed9020a0db0fb483651d588ae475240ac1c70c2e20529a5c0911e691a6e11284970d354cee308826b1dd14be62fc850292a7010499d488d898a392a207c5e70c8a12641fe8953108e223420792f8815f00ec05749b785460c644db523b87421d0c1a24687a4762b8c3088645096a1a1a46dc8db03f14d2634b83c90f594d1e1dd83c7037d0a161e38284a68b0f1c89053438f72363a9a0c7b70f7a364299ec31f2579430620690c0a3cf4cf48f3533f9e9a17a477c533d8bce17ac7815113927e444a99dc4590a260f427fac4971fe94ce602a85d8a66f143c09ec563027a162a99ac7790b1d4cce299854ca5cf44f40a190a91db24b9a8f1d1e302f2475c943c04f250e2a5a998c1790b65176e10985db0c412116122884497ff1f741104bd1860e02ac15b436397a20d8c5ff8bf706962fe25ffc35d06a22ffa762c03f057e07f2070c0df01c201ea658cf371d5a049c7624835906a32941468cb0906b0a4414b8d02902b19442ef44eba21e0f1c03d40e789d6039c051410f902a20d4087532f80a2132c21e50a9828603f4854532d854a0aa40b3813502254cae0488dfa801315a415282a900114ca63c292d8a64f089434d53258c9e129c8c85323848a4c62004c1690235001e004800691af235c42452c58c421a7a957c04304b20a9c15185ff03f94a3e25390c2a3af15a48eb5277982e0d545ff522d808621322ecc5d90c3d46161e589b295e704b47a34adba6124abc0008af311b9250e2ff84a5128524464888adaa2df15a493b916ea28b124c8a2889b231920c60e1806b10612d9e18d92c49347010c5b344818902149c4d14fd98946285c02192010bc217e432e8aa323093ee62498fd88f3301243cc48eda20e3ee43b8468591da1a125b1cee1011e3d12418c095065e1f8c4188b628c7b111c2f58611044e18f49164fe5813a4a3a4adc049096a256a434ce351fca48b2216c611089a089c2f4863d0859197e434865e84570c4c11553218e0a0b3a98fd0a7262118fe3f4863e94bb29747c648bf902a22fa91ad2351df14c7651081d1147148d61268f0a96c7070c5b145758ab6049419781c30c9a092c91a8f8c83af09340eb440f8aea103a0bdc4cf02f54c6e3238f189bd737b46f582fea63337dc6fa82fe946f17ac51b530b8da2072269cc491092e3d8269bcd37194e18bc69c524182ce4c2a456c6cb11591dc63b89240a62f0de408c5315982630fc3dd8c4091b31b3c46c516197b22e742cf8bd690f3046c0a7439782820afc1cb45098a12027c065446da2c20462233c38f019d11960a088788163115c3f840afa0be21f440084f9159602540a9846d016101663a0821505fd001e0ea800700b202ba120c46508ce043e087800b048129de2ae8a76a627202407945a18eb61682988c785094e19fa911c78524454b8e15492e2958b04ec562530f85460a9c0fa52eb89e24baa986c22703ad4b5e15192d6a61704dc0db53098c8a2cda983c56f091d0b7e1d582dea5ef04d497b4d558626355226bc5bf09ad4c160b492f0a6070f3c0fd40b590fa200405a53018bda3c0297fc70922214bf60a192e6a5f7127c2c752f98c8a197295dc0fd0286143c95d92e6a5ef02745bb529b8bda4a6c87f52f3a5e6070297ac05311d54bce06f81bca5e314ac26385aea5df03bc03252ed8b121fde28687f688d31d5c2345275857e49d2975c49f220d4ba60b381bca55f1914882446388c6466a939c13924e5473627c85552399026e04d92aea5cf143c2c641bb81fa050c2c681bb1db20332972c409038e00c2971c2a3019d4b862b1811aa5bf1c0430552dd8f364b6e8f085caa5b305142c652d7862e0bfa969c051099610f4968d067042e290a918c4b9246109761c1825ca59b049443251ab865e46aa255c4ab1e463d9c7b28fe31e1d118e0b884d10aba118a84fc07b003e032418b81b6a13b42748468611213d454638e87190b61435e03e8fdb09a20a8c18b9020937f09543ae865e908b09ac32681c31f811a6e2f58245108912ae22784aa8b2f223447444ab81223cac93885971e4a26fc25584b1095a12bc7968f211e4e014434d49bf89220ff44df8555259926fe6fd8dff09220ff479384cf02e226fc796864521ae3f64797917702f6013c4fd81bf01fa45ec755924520be3c1c2a9911d00d6223a86bc3fd1136226442390d720be3b0c47c8eaa937f3c9c0b884cf1bf637fc248817b1fb601f48bd92d1037e135c4fd85c31e5d165e4df859693b701ac8a849bf895a12bc79089bf1e4d165e795849107fa4b4c79392d71e5a19142cb8f210996392c761923110ee4b3a2cbcf2b25ae3cb432292d31e4e12441fe92d909ae4b3c43b8883246246f4761859d0b3e165c0b381390ac6496c428904913b54b6624883fd11362264423923123823b0c278813916d6392a96bcf2b25a63c9c24883fd09a23ca471a88771c964b567619291a5223c1a968d2d111354b4e5a7851d0a563c848de888525a3211c967ce351e514b368c6889b0b263c1a965c0fd2593050415f80cc8d3714ac0b885b1087e1a6c040518d895e4632963c7cf1d614b1614382cb0e0a1632961c14125830fa40e052bf841608ba95ec3bb07e1) (q (ReplayFast.packedGroup 6 0x314a83ccc05278e30fa625d09b216e433c7f19078984330846255005975a01cc5f84fed9fda18dc83f4fed988a18e45e04f95a72e0ef49bd8f9508ee4e6c08b4fbf9efe3ca412a8f3a960b3cf45828f2a9f2b4e6c7ca4fbb89f236fa7cad397077a4f3c9bd8113022e007c23f80811f2a4dda7d6cc3d180a3104679c7211232413a60fccf3183d3e569bd9397077a045c18d869d05961bfc2b18a1313ee19b49d1853d02060ef41f392e1174e3db47be875b189e4f1461f4f8f987a30e431a8bbe8cdb04749cb83bd26f60a1c33683f51f1e1a7409087db0b1936ee6dd85790af637026ddcdbb0afa37427c7c66d13992abe5578f6096cf04745b389f7125d19b69cb83bd279e4dec07e866c95373e3c7ca8fad15363eec0458fec9f5b3eb40458f349f772a6c092808b201d3e5678e8fdf024a40127c7cfbf1f1e022c78e813102523eea7c7ca9b1f1e049c7ca4fbf9e6a04c40948fbe8cdb04745b393b90226045c00f847f0cda4f5e80e93d9010a4f5c0988e82a7b33c740988eaaa03b3c9404280911d2e40747b0534ba6963c729ebc08501223a3c80e8f34a7ab3c740948ec2a7a733842be8ceea7a311cc23b85b292c7258c79c539786364e5a9e7c31b07764e5e1f7939725ad43be13e90ef04fd4f360d983bd0305105e2c68416a7970eec10a92d69bb70c6c05b8ddaa7931b2c16553ab83664eaa9e3c35917b14f163de8c52a78730f461f93c18f6e31029dfc979040625c2959c05509924aca9dec4050806116a9ddcba70b623dda936c1b524d94ee608e8b67125d41be34e811320de48f29dbc1c503f14ed623a84850b15355607e892e9823080c6aa422b840608ac18986e9182144c6898808701063b92658ce1b25ad30965e380611849308e60e8c230f863092497c92f19612f565ea8c0306b230c2907c5a5241d4ece8f38f4aa7634ecc1ac8c0b17ca4ec45db53b397662f2c5ef93b184064e029d7d3af15d63cf29d7c75b0eb242ea60dcc1b184a15dc60e5265886e4ea272cce59045542ce93290b1089642ca9d6c7dd079d30066128c0106b22f4a9d5c3bd08d94b862d88ba71e713086610862d0c722f0a1e8c84f07a24b8420f4c21977218bc61053a989de4e9e3a786e0a74b19bc30144838906123434f53a38e320efc96b4ddd8f7a1f0c6ee53a1980e2f6c5f7938904723c229cfc43500ae288c311539d87761c6c10b92d688db11b40bf4c4b98462f143188c4a895301845e244178ce2105c26d84a8a7370c6c0da9399817a040a9cbc6c5272b03f416552e18d5211cc23c869e829305449708148a7273d34798824f1e1524be4978ea302523ad29c8c7b719e14e3e9c78bb7178e0d645d9538f8b62258c632836f06ae3312679cbb90c6a308a66cccf319b1376e16586cb014533e630d845a84eb1a0c13a4cf399e618a431b863319f133ce679862d0c6233d2679ccf30c72376a9c6cc4b0c562f129c5cc0518161ef4607446d88da044a9c4cc47180e0d645ed538384264e0a9c3c6a722454e162be857b16294e0e10c8334a6f70ee418d937b07dd4e0611586e51cb21c829bfcdf11c2a04bc700537b81fa4dea61bc0851e4d2ec676180851d092e9e5d38bb1186a16946204bb18b46167c61b4ba797522e9c2ce8bb09f63013c7d8537d8e862c4a9bdc31b07720b2c363833e9d233c7c0428e90a3eb47d478f5379809e01e29bbc4dd22454dd63ae813109f230c29b9cf2b010a3a729b8cf2704aa3de29b7cbd917c215dc5ea536d8a7a10f429949cd8636040a41cd0f922690cd606089cc841308341044275875a0a3411c8275066a216c41c536b897e237a45fc51d117d4da634b827e8caf195c24751fb80a212fc8fd906694ef143c53b536783c62cfa104c20900614d963a287aaa6c7051c911511f87fa125c88f50fd80da134487e40af824e02ba9b0c7790b194c363d183c70b654c1e2f685e9217140fe13886869b23126c2ac806912b531fe63f8d91032a323a63fc1ad032e31fa7cdcf9b207d412e36e86d70add410601a930ca03b131454b473188161cc47cd904a9f430c5493e45dd81063e820e4c02f03921b7436b85dd260d3e6e9b0901d0bd641021efc3df1f354d862f385e9202d4d1631b930583a23c02885d133067e02742b6910aa2ab0bcc172822ca1e7193499d48e7821e239a0ebc1d7104a43ca873c40322aa439a937c3cf0aa147761de83f0965f15a498248bf9fa222fc597510788b248126a9c50d220d353e27384e5023134be2d785b10ace4d22636c7070a361b748954b53a3ba274a59fc31924dd2cae1059344876b0c741da49dd85460c6417f49378fa24d221b5c303126e46621b4c9dd06a20dac1b48c0c93bb27745fb836f1aa527761ac835717f927261b583591a9d27164e28b53165616944e449c5938a2cfc2cf89dc98cb31946948c670b4a34d2632cd2f18ca16746364d2f8b3e168c697535f86960d941ae8d5291173cf48ef8f1c8c7f18fc445535d844608a47805301a60242aa9a0c7bf26814cd6253933495b7111456d41bb8a1e06ea8c6c4932319406e0d8901a9a0f0e94683508b87fe422a466c245119920562fb881497ff0c8c5ff5137813a44da5e8c6f717a14d6e24f9204882b125c20a4e73a65639ca885c06f2215106620184189f8301ac7e04471a52e11c28b6c4b522d9453e326914f0f31) (ReplayFast.packedGroup 6 0xb2a2eac6e50af61ed40d9819111f623f449d889307b631cc3ea8d7109ff168c1db926287b70d6c1ed441798b632fc1d7810706b61cdc5a983da82b70c6c03c82f307e21ed41f781b503664dec14384170baa19b40ad8c03174a30a46178bbb0dca064447d893b01ee1f54619415b863601e417983ef036a19b42ea841707e206cc100937b0faa056a218c72106732b3c2e5415b8ea24f643da815b1742303c6028c0b076e13fa0adc75127b2062c143831b05421cdc3458ba9187a31045df83af0e1e0c4c0c888fb21ea216449d82db0f36056c5d38ffb20f2452c19c8839084e40e461d843100c2307241ccba70b2a0c6c29980fd27911a2e2bb868b175a31442d192db01ed1a2e2bb875127b21c8448288c70b96173c5d384d50d1614f4613468b974e168c29e8ba28cdb175420b831b00f20bcc1f781b503660fc49bd82870fb6303461893d90faa2faa2eac31b00f20bcc21a83ee882f0c6c03c82f307de105c21ac6ff2729105e20b831b00f20bcc1f781b503660fc41438433273a4de421a848381fa284a21acfed183e3e3c2c68483086a2ed45e38b9b177615dc03987d50a7a2edc2d88fb2882f0c6c03c82f307de1c249ca4159959e173203cd3ad02b23e549368ddb0cda4e5c1de93cf27460a1c18d875f225201e4239847b08ea105c41c80810b1a3e3c9e88483086a2ed45e38b9b17762edc2bb80731f65105e18d828726f64e8c9cb82f70cda3e546ed926d02b21d7c894807908f611d423b84790baa0ef49e7841708664e7c60f441786360a1c9bd93a3272e0bdc3368f951bb649b40ac875f225201e423d847508ee11e42ea93cf2296105c5dc8c0117ce2f4c1448f1c8bab0a8c2208fed18421c2441c894b0baa499226cc99501ba00c2217c987131200c203cc75f02b23e54936866d272e0ef417b93cf050e0a8c2c6842f1fda3e3c60f8433273e01e42418435176a2f1c5cd8bbb0f8615dc03981971f6a27ec7ce44358c6a311c5f78bab185615dc0398434890730bc6278bf1200a2f142bb843585223ea2219c433271a3112219c4331782189c5e144338c5e18d4621442f9f2a49b43af82870b1a05646ed866d272e0ef417b93cf27464dec18d9135229626cc21a84830d1625bc2178a9700ae10cc9708be3271e18bc6048c4d06b22f72217c42f09b2116c42786ac92df0c6c384913503e60a1c151883925ca1214243853d27511a2e4cd899712dd120e18d91351f2a376c9cb83bd05ee4f3c9d182870d162a7c5cf848321f12e7e23e923e953f288c02b468b8e120a8c20284c90d3e12342448a9f21f210cc27744358e120a8c4a585d5206e101421a84310d1620e424593a893670c6c384913503e605647ca926d0cda4e5c1de93cf050e107c6108a0b129640dc35189b322451d7e50987db276105660ac87db0ebd246676e80911dc91d7e0ac93b1142505667ca926d0cda4e5c1de93a326f60a1c18d891922962f940ac833889ff168c3af4339980e2eac6248c2b188a30e42d193d919e505665f28f9524da19b49cb83bd27464dec143833902b24e2c5f590b7278230f21e8cc290f8630ba0acc2870cda3e549368be502b20ce637386f3185d0566143937b27464e5c1d183bd0cda3e549368919279e0c6c8a58b9f17ca3eb41e88bf5050e056427f83390ebe2eb219cc2871792300c19c8c3097931d7c6058c4f01ee15dc49088c7032e172a3afc72119e623ec606893b24c513fe6288c33181e314c39085770e6e23f4449875f0cb209820acc2870b1a41fc5d3853d176e080c27f85a318a230cc607870f0e420c4c2bb82a111f60b6c0ac815b1ff913fe1438ba5175a2e8c2bb8721081a240c47e88a1114613fc27d80a50d8248f40e585f0976f2f242d18b9a87a30a1c9bd93a3272e0e8c1de866d1f2a49b448c93cf0636452c5cf8be51f5a376c1f380fd1e5e48f416581ef03be078c3658bb707a241c25dbc291176d0f465d38ff90a7a0a441e88bb921822eea838c291179233cc5e24ff98b2a2e9c2998291080a10dc4b780309f5b0c6c61486f31f5a2e9c29e8c1d17ea01845df4bf583c608ba19ccc2f06722eea5f5cc5320fe30fc6798c4e97cb3e54936866d272e0ef49d1939a973f2fa45cf8be517ea2fcc5f78bed0de6168c3dc926319e6247c5f888ab07b214fc5f543398e6e0a8438782030626064447d885912760b6c93191a102b2056c7fc826b067124667ca926d0cda4e5c1de93cf27464dec48c8f3b27120a1c5ea86f3278e163483c90710aee3c92838cc0d18a641fc5f08cf30472313c838853f0b614e269bd93cf0cda3e549368f3b278e0a349c44cf38f7a33ca9c4c66d1f2a49b49e79388a7773c745738f3ca76303f41fa538986362f2c14882331765246679d8f9524da19b49bd831b27121c2416580fd063644d40f5866d1f2a49b49cb83bd274624649cdc53f277524661fa81cb050e4dec3368f9524da2f549cb83bd07464f3c9d193d912312f8e6058c4f06b22f7a48cc7b5278e24645f18c4f178e4e6c5f04be38f6a4ec49ed8b9d17c6168c5ec53db86b20a245db53c797ca2fcc1ac8bca923324649e38be506b22fca9ecc6e90dde313a9e3c919278e302c1ac8c4ea78f1c849cd88fb176e2f2449d904e92332f845f18bdf24c62464390539b85123042867c3131f4942de3e187b918a141fe61f8baf0b46)))) (q (q (ReplayFast.packedGroup 6 0x1e41c28383070e455c1f245d983b6015c03c81b307d61764359475f8956448a2ecc385070e1164792815b1e563ca41f185e71ca64b5c7d88e9082b736ec0ad43e5a6de17641f28d328bb315f42bd8d24886b176421a857b0aee2eea2eccce319de15e45e3448b8f861ee469e443784923bca21ad3d3177d0f962bc8d2686af122c2428030866b331c11c8cb6841b158c2af80a283b701e41c28373070e0c6c151858d0cca030c08185010a8606cc1f19273014608340ed81e921c608cc17d8357082e177c8f2420d87062b5c1c28387041a163c97d847300f6448a106c47f00f629cc89141c981ce028c2738548830337c46ff80931c21015e0c08079070e0e0c8a0805703660f8c96b8dff012202147088de50d4609fc54b405780ae008403c8373070e0e0c8d3831b02063f940619363057e06049d1843522824c2c96b83bd09d6083489184a10391015e21b818100f20c6c0818387070610d4212833506e6469c06182c3016e4e8c8a082a319620bdc1de83bb07ca015c250867f214e269c2774437830201e418d8103057e08b41c38383086a109419a837301860b0c05b93a305464eb43af91a722820bdc1de83e5086e0eec02b4437a34e1a8c250867f0bb2429c66c853d09dd015e3588a230c9e015c34f874f086e185c88a475fa75a060418d81030186030410892d707ee1c742a486a708b619b68309122830301e41c38383084a45041c2837306364eb43368181018202dc3af93ab102f013c1e8475f85e6450410791230d4e03f41fb46159e52089c77a4181a282040c0d9820f0c2a06cc8d3811707d6488c33f81810c9e1944140922708ae187480e81331762049c345ceab010a3a0a099c13326dd19b603c838707060c6c8a080c30206150c0d98181041e185625091228bab1f0c246c2971e5d120e7ba81271d7910d623d848d0cfd0f4617982fb07a1109623a84870cfd0f460368741221d08462528424841f013c03d420da2824f448d285b28113022474b4181a28219fc26e864f244d04ce099815b988e30ac2bb8c388267056c0c08577187a30145f68133187506066018c2f07a22fa461682390c4e41ea0adcbf3189a303462781338472189c146907280f30c6c143937b00f20bcc1f783f1036606d4099820b041e4de43af80fd247a0b2c92781e30dfe056c9d08181270e4dbc7df93bb20f22f545f185770c4e31320c0c31b00f20bcc1f781b3036a04cc10593790ebe03f4927923d03c607a40ad82870b1a06046ed821106ae105c33f820c882f11ec23a820886af12342438208842325cc4ba8208841b4eec792825526e506069bd831b00f20bcc1f781b3036a04cc10593790ebe03f4927923d03c6056c16586cb050e1634107820d07e20bec151811713ee3e2c23f847709124db433f843f0faa20e462590cc82b70a1c2c693d682670c6c03c82f307de120c18d807905e60fbc21a831b00f20bcc1f781b5050e16340ad83f10f6a06cc0c5937b030204cc1088d7f1b0e31ec6628579219e23ec4829143118e0f642e585cf0b46105a108c15b063601e417983f10f6a0fbc0d9818b26f615f41088d7d18f21f541ab8d888423056c2be831b00f20bcc1f887b507de06cc0c5937b0422330462b83570faa331a1abc7350b460edc96e42118afa0c6c03c82f307e21ed41f781b3031608049bd83570baa2ad45598f25052e0a446878d4122961f549ce8215042235e46c08d7b066a18d413683b7059623ec36590f512762d9c30a9263084e16942998d728bab4dec18d807905e60fc41f7818b036615f41ab87b5219e23ec4829143118e0f642e785cb0b460c6c03c82f307e24dec20bc4d50faa359429e8d7686af1ed463b90cf120a231c2e785cb09aa31c43ea8c7d0b3a14f463a413383020c6c03c82f307de056c1f887b503660d5c2be86ef06b61cdc1ed8f1d1226243448b89151196216440b88c702660b2c38483370baa105c62e826d191917560ad831b00f20bcc1f781b307e21f549dc8c97086304147fd4337875e0cda20bc18b0122173a099c18b014a04ca1abc2a1063601e417983f10f6a0fbc0d9820106ae37546778c8f075e03f4189870f06360b2c3848dd104da23ec16d80db1b8e018429e8da886af0c6c03c82f307de06d40ad81b326f60d5c12180fd05961c2483793b886af056c0c08579063601e417983f10f6a0fbc0d9818b06ae31ac64a8c6122961ba48678c91120a18d446384310b9e135464087d51932167429e8c8a86af056c0c0831b00f20bcc1f780fd26f60c6c03c82f307de06cc0da82870b1a0fc49dc85790226045c4fb801f08fe11dc03d8f6d155e168c2cf84dd0a7a1f546e7418182b60c6c03c82f307e21ed41f781b326f60a1c0c08dbf1b8635bc6448ce3020e105c1ab8d272296370413688fb127603dc3ea8dc4882f1ed43ea8dc501ee248c7fd4181863601e417983ef036a0a1c2c6815b07e21ed40d9937b030233846de8c851ace1b941d7810706b61cdc4e98f1d10ba218414b88cb122e349413683db229636ea0c0c15b063601e417983f10f6a0fbc0da81b326f60a1c2bd8181190e35b41d7810706b61cdc4e9900b10c21a7448b82cb0dc60f6a0c0c15b0af60c6c03c82f307e21ed41f781b326f60a1c37284170626175431a862f0cda0f6c0c089128cdb0a1c18d8aad155635a46b587092706) (ReplayFast.packedGroup 6 0x784104870907060e141b98387068e0a8c2a1896702b20d5c1e8841b020e06340b18a0508ee045c0e48ec31bda05dc41a441b98ba318420d8c5e82c70d1c1d7818d19ca281467780db0e6e0cdc42f881f02c616542118a590d2a16da0c6c3af031a33a420d8ce687b71f0c7ba43d187b6120c18984a907a218e426a8c6b020e123226ac7370f861b946338727140e0cda1e8cc631a420f4468f44a9852e37fc7558f25024e3b0c6a781170a3615b497c448389060a5c79280611b4e15ec6db44839a6234ac1e88c6887b73cbc2418297091a0f6c6988d2b0da231a21edc31307b512366998d2d0da231aa1edc7370dca1c9447d88fd10b2224c19b83db0af6319a1abc357091a0a5c0308d0c891b33046618cc508371f0c2bd8f7486af3cbc1ab80611982330c3e18cc486af357c6b087c31ac505660ac8baf175a2ea45cd85d5173905660ac8bd31772308c2464159984a12a41ab8159177a30d42ea8bd686af30843a0939d0f86139c79741598dca01845df84d50f86167c0ac872083c3082402b870900f20e0c1c28373070e0c6c2c68665018607840f981030a8614e40d983e307d649cc0e4841b06ae0ecc40b441b8e12207497d858f0836206a368c3af0319106e2c685010da2106a40ed2730b1a142c0f5847f0aba29cc52c881d10361c6c21c8e1701822e9c632829718b232f40838dec903b37fc40dd2d7009e448a40bc58f08f643e23a0cc3d177e18e460e46af9e3e092478546339ef23c4c1248f2689cf139c5d9828d1769139e148829717950ece203840308ea163c28d42e18e9e260a13ac73504e90a0e1dd83f6842b048c6f8420980ae1c245ff41db877e1eba0bbc3bb27961d0205ac03b082a13e405a415f9dc22bcc757411f922a3b3475a811f1dcd056e267820e816f3b1c7a381271d5d015e05b8545016e199406181db00ae01e41c1838506e60e1c1a3831b02b6040c2a18539031606cc1f183eb02be05dc104828305c230e461f8c3d0cb61edc62093a31ef20ecc10a8697066745dc14042e198460ccc03082e104ce3c9c1d9d19b22464814260935086670a5c14682e185c21f0c85b8bc517e2082c9d142e1989e2f1c5f987bd04164e8c62942839e5e3e1c1248f1a84130e141c1870b0b2a2e9c2db87af274601f436c912310a6146a0bbd16117b22f6c5f08bd317be1f0c31984d502b246e20afc18b050615ec199820102ee319c6878d291a62041c1d782a10e6e1c5406d833710ba217c170881f0626057c65280730416340a0bbc57b0e160ecc42981770a361b6427287af098216ba0bbc4730b6208240bb44739e5e1d5c7954209938a1c2c14b83b310a6146c20384e7084607a4104442398ba33942d28cf087670bec89190d70d5d0cce38592d70da6146c42982d9a5463842141c2831a6637446d48c8f1b8e375431982d927464b5c2d88dd90b4a385a16ccf29052e0a34677820b1a990a0e1418333024e120c7558de90b86021496b8eb31f623a0a141c2d105060ebc1db83b31ac6361c6ba8d831b16350c5ca93a3273a23ec1058d8521ea3314214903885070b641688c91192a320463d8c8b172a18cc1d688fb18de43d49ce828319250cce1518423192232546358c8118f6322c239885d1ff6274c1998c990e6608e43d6869718dd11ce31988cb11562e548dc82d3062616ec630911721c610a464944238546108c6b18d871aea360c06d859f02c6207446588ab172a468c1898429198a438c6c24423831a34b46e68dc91b4618cc211885d10be232c40f8b9523720b4c2dd816288470cdc7fd83330e66373c11c87ad0d2e352a0c6c0db0b3e06321e8c59f020e0ebc06d818d82c6207440d88ab10b6148435e833682b701e405b80c303b60c6c7928e15020606cc1f189728267252c60d40c1a15e42ca05bc07900ae04cc23982bf0182108c2ec8079070a02dc1c3815a82ef3de43ab8f7c816f04cc23980c100f202dc0ed838506e60c6c15189cd01fa3b9c5118e15031a1a747f293ab02ee11fc2428816831b38540c693cd2756443490284c1009e11d41e8418d93360632511cf61011e3b9a4e6c13308e603042118079057e076c02b89a79ee23d1c2f68efe88e70c6c23981029337065c0d18baa831b30e40c68c8c922b24545538ea4922b04b40918ea288e7245403c8383070a0e1c18d83e3133611cc4d349b3824e3b0a4d3c3e502b6196c4d38f1f0bce3ca24d3c249052e0a347548f0b263210d427c820b1a9110de8ac8253086d266e03c83e30366076c4cbc9871e4924560ed805700f20e0c1c28387139a11cc48a83e51ee124561f18385070e24524a5c94b0afa15e46d4494b9b3e15ec6ce49159c3e3dc47a68eb91e564b5c27c8297051a10d4105894b17d1228e8dc8acf0b9d11ce099831b0846107400980c108e612740819123036601ea360c061086913ee48188fd1142228c2f886c109f504ce2a381328bb3479c99f93b2826717640ed807907060e141b9838706360a8c48a81b307c60fac09989879c2a25ce96b896f810a024474b8fb11ec104ce1f28297086a438c1469129041604cc4a5c94b1a9a15e46a4494b8afa15ec6a34923a24612ac70249158bb2076c03c8383070a0e1c18d8103057e21841f2890d852e08c421a4861811a3b9a41cc4ab23d517660ed805700f2176479288390636040c15f8ef49073)) (q (ReplayFast.packedGroup 6 0x1be46dc8dab0aee1cb437f8d590dc6212c452828b1722309c05281af020510d61bb8a9f1a45064e37f8d590df636c46dc86ef09e20c8c5cb80ab060e0ad442587f522e2229448b819319060ef46d58577086a1d9432d8d2323ba0fdc80d92d9019a3ad20c9c6ff1ab2064c6d546cd81ae036c5cb853f1b4916de1e78d590e2e0eec19185d501fe1b3436486fd0df636842db8cdf04160fdc17f822f22f6062c06a81cb09522e5a2dbcdb11b4236e41dd8d59043a074459b8f0103ee4af41fb83890b6e4b64613857d015a3fc259bc62b236e36d2579c32901fe36ac3e38db8959f036410f4ab381b212a2557c11107860bba555c39126cd0cd61be8334954f0a4c1d383e0953f454c6b24a33863e0fc2404c1b51465200e18b838307dd1ae618a87bd01b249f440188092286241c29086b90e4929ce029843e94a34d646d94a3ba1d6020251bc30724f1288e05680a912790ce619c87248c274a7c309421f8dd6087a503c31707060fc207ac0f500ad27de38d821705fd04b6096812f1d59176e2ed8621081200c24f5c459093a473a4e9d0bb260e418a478c2451e1510de21b8f1711e23c0a4e6c355179922be2bb909c912f22bc44b49c58a9627ac2a7499b88fe485a484c1711211265e3bd82bf04b248aa27ec20b09f9261e12c931e92e7158439f859092df142c96c4967844a28da311c6231d2a08645b94783a04245ec9604501a3ca1e0c280877088731c7438d8438929f375c6ec87c51b25061e17482e5030d252e05682b4922b0c6c9cc490d864a0c9c2a748af915e346c3db8d18915f1efc3dd8d3a912f34fc68e87c51a7921869718aa3094e1424835859088cf119c06546618c8e0934330485f888a207a3b3c7670ee6260a42ec76f0f02260a41ac705059502ce04a855909f2417c43b887d21da200488080b2903f191c1248b36817b02f491e40e381c64db240ec3a72329206e24e841c8fa71f4c3d643378e6e0cda40bc919011e3c8a3a0c4c10aca123a393c4eb04fd1b7e22c8b4a8dab1b5460a8c190f7a304a36ac6d518a21f0461e46d58f7e1f2462046d188aa2d2a30dc4eb030510f602a861b08791b06323824f14a11ad65d9805d16fd19961b680ad054d1816374920f0c0a1c922eac323044116de15f803f254d13f61e3928c89ab1bc41b082b289532f444a78dac891b159c2d6448383560eac3e080f30f3624ec40144358d6a1af427e442b87262c221dbc5a5076e483c9318423915e248220fc6ff24990cd6088833c859b1bfc18e82cc81d703ac8f842f1870e1f641f8419381ae064c6d642ef87024572153c6ef056a212c3fa88a5122e13f435e8762854b01ac32684b5112d056670c82f1054a0cd40ac824305de0b8c1538e3e866b0cd40ac824305de0b8c12482a71c810cd60ac824305de0b8c72382a784660a9a152cdfb1bea0bc408b86a31c4209ac6f986a71c4a0b8c366822105da1b6c3d6815904860bbc13f82a5054608cc0fb82290cde0cd465987b719690bc60ac82ef05da0b8c17893231bf50a9e36f86cd054e0a8c0fa81f70086180a1e8c4cf02e2289a0f0c455265d05de315930482b3108c0ac81771cda045c0f08e7d0d4e0b8c36682210daa37ec17782330452113420f845907a1107e66c867319450f46211817702b239846fd811703c239f411482e305de08cc3538e810d9a088417686db0f5a1b5410486df083e2dcc00983d11c9218242f58d3719d633d433b8ddc8847082420f906682ef045c0f084a10412473c08b820903c2110417186a71bf60bbc119841f16e6004c21183d126ba10ac17686db02b2045c0f086a70f5a37ec72681771e0110ae17782ed05c60bc498c90f31c0d0f461e892968847394473f90f31cdd107e17782ed02b209fa20dcccd107e1eec3e287c71bad0f9613f919a83c33874104815905de290c0f083e500d2106c176815905de0b8c1788e211c0e4c6470984b507fe15648a78e188837126c70943e582b208246fd811705da0bbc13f84c5152e0f940468dee87cb0bbc17682e305e2059c6f541e1841205641778117098a290c6fd8a730882078417782ed05c60bc47108e0726324cec70c41d78bd2075a1edc457265d0f46339930e86af14e420f42099bf602146f141e18c8e191472741c9919a28ec14e418d8af61d8a0bbc15905de0bb413588cd04fe326c65b91090cee20f465a87bb0539058e3168b5c82b337ec08b86a309860b8c17782ed05e2386470e93191fc6237c70141338986237a08bd32b1c19030e2d583cb01d21ebc36c853280f317ec873405780f20e0c1c2831b00ae040c15f80c303c20e1c05a83e5121a3bd476e9159011e3c8c4a984a11e3e485435184971e423cb4024842b1e5102d64308f2480af01e41f181b303c2015c1c2838701fa493c05a871d0a7214f496b811702661b0408bc96f1e4902d60ac805701fa493c18d918300f20fac0d981e104120e0c1c2838701de045c05a8435177e2f141ed8bc6816b152415585e102c60a5c7558f25016a3c7c42784590d65058e1f28bd917be0f6c5f04117a49e460c1f583e307060e141b9838702c6045c7978f75052e0f9208bc2a3022e0a5c1f28986822f37fc7558f25024e3b0c08989f7022e0284793856d1f1616ec9148f1f08e63eea0b1c435132d056602b831b01fa460c0f9924f00f20fac1f181b30316) (q (ReplayFast.packedGroup 6 0x18b430e82770c4246dc34887530d4607ec17382f301fe088433f86fd0c622f641fb83f125b20e240688bdd131227b44fe8af112e1262620284030c6e26245f2c45b16152f7600d802d01a2100c58c8a91132a2bc60568eae9313102420286210c3a100c31b8cf908062a04578898903a215f48314bd995d22bb43dc8ad88c630f3c00d802f03f6207c201863117b22d84538828f20ae074454e4bd9903e1f4e3e387bb16a918c650a87bb143118b61e7871702b2058c201802f00362a5431686770cde229c37c885d03f228f450687d9039a2fd4570462d82c6207c5b6862d16e21ee45a4462d82c62db4201802308fa18b457085d5077e1b1c3e98937221e1a8c8fa462d97b2207a15bc7190e7a260a0b1c62d0c620adc21288a717ba2fac5ff81630806101422d86a305322f925f5cae50c4e2b725eec62d056e18c42128bf3005e006c0fe860f070e30245ee42b78c5a207c33b8c010c622fcc0f182590cee100c60382b716ea2a641b08f30856f301c33b862d103e0adc2f9cb610f8e2d1215bc631104e1b8c6038c050d622fcc0f18677039618b432c8403004611f431485d30be623443fa8beb056d302e54084d58606135215bc8270dfa1b8c40f82b718061eec58742b7903e151c5d9830309aa0adc59280ab12c9301e307863117e6096460286b11812078c0e5862d15ca2b7431485d3180d302699e867d173d301e32c848708fa209c37186fd0be623443fa8c07248e4cf434f4c0794fa2b345688bd10a8e2512602c6a317b9300e5b08629161530063138b450f862d825ffca410c4e28e25e9c48708fa179418f82830d3d058e5e9816315f92f4e3148bd297e708c43184bf18806101481d8611208518c63168403005e006c2028bf10cee2fcc315862f0c622d7457e83cf0a8207ec22d862b16322d84242847508061a8c5f28b450b1208942bb906297e700bc00d8a090c52189c4fc8a110a820f3c0fd89ed13fa285424284750806006c01685470b12281423389310aee02ac7f34bf18c5a0564201802f003610940fc8bf117e628243138a110e2e0f3c07f885d13da0c8c0e989f517eb0d7482e4bf3880618ac3178b5d079e03fc5488323039a2b7414a905697e328e431589e48c5b183c40f86730cde18b45ed8bc917e2285450887c314092fc62018405052e2fa45f286a308b52fbe0558fd297d318bc3188b068c5b2f743518daf0cde100c011847d17d21a5c40f862d17db2dd45bc87b9169918b640f8403080a18b45f3c45b17cd2fae34b8be9a21e47d25f3cb0716161edc5874be588061014844861121012f8e5228a410f8628d25efcbbf14292f7620184051e8618447a74bdb8812100c017801b23761bec3044bd98f8e2d225ebc4031e952f5622d89f897a7189c5834bb7976e3cc25e6c02f00362d9a5e5cdaf03e92ef65de8b6c9793290451e862f13c92f1e32682710c2222925e2c403080a03025dfc9f50f8a28425decb690f8a2b825ddc42921612ede77c824b1e1521e6242802d035e21e25dac0fd019d2ece54687c115412ec60318964975f1c140fd4bad975628a41a88a7c97570d2c1a48a20975325141a58934974b1c6c17b82fb0e3209f434f408b81163a1a5d1c93512ea029c510481f9e5e207c5d0c0911ed5207e797840508ea11f426e881f08823d7c7c18f8921e63c6a40fcba1006e11d423e84dd08821a8c40f8f2e9743100c7a8481f9f063e1c40f8f1a8167049424b803b0165195e380860283df133c03685670cad01e6252807883bf077c0f7803090e70ba44394b9d89a23f6c03e8a972336059c52c904b25892e6e7658eb3024e3d825cbd27706920d846064b958946142c22a841c972301bc2b1928e95a7130424f84dd0aba2b4a488c03f057e09640a0891096ff02447944b679b5e46ea5a9c0851e51218607e850f0286218259bc0851d352bce0428f2c89af22ec4974435810a3c92096c4af09ad04ae21a812d025e04ac75a4415892e472c20a44ef8026005c29484ef08fe10ea3ecc7d90ba92a7e2b292289327159c91445498e2e1522233c0cf08ce492a48bc03309f2125c228857e914b12d477844fd864a13f23e5c73d0df21f2c3c4484b93663c920c6c6e50e6a0632377c3bd03620fba366c0ab146d179618f89e68b6f0e1c3ed8317257910d60968ea502623b9a1ecc7430f1d0ea676d82491db90df63e68eb0825b3b7c0968f36855b15a4267933085170ef41dd8a9683331b943e18724831f0c1c05386f106da063a0c9c7dd104d003e5ff86fb1b621bfc6ac86fd1b421be46dc86c70e561cb40078b97033236340c9834706aa0db46b28c2707720d041f98a331906062c66f86cd03a212a20ccc6ff1ab2003c5cb83070dfa368405586f91b720d846d585770f8e0a9a007c72b0dfe356437e8da10df236e429f8dab1b4a0a2c64183d911622a1c0078d8d06060ea41b08af303320f72007c6fd1b421bfc6ac828b19061be46dc872b1b5615dc29f8da50dc61b3487280ad184e0f64454885b0c1a167c2d886fb1b6216dc0da8d45055a003c9218d22855b0ab479c924308690a2e395872d051636341de81b307ed0a2e37e8da1051614fc6d284df0e2a1be46dc872b1b5615dc37f8d59053e1bec6d886e306060d8457984d51b96252c7a08d23184e0df40d78d650e6e06b44c985e520990a2e06f853f1b4a) (ReplayFast.packedGroup 6 0x29f232bc4031e9a2fbc77c45f1984e00bc32b801b1092236c1a382c915ba119c0b1848508ea100c7a68bbb14fa07f437a83950be22b94607c8270dfa16225ddc393071e2ba432d8a2890930b2432b8add02c6207c2018bbb15d21bb47a687590cb628a46078ae50be2078c4fa8635215517c656e81cb081200bc00d840514fa07ec863827710922b8445086270ba617c2607cbbb0cae119c2428475005e006c2c486fd076a209c0fd4bbb8cae119c2b88c270592161c56c8ad105922b740e5802f00362eec57288a726052eee37982c902c6207c3de8aed0e7a2f9c3c48ae10e0a189c53e84fb89f6403232bc46702c61024201865702c6100c2428475081244ac2c44467984e0b240b18403005e006c2338bbb15d21e441c98395181e0b245dd8ae902c61e441ca8c3314512fbe32d81d114520e3c53e446788ce2eee40f816308063092233cc2702c6100c017801b08ce2eec3c88393072a2fbc607cb3303f92fbe0b18791072a207c20189d314821f2451a4bbb88ce2ec6607881e91c70f2434b90c48cc7058c2048403005e006c0fc8b1703e9073e4e98a44839b102420181cd039e2a745b087090c1518a61c7826488cf309c33188e3179a119c1c7924a88cf2f3454e8bb1104e058c6018b610806006c01686fd164a18a44b28bef08ce02ac7f585e91fd118a62048403080a151c29f827716162cf45b6862917752ec654e816318062d842018a1503a2418c5d8881f090a100c23e8b510a7e16ec2e29065202e06bc2d74bb197de15045d84bef92ca100c00d802d164a119c5f74c038812100c6154bcd82c610242018bcd0df71bec3014bcd805e006c1e781fb16a2207c2048403080a1f045be882704ee1b1c37e8b6d126e29c45e685470a7e2c2c6018bbb16792f365928a9d0806006c0168965019e02ac1498fdc91c700bc00d88e3179a0f3c0fe4c2b8df6182a471c663148a058c6194663984e058c201802f00361e4437c87870e860e4c1ca8c2d185e07f4615866313a628e2331c393072a00bc00d86f9185e07f4201866313a62882331c393072a00bc00d86f9185e07f41a3840306061bd46188c33144a33f44f28a9120c64144159849b0c8e210c331885911c63fec88091d09867100c4e94c3188063d32617c4090806180a615c6f902c61e1c39e8c270f220e54524802f0806006c6154c2d8df2058c3c3802f0f220e5439e881f0806006c3e08a4918573d3467e91bb2469309e1648163103e26146138c2b133a26443e387c11342269437c873d0f0d30ae16489851856207a613c2c9130a207c613899d18571f244c84c27859226145eb8163103e1024203871713221f044d28be382b21dc43e54bd7890a11d42c743b3890a1bf41d94baf805e006c3808bae8d5f0e1c8814621a21e44c22eec6af1e990b260b1881f090a100c01686210bba3d3461386b3185a2f5c1c183750716046424292fb0806006c0168be3059202da5f1c9a1133a1f0c4c84bd782c6100c7a686af103e18842ee816308062f8c7a58a4108121014617827717ae30aa617c409080628f45ff8faf166530b62018389071a1abc5f14c2b93ca18d451c4c298642279a613c4031e3e100c0468ee08bbb0c8c07f86210bba0e2420185d50dfa11d42428591005a0dd408c801b079e034405b89a102c6207c612cf4d0eae3d1a2eec5d50df60f3c0b18403005e006c0fe85dd13a748d47a645dd879e175437d802f003607f419180ff148a28e42ea86fd064603fc3108163103e100c011847d1e9a1d5c4e992d905063e6c88785dc97cf10242028be68c43100c7a58163184e4af41918c25081210144c48621080609849c98bc8984f100c011847d221e3a42612c409080a09dc60486aa984728545858b61268a2a725ebc409080600bc00d83f90c060b040fa416382c62f5a5f6cbed18462d543db8b5098471ef43e18b7c98431c0c28d4c1f852e28a2312c409080a1a4c3124c1d88063c7a60dc05d12892a4698e81cd039e2a425d8cbb11615304e3e98b7d0f822d423a9c753181f2dd43e48b50981b28143e0919d1431301e5bc87bb16e930161e58eb09803300483e83d7206930061e983d520492fd6887912297e71f0c56c47538f8a1f1c5a6463792c21f144a2463181822b32316c3c92189058e0b1862d0c6219dc33786370ea52bc6581827713f11d4e2048403005e006c2028b6916ba290430e82770d2628440fc8a6d039e0a2482b46378c6219bc33b815902c6121c23a8409005e006c014847d080a18dc31a87530e321cf403f885d161207f45788be78d221872578c403176e28f23a9c159103e1d4c3df87bd0c722bc45a44bdd863e00bc00d85b703fa4afa578c409080a1c6c310885d13130b9c88c4753881210145b88277143118e6204840515c209dc4fa46378cde056440f8409080a2d6438d861d0c421a4442e82e705e62d941f887bf15b918c63168163103e102420184050c621d4c30e86910d4626245f386370c722d724c4c4050812058c31686310ea618743518693080619cc4c48a6d14820a24840908308924ef45834989880a10240b1862d0c621d4c30e86a30d22207c201863917cd1d4e3a9881e8c6318b40b1881f0c621d4e5b48b6d0f862d22318c409080a1874204840504ee1a445088a150f6e2862316c81f090e11d42048403005e006c0168405079e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18dc6094657851e207c3e38c1314c6272c32b86378cb62d142c8c5910c6d196e2f08a05005e006c1e78be703f62a340bb8b488caf0e9c40f87c7017a10242028daf079e209c13b8b45151a1bf45a4829f06062c543898207081a2be42a38955233e035c87846379b5e2f6a2c8c67308cd0e6e204840515e10b2603d828084c703640c741f18806101c385851a839f2a340568b1482bf288c54280a7129902f640f82c902be02f40b1cc1317b102f613181f10e2e102420386f303e21be40e780bd023a058c2428403005a1e243a18119069b3abc79881251d8d098e0f886f9039e02f408e8163090e11d4201847d0f221e1c19d80b6839f098c0f880bd023a006c016819c82bf07c41e781f1017a047400d802d02be067693f80d082bf0b240ce815f14fa2ba40f880bd023a058c40f84090806101c5eb93af0736459c37e8ad10afa073a0cec1f10df22a2a0afc1f1017a04740b1848508ea100c00d802d04c606742a2859101a2057c05e811d0036098c01681f1033a15140688475090a16442018a9d164a02b47f3857916a106760ce80bd023a098c00d802d01922f5c0b1840302bf3d3405e83670806057c575419d817a0474131801b005a032416484750806259454e819d014e0d7c7f08fc907360b745478abd0cad098e1e781f1903e0d343a9834d017a098c0f8881e84c70d3436d865b04c618dc1518705056d196e147834d8592207c572834d05922b9436d8159056e1c043828add0cb618d4313863884c702f408e801b005a098c3e946db903e0b241c8c6db116d0d365f98ae884c7058c13180bd0592207c1518705056e1bec1518705056e100c3df8ac7069a3cc41518705056e100c1c882bf13a6292232dc0bd023a006c016865b0fa7034428787d295171c6439e898382b2260a3e9c0bd023a006c01680d10e060b240b1881f0f0e1cf436d86fa8cb702f416481630806101c31b8a7d06121bac32d8791068e403447e860d12963084568465b903e0b2405e81590cb61bee57687bd15b1196e39e8719023a121423a89830e06162a31bc81f0812100c20387bf0c6e1c0c28d86db0e321cf40ac87f68c6f02f40b184030c6e1e4432d85f102bf057c05e811d090a00b432b81190cc72a3c16e465b88063aba32bc403016d18de05e811d276918a64da80ad138517c659480ad1541098e382874306f61e220f8c11d090a11d4201801b005a1b6c5a687190e7a05644c187030e0a162c0688b21153215e40e7c0ad1fcd02f60e7826302c6207c2048403017a180c3808752817b07c405e802f003607f461381630be20e5413045f1839e17c2147c753103d07c60e780bd04c6309c1648163103e100c017801b071e3d341478bdf03e21f143ac8c0717ce2ef42f988db16ba18ac85545f38812100c58b41f1903e073c1648163184e098c1c7828f17be02f42018b750cc607c45b086351e950a3e0b18403103e073c6138263071e3d3405e81eb03c62ec43e28b5d0cb629020e7c0bd04c6058c40f8403039e3d3414787cb179a1d6479844678812100c37d428f805e02f4147801b04c6058c40f87d3179a1be46179302851f119c242847519fa303a0e7c1cf184e02f40b18409080600bc00d86fb11b5073e5dd85f2828f00bc00d8bcb03f902f62338c27051e02f49258147059902f61478263184e058c40f8403017a1f141c78629039d0e3e40f83930c6d02f61478263184e058c40f838f017a18de3828fd50db50e3e201838f13a6290205ec81f05922dd4131828f08ce309c05e86370cae01745df4657880648bc0a18c00851f195c14785f1903e1d4c131428f903e098c32b8c2708ce1b6c38c85870be2058c204840702b21dc414787c915322a2c0e9826514812a2e36d8475080641741ea8349202e2afc8be8a8a851f056440f86db0e321cf44c186e3233a2a345a68a6317de28140e88635051e30425f7c16308063d3440f8409080a09dc5a4862726020f4c84246db8db62d543df8b4c8db71f243e08b788caf098c0b1881f0cae1be436d8bbb0f96209c5f1ca050f8228625ddc71708ce102420386f382b21dc236dc6570df2309c23385f10bc2098c0b1881f08061bcc36d8e430f120e5454846f38df21c5c2048403080e1dc44c187cb0e862ecc0e8905d06922ad43e08ac68caf17c42f086570de6308c2f9c5f308cd1bce233848508ea15042c446578be2098c40f87c70cae2a3420181d11df1195e131881f0f8e119c50285f3890a11d460745f184c6119c0b1881f0be2195c60185f28caf100c1fc8b610f8a2d722f8c40908060df496f84fb968a1f245ae437d8812101c38b8c03168a1f045f18b6484c7058c20185f107f217c423382c9103e1024203840515ba056432b8ae915b2098c4fa827719fa2b845728beb0f7a2bb438c919d0ee2294c5f7820714fa403447d90f5119e1a048aa837c84c70b2456e865715d2058c2018f4d02b217c42338c270812101c131839517761dc45488e4484c70b2461384670cae2ba42c38ad10de62b642f8857117de29f40e8826315ca18d427d4263880617c4164865715d22b645f78a7d03a241740b186f90f121d0c552826317592fbe1648163103e1c14925878915ca1cf43de8aec8caf0b2440f865710932fcc57246578592058c2018f4d103e1d642f88c270cae08c44fa46578cae100c82e924b03a2) (ReplayFast.packedGroup 6 0x126c36042f1863a0bc2152c3ff054913fe12a8ae689b3113487943b58e160ed2240c365139111a63dc84fe88bb082c8944443893e117221ec49d220d10be37c87d8884b132421e440d877e4b1a007c751001d0ece035914e800f00040034373849620c207dc0fb213d08fe25c823e821b43b4086436f80d621121adc6d909010aae24b857e851f126c8e64147893611a2031c0fd2585003e40f814700c6003c5f68c2900c6051c40f800f17da179415587c3051e2582155ca0500ba2552131c437146906ae55f8a4114da08e40d5419380ba01844a4418f952228244f681d313c9003e031814702c6207c2428475003611f4016818f03260aac1318b55001e151c2a089690a76162459480cf015616b42bb8fcb0b823fba131c32313cd067626e91308327018c191814713ce058c1e78aa0831f018c1918147050611d4011847d08821374310406382ee02f40ce8591039e2b744a2818f081a2b4437e882700c5063e0bb819d15b2073c4a2818f090a11d456685410b1206a40c9419d82ee212440f418f82ee207c1e78848828f063c1e78177031e051c56c81cf031606740c941cf8b222b7405e854515a210342a38acc832729f42c88add017a006c016894503262b440678577081a02ac566853b1fe22b542f58ab283271bf42a08192833b05dc0a3818f090a11d42c485450dfa15044a28193904e2b34031c06313e9051e0c78163090a101c23e8405028e0bd417683bf077a0ee40c983e316aa2b1c4ef85b30dfe14cc5508b4106aa4d4a0a3c18f06460fc4144801b005a051c1c48a07033a0e240c783b3005a0dd424281190b220a241a380bd005e006c01182630cb2073c1ad897d09b226044c586f10e6e15dc2068765085e244c2a389ab0d9a24a21adc47508fa10142bd8ecd06b6137475a815f1ec23d540d984430c52041c554435b8a8e0dba0e7c3b31322073c9c28eb484c71644191818b08ea1024017801b08fa101412f81fb04ee209c35986ab0d8e08cc1058b9f03b613742ca85470a760d6c546899112aa098c596435b86b615ec1b7c15f1d690d6e494897d1316263405588048513121423a81450b1d051e0c78591084a0a241c28141028e10dc51a8a3906b628bc2bb8403134d0d6e20184070dfa146a144c163031e16442128289079e0e7a144c02d06e6051c21b8a490cc60a22199c33312ea0d6c512433386de0d644c0418f903e063c3e1817715b2207c0c787c3090a008c23e802d066616d45f689910362272c03d811b1c562ad453180730bc63e4c7d38239065e28d41c48f1c8bc70a341488a35140a0e2433e41e783ce0fe22dac81f17da26441bb90e08667207c0c787c3090a00b408e833306e62fb4546836d0b6a0454144437387720c5c1b983f08b4b02147554333903e063c3e18ab5005a047424281190666207c5f6835b103e063c3e1802308fa0efc5038a8d0b6a01ec2d28e2b14c516d6184818b080a06cc0618955159e2cb22d2c9cb09bf041c0398e848667207c0c787c3146a00b408e84850232207c1998bec866f25a402e8a1886671fb440f818f0f860ccc14b8a6311c62812199c475023a207c0c787c3090a101476181070b1e298c4e58f250d2e06cc0619385256e0a04484854e831f058c0bb8ae516f20efc0c78317140e0fc45208373157e0b8601187ed14da1a5c1999266851f0174508418f82ee2b940b18b79077e063c1a3867d07e22844190805d12c1063e0bb8ae502c62de454c86f1031e0a3c4b08307146e263c15980a5014e2c840e5899d05c219f478e822314210b8624384750806101c1c481451482146c21b87070cfd0a3e5a6817715ca058c5bc848508ea00b40d981b513aa04544ce858f0af60a2455f81071d990a261df8310831f05dc572816316f20efc242802d108621640c78961036606d44ea8115133a0cdc1888abe831f058c5bc8405031e035c06c89d501862ce20c7c60d02ee2b940b18b791532062c183829f0812101402e8a11063e19f413b8b6904661c4c100820b0fca29b40c783ad133a0ddc55f4163903e1e4c0b18bec8357290454c802f003628440fa82891255064e243848505ee0ee417041638f26207c2428475003611f401681630326151c2a089650a762d441e78b250b122cf42d68a9d019e167406c80ab060e23247f788b10b8a4c4a0c9c59102c618dc58541638b22207c3dc8b450e6a207c3dc859102c60c8c3c98711017a121c24284750806006c23e802d0dda064c2a3854112aa14ec1e78b150b122cb42d68a8d019e137c05581ab1fe63fc42d293850eae16d44e58991203619fa0c9c81f0f72058c1478af9162a151437e89550326018c502428f903e1ee405e840d15f106ae14f85eb0bc61b0c5e841638f26058c40f4177903e0f340bb879302c505de40f87530b220a3c5a8828f16fa2f9c5b68713079e2a7414f83030c6e2c2c2a08b2502ee209c29d85470d8e2cf44b2893701b206ac5388dad074e081c42a4177953a2d84017801b142a07ec0bb4637879e2d8405e802f003611042068b250dfa209c0fd8c22851f207c3e3828f0cae304c9a486c7104e18da32bc28f0cb6195a36dc591161e2d942068b288cb7207c3e380bd081210146098a6301860e9c59687150cb636bc1e7882704ee2d1454686fd16920a7c1818b15040e103457c854712aa036490d465b903e)) (q (ReplayFast.packedGroup 6 0x2a3454281118aee02d206dc0a5039611f4011910f001e1ed41e687df01b60d5448a8111061e1c9447e89070c1a2a1c26a8aa71499044600787b5169a2c8454c857706060d8415340db879a072c242847d068e0afc8d6817f0b5e412409c80db21962ce2079c475059211f426e800f0d4a1a9c2698409080a09dc242818b01e60c942a3845d0e2220a411881cb252a14f42a180fd02221f7c0cf834706b2079c5b48b4d14da2c8414988ae83cf062c0f390cb103a06bc4d843598396003c3da821d080a18e45728ad914a62b442bb85cf213a231414689ab1452431c0f18a7c833f062c242847d005a067c0d78355130a24bc08c858320910d560f38a6d133a0a4c1b38f1c83cf003c3da830f0e4a241448388c7150e2a9c00787b514c6296c4bc857d0b9d067e242847d0b5e41243d986c7059604e406d8ad51672067c5444139937a26c44ea83551039036e00787b501b6079c2cf85cd027223145908ad111960c3c39241e795b22d34546819f86c2432a09cc00f0f6a232445488ab0c1a23142e68ad909aa2a32088c00f0f6a121401687d507d606cc0da8115125e26944c5896d076e2632079c18b059211f400786a50d4e134c204840504ee121401180f3063e1f743ea83e707d61c442c7807b0b66067c39081111e721af45a08b2d0b46271a088c2c908fa03cc18f8485001e1f542c785b30e421a941f3802300f6067c09c86a70fba1c441f5818b09a61024202827702b2100c1ac81110e2a079c51841118e22003c1f5831f0316134c3da86bd050a1c24088873516f10d661ac8633128214845584721880e1014390458f81e60c7c00783eb02721c9c3ea8487090a1d3c1f387dd08ea0b2423e86a50d4e1024202827702b2006c2038023005a1bbc2c78753143645dc2d686e1033e448485f8201125e09844d2899912f226044ba833304e91d4e18f800f07d61bbc38883e70316134c0748261066643149dd8f391462148449a40e9880e101407485328e4f1214016811b0dde046209cc00f01e60fac1f3833f0592003c079831f07d604e43ea87dd0d4e102420282770806101c36386030e4e1cdc390874184c22cd459c8a311662189c7df4737890a11f40b485b28e4f003c07983e707d644ca390c83b0a651c5659a8b41165a2ce452f8b31138e1a0c31385a321a504e600782c90d4e03cc3ee871107ce1a9486281388e23102420186e30dca1bb43018b5c827311f4011910f001e03cc3ea83eb0fba0c7c0c582c909a61024202827702b21af409c8b130e661c2600787b5050a04445b48b79169a29b42e691e10e4d04e600782c901e61f54204840504ee134c0c5831f0fba0fac35e81388de7100c2028e791cf639dc72e8adb1cd51af629089690b3a2552290c39b001e1ed41b288fb120a24ec463852116922d5453187350e4d148600787b50b3a167c2e789df0af61bbc4d2439b96f216745a64139859211f4242800f01e61f5428e85ad07d61a9c79c839b02723de43ae8f6c850b25744b48955050a25821cdc47d0046443c242800f01e61f5428e85ad0fba0c7c0c582c909a61ed4204840504ee056423a858f073604444ae8969050a2552088c0d902220d921cdcb4d133a15ec7b64365862a1c92088c8fb120a24ec8a188c70a42173435e8b4916aa1c9c53140f38316003c16486a509a61024202827702b2101c01181bf02221f7c379871907962dec1cd80f30b2a45dc3cf8169033e1b843718345001e1ed438480d90e220d943928905120e231c54385cd15b22a9c53140f38592134c00786a5031604443ef81bf0de60e6c3538409080a09dc201904923121b1c399860311c61c2438880f30dca1bb45ae4711862a0c3457240f383161c2406c81bf0de62dec00787b501e61c941b2cb6915ca2afc53682a10526081c89740f381b206fc379818b001e1ed4201840711fa24144499171118e03cc052854d0a3615c414485cf0ec6098456c836514691c264a28961128224e41a7881c8737003c3da895116722b5418686e50e4a241c5438aa711c6297a088c2c9001e056424384850812101c38b87d10e2a06fc0e083c302220d14193847508fa1374242853b046616b417c839a85931014201845b05910e6e011847d11b20624105910e85930b241758708859305643888721043a008c23e8bc507362b3439b86810d061ab452b865904161d0427e82c88e832524384899f034e0c3418c8b0715021b941b0852c8e6f1c443908bc5159a0eac00787b52342247430682310e12072c18c8c0a8e430c7c384c02308fa1826119820b17e90a16372800f0f6a10242018285123e232c39092690c4e24f44ac81eb0e121822142c735001e1ed4234892d0e4e24e41428b2b0d0225442ce87968e4f1a0c8d947118e22448a19ac487090a102420381c1037e1f7c19a87170e2b1cac9d34711804611f4887820b277a18dc201840501822c3a383c707034e06a456c4707928a06b44aa46fd8ebe02f237dc72705010a1610582848def23541f046f382ee101c20280e9250a14ca378c727221d05de0bb800f15d11b36007816316f90d564dc835513691b0e02e89588d8327b41b089f48cc7100c20280c117a9196e773875d1dbd07360e581cc8caf18945b6435b8abe0d6a147c131051d18de1e493688c53091c8d54621828a494a2f1c6f7129516d620387408aff) (q (ReplayFast.packedGroup 6 0x3c7bf40f98332023479d83eb1dd503860c687dd03320a4414b87b5001e056406d848508ea100c017801b08fa069c09c85d302ee07e41c1808500ba03e44aa8a63050e015c92e858905f20bf4070880310123a4453d8e8f1d3a3a5c9ba8e8281f3066402e8091011a1f743da800f08ea11f40d484dd01f23dfc3ae8f3a81f31bb424284750b9e228c462896110d6015c94a85ef01f2196a0d4c19901223d920d3c00f0be504e63da8a6714722d945a28b5d24ba1b940c8880311f624ec23489cf036604e20c6c223033105de12e8a351482292413688fb11fa24ec4498469135a07c41a38385031a25d2007c19901b6102420184050cb2003c3da86a70d42198c22d80c10c3a0a6c14b8b0316162b3451587d50fba19cc5878af9160e336457e87350dca09b42e988fb120623f449d88a1112611a42f787611382072c0e8834703e22a02007c65901b6003c0bb86cd142a0efc14b8291148a29c450386730c4a2a745b08b6d060a074437a862b0ba617bc46887f505660d1c02e81e7064225920ccc0db090a11f40cc81a70d4e1a8c00781770d9a4adc50a806100ba2c2c4b283210a7a279c0d985ae834f100c2028bc5034e003c5f241a783322f1420184050d42116c2028f291e421014204861d16061844796419981b6100c0cc81cb0436069c1fc8a08834f100c06d81cd043609a40d481a7040a066210dc19903961852102c5ed1e3d07360cc81cb01b6100c00781770d9a28540e683bf148a281c54e81d107f22d820ccc1990403036c0bb86cd077e1c640078a1502b200bc01186ab17ce017434b821b12ca45ec6144199833209a406d82050353249450a87b50812100c1fd840509a61a948519091210a429424c8447006e12d432289f9140a080427885430a8244ac3a489310272284443b81a9114615cc428426981b611d423e86630d4a137420284090c3a283420182010a8244ac5088627141108065028405081218745068a15090a11d42c488af13f90666204840504020814352861d04d2066423385470a8209d402e895c84eb11d42428589080a18ac84e8b1916c215dc5a24199880a102430e848508ea100c0cc862b0c5e2dd45ae8b4d22562c842c488ae833310242018b6916da2d2418986e50c6a06645ac88fd0be644ac3068a95163a40645e882b306da1354052895d068e26644dd8ae084d311d423e84dc84030804102c75f1839080e074854c84031ed42048403080a1a948519091210a18748528645088e01741008b6d12ba2c0c77482030a8e4e045b4420180ba1a943da847508fa081410087dd09ba09a45ba831304e90806102805d0d4a1ed423a847d09ba08041348ae916ea0c2c13ace590e5109a6102848508ea10149c08961169a4a542a1909d0aee2c82100c7b50fa2151c4b4870705be25120f8c3bd003600b418b915f058e0fbc377870b01ea032a0f3c5d10d99069e41c9086833f134c891419b8dd605fa0b1c6c1142904e63618a0881db28840768a408223008c23e86fa82073cf48f48f2a81e7408413e40db890a11d4011847d01b603cc0818b3d022204e45ba816312ca0c9422e8543252a443c538882916a22c940cd817707ee06cc0da89d90b5e26842cf80730af23eca0cdc7b50faa2ba41878293074e06b437b8fa482c7036c0798103167a044409c8b750812101413b8b6d01b2058c0bb8ae90f6a066c538869701b2066c3168a708337069c18a8713040e0a4c553912f10e21aec465836482c7044433e83470bca062c06d80f302062cf409c8b75062a03640778409080a09dc5b6848508fa153414481630b5e06c44d0821f153a0ac40f841638faa0c5406c87130806101c0ed92b705ba1b1c34b8ac30a3629c415083ad014a081c42a8fa0827315042a387d116a22c944b28177079e17540d4867d153a1b1c1a380ab03b61654402411181b6040c59e80f302b210242038b7d02c61ed40888ae9075604e45ba87170a82151c3958b51164a2594370859d01b21ccc46484230f3504e65be826902c5044606d8b7d02c6040c59e80f30812101413b8b6d090a11f418f87dd16a216b45ba859d022225949de845d0d4a29c43418f7a822316740b187b5080610140d480d9062a116c11984d30402082c2e68a7111821a0c35f410381b603cc29d8b750a6a2c943748b510a7a25940d484050462072c0818a9d015612a40bf80d70f6a2fb406189d88207251c118882901b603cc29d8b750e3a1024202827716da07ac0f189dd16c22914105862714e20a3479440f381b62c2c2028475080611f426e80c081b7036c079800f0812101413b8159004611f40818707063e1f743ea882904660fbc100820b068e443c142811103520ddc1c48b4916aa298c51a8275156904460d4819b1321040e07982c9001e1a94353882902064314011847d221e02147434103880610148179027206240cc434902481b703cc23a82c908fa137400786a50d4e134c3da8485064a151c22e8711046244a40e592950a7a150c17c8103014a036c08881ad027205fc5a64139834206b454689151321044600787b5022205fc09c8057122a2b640d1898481b70c9489482f90206029411881cb1052003c3da80db033e04e40bf8111969a0444590419f864a44a417c81030462003c204840700ae245416281e30fbe0d648b3833282ff0c2490192688273) (ReplayFast.packedGroup 6 0x4540ab8191023e4c5c09541918fb602f427c821d005e006c4be80ab12520c841418979039a0874017801b06f20e2c4c081f5032225d411c905482af045400787db003613c4016814901a24ed407981a304020d1c1bc838b085e055a0d1c1a3025504560f38115001e1f6c00d84f1005a052406893b501e608740178201071607c2100c21d001e00bc00d893303e307d40c88975052e3f3a0f3c115001e006c278802d029203449da80f3090a135c0d1c21d005e006c1c581f503223a9a08ac00f0fb602f400d84f1005a052406893b5090a13e40d1815f015a06cc4da8115125e3b341bc810714f1068e00787db09e205249da80f3043a00bc00d81a3039b24cc0fa81911dfd068e10e802f00360e2c0fa819112ea0a5c82d4149801e1f6c0d1800f071a00b40e68321036a1e341f983b902910736007838d07ea06c405e81a3039a13e423e802300f603cc007838d02b2017449e821d090e11d42048403005e006c014847d03ce02148fb8dff1e4a2ebc0fd807f0c05079e74682291d35073623e802300f61a2a0d1c00f0fb6006c01684f1019e06d4007838d07e905de20484071c4e38a43b8415781e6003c0c881a3064200bc10e801b03ea008c23e802d12fa26044ba899d05060a7c18282970e1e431c8878979277e210c0bb83ad04720b6c41b896d04e6055c80941a3803613c401680d10346017449441a3843a00bc00d81f502be3a9a0c8c21d005e006c0fa84090806058e0c78701027319bc30540f382c604e43da800f0812101413b8cfd01e62da40c8840d039a2de4355867714822f745368683051a3cb20c8c00f19fa1024202827702b20c7c278801b08fa00b46048bd3070e0e341bc838b07c62a644ce80d1157e290405682e1173e37a41059021046903ce007816319fa1024202827702b204e43da84f1004603cc15b819118122f4c5cf83e3041608d4877917701d206cc2a64191801e04e40b180f3063e1ed4278802f003607340d18191070e0e2c17d81fd0459073633786aa832304e40b180f30f6a13c40c881a382b2003c15b8cfd063e1ed4242802f0036101c23e840507e2068c17a83bd031a07f402b85b3266506a6531828d1469069e23a847d26ed0636588800e81e7003c3da802f00361b143808705031a03cc0c881a3162207f20d1c7b503330c7c3f9419182b2003c42e86aa81e71024202827702b20c7c23e8c0917a62e7c1f1820b01e5063600787050e021b1467e8409080a09dc0ac802f0036103433e919d0d020d1c1c6838b10ba07f421b8a3d144228744ba8a3917fe0c2410385e311ae233a0b1c00f0812101c0b18a190e321cf420681590d2206343708a0d21ea1c0437c870511f6282450889ed0c4e40320c6c6810e7a1c64204840702b2467434886e113d2283438086f9040e28248d88a1082c7003c09c8163140905de1de80df08d9058e3de842f142104e600787db103d038609c85a31351036e5a28b4d151a1b9c0bf4093853606b4815405b80e63eaa007c05b001e080202dc19901b6100c202805b0126198c22d80c105360a445668a570fba18945f48b028127016c0cc8229080a102402d86a50c3a1ed4007819902b2036c23a847d142a283407089f50532279450284dd02ee06b40b187d10a8e1504049833513fa15dc823417781b6066402d80e113ea0a644f2840508121a9430e8a0d0f6a003c0ac847508fa281426e81ad02c61f44233854714120cd42f38bf082c727d450a840314221c4418786270e4a282447e83f90be618340e589ed02c60aca070c0db080a1024352861d141a28543da800f080600bc00d87dd140a28443888627141244ac1fc85f313fa072c4f681f50aee0c24332817f12e202940558389137624c202dc05b166e066202dc0db0332016c50a8a05004611f403d81770d4a06340748a01011a3ddc2ce80e114321f544fa418d804645dc0cc808d1dd505de06d805b0cc504e62ca859d01d22802070c59501d228042ce8a190fa2412450889f1074a0d3c8ca405b83320a4402d80e114c618945a440e183320a4402d80e1052e0a6c3da800f027229a452987d50fba29d453686e5032223ec49d8469136205dc2ca859d01d2297a0bbc7b50812101490686810c3904e63da862515c228f43ea87dd16e22da4372819111f624ec23489d10272413c55d837504c104e62ca859d01d22cd2070c65714e1016e0cc809100b6066414d8ae90faa2df45a881a30fba2dd41898139124e0a5c3da83fb0e5223ec482893b118e03842e3818d02ee197a0d1c5950b4616744ec80e9167906365228ae9209e173456181a306ea0dc479a4177893624ec87a87130ba61b9c81c88f5096a460439c85990aae1e6c16a88f281c3016c0cc829b15d21f745ba83130f6a1ca448288c716a21f545be847508fa1374046805d0b9a25942ce853d1679016e0cc829b0f6a11d423e805b0faa1f4456c8ae50dca064448288c701c2134c26e81770aee2b442a18c1a82ef066404685ce81c30a6c07c405b83320a6c02d80e101f3100c202845b0c6103860cc829b08ea11f43ef84dd0a8e306a049c48508ea11f42c487df0a82137202dc18d01c203e409c875d00b5022e049808a80b7066414b800f01b6100c048806100b605dc3af8f4482ef121423a8409080600bc00d86a51e0207ec2f0912b0b1242e494590d08273)))) (q (q (ReplayFast.packedGroup 6 0x48208fc48708ea1024203847d0546107c15b86e10676047c4d241ab903e016c06981c10e0e003c23a847d0e0607340c840a9903e016c06981c10e0e003c23a84030036101c23e802d035602a428d80c905460adc1c881cd8a82137448c40a9928a261400d802d01962b442bc80a91f9506ae02d8985001e006c01687030e0a42fc5c08ad1024315e47e540d380b6003c00d802d01a60d1c09087030eee1be4382881f072203440d181a7130a2b4453e8579015a3ad20d3c01b005a03443e4919d1642267454c8a6d0af202b41498fde8347016c1c8800f15b2264458a8b4d151a068418785e30c1a46744378a630526234a090c0d300b6003c23a847d02422b644c881a10332207c05e81690322151c26e8117033b21743af419980b62b641a3800f0812100c20387b50ef605643b582b70e361c5c5aa8b49169a0eac18783dd10e2232c0ab86031689055e37386270e450486069805b001e1214204840708fa10140ab81770ef605643b582b70e3a1c6c50d812102922b843528e6b1cee184473d417780b6003c40f817700b6073a0abc00f08ea11f40ab881f017a1f040c885450a8e137408b82b70db5064602d800f02ef2a2c1c841698e2e1c641c8415781a6003c2428409080e11f43bd81590ed60adc17d8a1b02421a9489481571bfd057e1a38485005e006c016811906f60dfc0fe8437045e28845208bc9031e14920abc29b0532038437941218806248a069c0d3005a003c24288ba81a7016c007847508fa034c0908985132206b448c84d309ba14f42a18547131a262c4ce87c9061e207c7d287cd120a2694463859d0b99034e6aa80d282932b542ce8aec820f0a6c14c80e1155628c42ce8a4881c3038450c40f3801e1e2c3c786a10409034e007805b037a42b497989851322260406980f305360a4c14c897112f225d4192820b0cee056446c82ff0d8a1e3a079c05b130a003c78e834901fa040441a897c81a726041e38173079625e407489a5052626342ce880680b7003c0838b1101e605241dc83bd004611f4275805b01a605dc0dc4149820e0524007410781e60ef41dc802308fa13ac17682f708ea006c02d80d3001e10242018407005a0e1c1c583e30ee2041c381851b0192150c0ce40f380b6003c2428409080e00b40b48379071604640af80f307ee0bac17181f102ae1dc408f897482bf003c0b4838b06f2016c069802308fa057c0d9807b02ef068c083c02d090a04644c589c3155a28bc26f810714b63b0c11a829713f9057e1f580bd001e0e2c1c3801b00b6034c2048403080e00b4064815f0e06146c3c28191086e182c5d18a3902ee17b47198e310ee1064600780d300b6006c1c3838b005e057c3818403005a0324203851b0f0a102430181fc82bf00b400d80c9131628bc0af8ea91bd23aac6f3824910ba3ae20b4c00f0292034c0078191162a05a4594819907da0c8c40f87bd164105a602d8191276a034c4c5800f00461f3c206919307e228b43c8917702d207c43518a9a8323003c38181910f9e0adc17183f08323016c10081a3037206440d3859503cd06460c8800f0402284c5508403080e1c0c0d18969060e016c4d280a70372146c0c58475004611f40b3917726fa03a40d58ac7168213741a9880501b2150410f839a8323064410081cc840b1d9c17d827e8403003c02d819903e3006c0168b1a839b165402d81a3037207340f3c05b001e121401687db07e222ec49f41cd8b2a016c2018407001e1c0c0d181b901d2146c50984750036121c204802f0052008c23e910f035613740ac87db0c4a150488d83f105d601fc895826103f61d0421b859d146906ae007870308ea016c2438409005211f408b81ab017a0fc425582eb00fd06ae08b84850812100c2038769266a248c3704191801e1c0c20184070046064428d81a722ee06ac24384750812101c014847d1c2e045c370807f0ed21bf20d5cf3908ea003c2438409005211f426e81590fb6150470b881f00fe4dc41308a350f7a29020d3c403080e003c381851b08ea121c204802908fa10148918ad302b21f6c70b89890dc201fc13e89010d55068e23a802308fa06cc2a1807b26ed06460078191064206663ed83f083230294007818b0036016c242847d005a03240dc82f1032216b40cc850f090a00b445d8962833326444ce89290d7226320c8c0230a6a03a48bb81a682af0e2c1c382eb063e21748bc8436822b121401687430ed20464090405b80b6003c1c6814881e71f6c00740bf817e033e38180f480b7003c3ed881f036a0e34069805b0e061be458a894d16421ef4594867d019d016e00787db103e05640da80d3056e016c07a8b1516521ef45908cfd01e503d620184070b0e146a079c94d019f01744fe405b82b2003c15b87db08fa008c0d8807b036a0e34069814312661e2c3c8874300b6003c337847d004601ec017801b03fa03cc0c7802d019e1f6c40f81a71312448c2a086a31e022d0c0d580f5140a18d45a240f58f7a0cda079c00f0fb6066202dc48508fa16cc06385b7162a270c5948a2f14b6168c146805a81a7003c01780f3043a0454382838714263b6418b80f502ae050c3ed89330f2219bc0694157822a003c1c381498fb60fd207ac00f022a284c278801b005a032c02b80f505ea1f6c357411581e613c40078485003600b40a493b501a2) (ReplayFast.packedGroup 6 0x16c076814f023e1cdc36387010ee6048408d41399482292451789ad146204ae187860482430cfc21b83c11482279451c8a2f15be287431a822a81db00bc00d81f5103e102420383470ef61dac21b871b179203b208fc0a900e6022404980d3020e045440f800f0f9a1f5c011847d029e1cdc08d874306820f6403d9386823702a40a78073090a00b443c820302350456039801b005a2ed2083c02f003607d440f800f0f9a1f5c0c5805b0e0603d405f80a5028204d40df90ad01d203e40c7819b16ba29045bc86f506ba0daa07cc409080604e2074ca2114f20a645d58f1c81a7003c06980a8818f031c07a40e1875623ec483893b150e1e6c06dc3e10536038206ccaa714bd024e00780a90126034e1ca8b108127022440f800f0812100c04993a500b628a4044881f0152003c017801b01a60e4c3bd81fd086d034e02d8089103e034c35380f881a7022440f809300b628a403980a9001e00bc00d83d90f1e2a94367843703f207f43f6897f14a606fc9a3820b136e09f2049c05b1452003c017801b0e021c143bb877315ba29f40fe81031116074c12a8ef4811302a402d800f005e006c3da808907221cf42158093233a257c0fe80cb15ba28a453e8a5303a60a3477a40cb801e016c1c8919d02b20adc06987c91532290414c80ca81a7003c51a81a9151a032e21b835d0f023c72044c00f19fa003c3da80a90112034c04980ca8113003c37c87b502b20adc2c880888197016c60f89f481270e544994089801e1be402d81690f6a01cc054808913ea05dc60d40898df2102420381590dc21d0c3da80bd01d20224499924b1e3a2ecc1ae8bab144902260ac8141072a0e4c42e80cf031e10dc82d8fcf09f228ba039c0a900b6003c23a847d00e602243da8169017a056415b83910196024c38383d507ae151c78e84dd0339024e00787b500b6056415b839101d233f40658be30b22036c06980d90125036e0078b4501a6036a074c59119fa00bc00d91bb11b624ca06dd01503a22a341c9924a81b3016c1c8848508ea11f42e185bb205240b454184dc81a70a4c14d8c0d13d1032e0078cfd00b602ae0e78c1b13e90226044881f0196003c0ac87d70156034a065c81f0112003c0ac87d7015604545888a40811703a459c408980e6003c065881f01120564069811501162c4451a408b815201cc065881f0112056400782b701b610242038115031a022c512874307b21b843538180811729241d58151014a0534082830f001e1214196873b24c2022c42d8ffb175625fc0638935145e3ef47d280d911f628c449d80e90b2a1e6a045c30f123a23f47d2808b158e0eac3cd85950b3a03a4558408b90de247400783a507ba0f841a4808b023e413c2ce81071511047e55080c71651022e46180e90b2a05e404585cc81b7003c40f805b01b604545888a28823316540748148822b3b746f88edf0ece095477640db801e034e20484071be21daa065c71f0321022600780a900b61c1c05f897f0f6a02240d68ad114fa065c374830924d226f447e8aaf0c1a2a940658151014a05fc15a81cb04b62eb2065c05b001e0d1c1ca877b218e28a40e584368113003c02d870712fe2b64546819524d2272c47e8907155e18345438ab5117a0d2414c90c7146a072c1ca867704c901ce054805b001e1b8c38086f90e0a01cc05580890f6a1ddc3b98151014a032c0d68b45151a036c0e581d304ca28d2065cadd14fa05fc0e581d304ca28a2055c05b15ca06b45a64089801e1be402d881f072201cc3828701015200bc00d808915b20f541eb8f1d072a1e040fe82628113003c011847d0b8a467488780891e4901ce00786f90156034c02d881f072201cc56c919d0196298a039c81f001e1c14380805b004611f43e48add14fa46748878a531d0e01cc4de8c050d021a445708627040e403494f91b081a7016c40f8391001e2b948ce8a6d01970a4c76e40ab815202ac007870500b629f40698a2105323b72055c4031dc2003c3bb81510ee61c1437c870100b600bc00d80cb15ca2d7405580d303fa290414c901481a71ddc3b982608197029400787730eee1ed438086e300b649a40bf830911fa072c3068265056a02ac51c835d15b902ae0e587308153016c0078403003600b40698707038202a43da80cb0dc61c0c3bb87010df21c1485f8773025624a44c58995133a25f40558fc91f9a17b40bf40cb822a016c06987070382056400782b701521ed42428409080e00b406589851252269408f876b0ece1b841ec87330232260475f815f024216548278921118e1734269891882433afc02d8985061a100c203802308fa1014074853300f625b406a83df0b460484241415f861a2694242840308fa16b44c680d90b3a120c79c8121a07a017c0599044823f121423e871d143638f42ce898c819702a402d80d30e0e07040ac800f0812100c065871b05d60bec38b937f1c7608543bd8ebf0c06057a065c409080e1dac06541158152016c0698707038205640078409080e26440cc937f0197045437040a980b6034c38381c1001e207c0548ad90196064467e8a0505363b72065c99100b60704007801b005a1c0c37c8705217e068c1a3812a8153207c02d80d303821c1c007801b005a02a40d580cb023e1be438281a70721047e3e0805b02d205640078191056e047c4d28b290be2)) (q (ReplayFast.packedGroup 6 0x1e9424641a18a264b220cec507109d066624884931e8d065e8e988848273194c09c41958ca24ab20c9c64d2501022604485da83231244270418fa24e10720a4c5e1042104f6253850f027a05220c6c1450a01060e3ad8d3283034a64392417f8caa14020bbc7e708de48ca0b4c4d100fa3f6c0b1d17b2441057e092809500d2070c19787e3101e3e320abc89f1f19052653b81bb127e4aea09cc56701a902fe09480be8257096487441218ca203b208fc55d099e035208dc03906e504663bf8d52801b012c006411581c615ba007c00f03bd044600781ee821f003c4b94107801e294202cc00f00b103ae00780ea81f3003c87e40f7801e442a07ac00f1f8d03ce007932481db003c85040e9801e14da071c00f0e7d0386007919081b7003c34a40d9801e437a06ac00f091d034e00790d48063003c01840ab801e19fc39f80aa801b09c432688a480171564006800b1f81033e3a68342819715542dc8580818f0034944403d807a259a05fc64d0ab20cbc08782a4817b1b2c2b740ab83f207dc0e3870b0dc102a609a869c8127147c200408b87760b9c18b831f21b243ba044c00f04260864018407382b2448c810881680b7003c52c93590f5d00be22b9208805b03442a180c880531c742a4402385d60bdc1f8401b9d723aa41248eaa801f016c007801b0052207c3eb8ae500b6006c014881f011629f43758309001e008c3b4877515b215c42428409080e11f420281590f9a1b84576871d0e36286c56a814915c239ac0498725085223ec4828acd1276231c2a180890b964ed45528197155e26f2014c02900b6006c011800f0812101c3da816902b21dc4016839115ca1cf415b919d10561c0c3828a5315ba2b4453e802f00e627d431a81d1045501ce00d805b0f6a003c0ac802d07220adc204802302d2101c3b8873d10562b743828a7d15ca4674529802915b215c4202827715c22fac103900d11f6241487a88c723621a046028b010d5226f42ca84d3032e1722017cadd15ca1024202829113ea09dc57086ab17d6174c10386810c264032016c7b500b6006c0078cfd015500a6011805b001e121c23a8409005211f43bc881f02d2056403f401b8046016c0078487090a11d42048407005211f4016816900e60d1c0ac807f0036162c38182b70dc20e443a183b504c20d8a00dc0290812121c011805b005a05a423e8475001e01cc0ac807f068e1ed4017801b017a02a41c783910e7a20ac13081fc8153003c017801b19fa02a205ec0290812121c011805b005a05a423e8475001e01cc0ac807f068e1ed42038265017a032c5d686f90f961b845d9874306ba289205ed24b071d02a6233930280e700b402d81690046003c204840700e60f5c0ac87711e3901ce039802d00b605a4011800f090e11d42048407005211f40ac877100fe3b7c011800f005e006c0a180a9083e33f423387cb17c607ec5d9837d03a23bda054cf3d0f6a02f4007805b07221cf44158b1f09f501ce0ac800f0046121423a858b0e06016c01682b7072233f42a2854103262f8a016c023001e1024203881f0efa1dd43b4808b02b20adc370802d0b0e01cc700848508fa286c38b871d0ae202a4063835f017e385a063c99d12fa26944c6830f0dd6167419c40bf9542167454440a9951a0d7c4c84073834206b44c8402d80464ed440f80a90116003c242847d0e3a0bf417b87170e32286c0168a8d162a2d545968b4d060649a430288fb1396216455781af156a060c1a48430805b207c38c871d0152022c0118571001e06b4016830f017e241448388c7150e172c0398b4101b20eac22e80da80e706b4553859d0b3e29d44ef845d155e2864076829b07c100b6242847d14361c6438b82f70e3a00b45bc8b3900e6167455782ef1f2e38f2054c0a90127024c8f940a9801e008c3b487751305024e02d87070046003c3b484090b0e07040ac8df10fed022e00780230ed21dd43be8409080e0a8c37082eb106a022c28791f28117121423a897f0d6d022639d83b10f2603dc3cd8119137901ce54c8abf06062de41a4919910da24ec82780f70b2a0e6c04589d48047022440f80730152003c2048403080e10140ac87d70f9a024c06980e104ee031c06a802301da038c54c8a4106ba3c740a0877b0ed6033c2ee8e551c5a13e459040e383160c3c1f088711196038c38180f5028249a407440bf817e038e93487250dd22a12011c05b001e1214203802308fa2abc1c081bf0b663c7405f80e302720d7454c8aa1150a26d40958a8881ab062c02d800f090a101c011847d01aa2abc0df85b3017e038c14c813881ab03b414c8293148229245128a1d17561cec105830f07ba0444436868124b1031e0c5805b001e1c141c9897f06322cfc06381bf106a07ac55780a501da03e406a829905260bdc36780f3143903e678e80f9157e2ae455d830f0dee055a07cc34b17522904517830d0dee0692076c3ab074a2b1a06ac18b05320a4c5208a2f126a28747de820b268e035417f40e181a6024c044800f00e6062c0548409080600bc00d80ed0e0a0e4c07093a503f103860078705103e1f343eb81590812101c8af80f905d60c043b386e1086e1ccc52089e5149228d451c80e104d903b6069800f0812100c017801b03ea058c05480730112024c0698107022a00bc00d81f5103e003c3e687d702b2) (q (ReplayFast.packedGroup 6 0xe2065c493019502261e59192806700cc77e8033002202247a940f7a0d2430a044d123006602240698f4481df33bc3dd8cf081a7419c34981e0811300cc7b284511e46448c7879327048a11842f5904110424424935823c806703bc06984c900664cac0448441089e114c21c8f4b172a213428585fb0bea005427780ec8113448c07b8033094e4cac83080f90ac2157c0449127172903de24880f716fe064488e889d025a02443508f2e81ef448c019806d01e6024479340ef81223bd2039c5ab087d00ce01980911e4900ce0699123099201f45bf8091011e246448781671d86418402884eb00e6054c22980ef1e3e00cc5658063042903be04892131e4e16e4257890f02ce3b0c0a984a508aa3e4490488bf1d55034e00880ab81223c82051c61b00f5022e29c8a6080ef13e420a406584a2092c7834011a4e2109c327801100ca448c2688fdb00fa045c16c902100ee129c10386a122ca03e4060845b0ac2157c1a29229034a3cd47918f651d963dac1148a9307a632f418f8d5a80ef448c2688011022e01f47ed82d920420ba4032822d1e463d941148077011609641f482b90146034c75940a39e8a00dc0248f6120be089c44092410ff64bba045c065002201dc7a2842708b63d948918f2304523c3c7b0822d09a2045c03e8fdb05b2408417481cb1e6a091c04580a505764bdc7659133152604a40868cbd1aa2218c4cf846b03363582045cf3504523d842688eb320be02cc43f8ecb1082059c54b826701de08bc7b5407780ca00447b291231e4608a47878f6109a2045c03e8fdb05b2408403684270c9e19642ff894320ee071c055917b04b23cd40778f6b173a0f4c133808b053a059c41e810d1d950196891932b00220b6403684270c9e2dfc0328449094e081c350916501e603e404485530ac2157c2489229034a08e403b8185042901de0488f071e5e3b0c793832f024a055c09640658022448c268932b00fa3f6c16c902105d212b421380770182066404480a304b20fa415c86a100ca0854069c141072e4bdc91d40a389a24cac03e8fdb20420ba4256823901464bdc35080911e4a3cbc9ea8ec30b86156410f40a38112066425682150146019604880651e49028e99580ee8113024478f4077a24601f47ed801109a201b499584270c9e213c02185ff1696250c83b82d909ca4084055917b0a820ba412c80ef173a022c0b38077029e24bc051808901a610cc5bf408b811606fa077c4d100fa3f6c8108169204641b2053c5bb0aaa00e2032c8ff1e5d00e627c803b055500460c584270cb2448c2688fdb00fa004403283470462030422d811705b2408418083e9007207446648f2305320a4c6518caf0ce619dc34b8cd719ba337c376852c80730244032912309a23f6c03e8011022e0b6481080a7042a084c78f80391de9029e1f4814114f6070201cc03907fe3b0c7838f2900d202540e187eb03210196008842708b60304118825b00ca3cd40e88ca303a63c8a032c09104b608e41188ef50c2a3c1c1258ca2806708e430a8ef51e523c1c78f819904550046891807d1fb6134407b80110282045c16c902114f64b02008d12301ee1344327806d20ee154c03e8fdb07fe045c0f781d11c2240840bb83e91e463acc7658f0f1dfa08b40e68069012a012401981c30fce1f8400888230ff220440ea8065014e03bc0858153037d07be07b9123022e08540f78091095a1344327806d20ee154c1ff844b009200cc7618ef51e0e01a404a81c30fc2004444c8811040a08d63c2896e840b3b0c04a8dff10963c94085849302a6461c0b48f2e83df03dc08b912300fa3f6c268864f254605de0b3807b0026129481081ef07d210841088543248103de25291231fb613440bb825b01ee44cc11a8f350462074479181d3040a327a11ac23922463f6c25284d102ee03dc899825b046202440e78ef51e0e3b0c125832f193d03de09a80f7015108be1e9829c82ef448c08b82351dfa3cd40e8804904b6045c11884d10c9e01b483b83ff1e4607347598f0f1c2227841578177193a08bc7654235846a08e60488f1c846b085412d823109a2193c03690770aa60ffc0248091006637fc77a86151e0e0abc0af824b1d863274117d12d059e1c148d3422d889a3d92115c24b24ad089e7658f451ec21114057421f89261d6c91c9186843709648ba421981c62c2210ac0911d55084e1f481012481081e253856301f105de01c81c3065e092c0af809502ed08165498eca8407168445c846a830b129c854814301fa080c28782a323e6116c0c28b6b08323e7a101d2fd215203f4287877924dd02a60b380a8840316ec7b541fd8db21b1c28d41f1912e0a546cb93431b3102f607180bd0f1507be037912d01a907ae01881e789da028a0efc01f022506ee27c8445092e472c82f40ab80da193c2689077109e139402185ff094a19fc05580e3128e20a40dd850283a7091c128905283a34d7484c822720b1073e9ae8614822303e40888a9e839b1a8c77e82451e1d071e12184d100da010c7918e111ece383478785ff109e12943278fd720ee091c33f84e51e6a038c23886e1128e20a40ddc1c70bbe18644ee81fc821f050c07e8043094614642848a4b23e62dac08791ec834303f40d041ad80b228ea0d5c2bf0282476a0d4c7591059069e85380d4834b096498841a38a06) (ReplayFast.packedGroup 6 0x4a5200ac00f00e600cc04580150efe143401380530055009e39682bd0e190056019864f034a022c40a8aa3251e0054013886103f60b2c888896b037d027e019800f0c9e022c2538815099219fc0ac914900fd022e17b808a80e700cc2fe800f102a193c0ac822700e5022e264864f05f6418413e91ee80e72a8c8a4928e802f1fdc0129074801f005c019800f04b22054327808b013e19fc0ac87810ede01cc11386e080e7132429885650b5e2dbc2d6801d00e5027e019808b002e045c8919061022102762b28992811749c400b84772246400434b9066805b132421284390115006641f87b90f8633fa00bc00f022e006401680170d4213248918051013a21cc051409da0c213241f4934c802f006401680170d4208ba016c033001e096440a864f00de430c113856b0ada045c834922902ad005e019800f04b20064350864f002e19fc3c0876f013e00b4861856f09d24acc13a912904362b5c015402d802a009c0b681f91052464a00bc66f0066003c12c802d003200cc00782590d42034486185fd2246005c06c809d03da07744a3802281b30f3c110839905ca1d341a2402d857e00b41d040d1802a009c5b382d6803319d400c409f879e209c0fb40198c9e00cc007809f0032089c15c815924e213241f1820480331a8404f800f00660ae4160867102b2006412c88150992034438c86970d220b741ce80d903d220a41198a73082e039c09b927081b31c642648ad7227610fc297852905fe1e9c37040d1a4e200cc0078259013e193c2648159057202f43388ad70456034204ec897045a106c04e81f1052a4d043e18d9a81a305642648262813f19c4019800f04b213248d781f7013e0c7c30440bd9052251c11990e304161a7a04fc00f00660964350839905ba19c40fb80df03a9027604e85bb0b86425a04ed09b0b7e4252045c053229a0bfa00cc00f003200b60a09270803300cc007847b08ee006415f8259005a0e7c1d083b90ce204ac7628345128e0c7c0e288d8805b003c01982bf04b2132433d81cc80330afc01f84c924ea027409d8ac5235a44dc34c802d244a481c29c843903862ddc9048186802f1a5c8c28a58801f00cc00785fd102a193c0ac86730ce219bc00b8227017a053c49780191c5e452486180cf03a5006600b800f00324bfc143402380da01440f580f88033003c33786710ce6452406840178d42006401186a100320fd40078673006609ec1fa911b002e435c8914017802e022a00cc64f044e003c04f867102b200cc2fe8815099202f40a680190576098a00cc033102a003c2fe867102b202f4337867300320094068d0c3019e03da00cc09f0066205400785fd0ce2056405e814d224600fc264806d00a201ec275803101b206bc0db8018813f19b4007866f0ce219cc0ac803301a2007c012809f218648a43a680f7057600ae015912281ef071c9a540d18066003c0ac86730992022c15d80f6811700fc068802d23b6109489481f50042022a05cc0b9002d074e0f0934a802f005c94140f784c649c205ec06f01ed00ae264807b09d6087a007c6a1099200cc8a4800f0cee19d407190c3161246bc891927100f6484c05e400f8d42003c06f8829223600ac264865922460b64938805100f6419c03e89b70316059c34b814f125e44cc0f781d281bf267c959853b0849003e8a486a1099200cc938828904320a14144927105060a2401984c924e2045c00781f715ae0c6c1158262801f0a240158277125e081c01980df067a448c9a58051001e09b213bc277040d0a26144927104f60a24103802b0d4249c41de83f10646448c83381670d2624bc219828d96fe3d92144c287040e00ac0a7827784ee49c2143c1c124e1086633b8675043207da142c1b3040d0a0e0d7820684f706c4103427782ce448a102c2052245070e21281c2817b059c05e427589d213942a642739832305c3db8c1483df07bc98a400f80da19e400781e701f109b65cb8bf717fa0d3c5fc402b805600cc15d927102b209a6264864f044e098e9a6912284bb06e48ee81c084a334cc69887c51a2d08e641f939119d9084e1e5805a84034f0c0f7d0b7278a313a015c02b099200cc41490d909d6448a015c20724e200ac10081ef224501ce264869100e507be0159271035e06c401986a109920144887807d24261a4c34b899f03de084c2cd41ef8cee0756117822d03aa07ba117cba11e5d08060d780330c9e089c86c91ff224606de0d781b102b2132488782050d260cac2a0932e805708bc100822f0c9e00cc01f822724e21a840ac802b03f6446c07e81b6805700fc01581c515f508be938822f02de448a117c033240e193c01f822724e21a840ac822f03f6446c11c423d8a2a033211cd12302b2419c27e81c0845f00ac537422d929e4d046ea87bb1b1d08ae38e9250844f13248308ba4843f0564264906700fa1a4c892421380a205dc9974207921e448a102c07d2041080613d912283a73d0410081d31ee908065cb8bfb17f22ff46838bf683df3d841008f6283c30da45f089cd179d07562df85c31ed9074e0948ed6839b00fc952803f23b646bc0688539005a10ea0e3c1c71a1212046ab83511ab9071e1e6935f1a11070e890805314c1064643b818588a2417a0bbc535087d055e3c0867e825b05cc3d485b0800f208c3ff800681df03bc66540398262))))) (q (q (q (ReplayFast.packedGroup 6 0x7b601490c883d700a47b141e9805242d20f2c0291d65078e0148e3683c300a480741d5805239a20d1c0291df9067e0148f44833b00a4791418f9b562c046d441879ea23c7c1e98f3082f70214790415b810a3caa095c4c70aba0352088d0611c1103ee1e493d081cb3b0c1248ec08197477c12b4091a7a2024204cc8250cc102462d985b10aca159c0f0400b848e002a047c55501cd021e03d801301f501a6123864d01c900a6048802909a61d7c00786b109a600a43af800f1e5a021c79384af0132129c0478edd09220ff43bc8b5b1d8601a42ad80cb0b1a13c48e080df90ee037c42840cb810e3c9c04c808f1dba134c014875f094e1de45ad8ec3001e3cb424883fd023a050c0a280ca81ef054c87b40cb842a3c7404a823f1e0d021e043808f013200a42698edd1d1a1d7c267817107a2466c007820f149d026626992710052134c04c80cb1e4a1d7c7938f2f0052113c269800f1e5a3ee444c911f1e0d032e04c8f2f005200dc227849109a605647928dff0ebe448c8cd800f099e05c49098f2d1e4212c47dc91bf1136226410a8847110603f420891bd268e06fc278851d01ee0c8c2a640998052134c0c791231e4a04ac79385b90aaa02641f5846516fe08540c389168133134c00781110b7200a4227849101323c840ea8b7e813300a422785550b723c7408884b11bfa37e42699123006e12441fe8427121e054c0b393d51d860aac03484f709e649240659173113622643aa8649101a224444a90f70b4e22a404c85228257134c16c91230052113c0ac84cf02e205ec910815b13f603f48bd812b0ad249120c7c02909a61d7a095cf251d8602bc755411b90ee38d2074c32f049e0902072c06b0ab64712039c885237900a678f819f09a6056403984a30052003c26880e50236285c93882d9002e392c0748f2b07fe12b47618f27134612542ad85f9154628fc783811d028a08ec78e411b8052134c0078f2b1dea3ca44ab8f0681d301b42ae919b01d20f42072c4d3001e2dfc7958f0712ae48b477a402980e6067c269802901ca49c416c8111002e046c8b28f2a8237112c1ff84b102b2125432281e51e4e142c42b8fd9031e3b0a072c02900e6067c0ac80e503463caa072d0610996014450b804300da29fc427819d0a2e03b48d492e5041a0ba417a80e5025500a6039819f09a605640d1802924e2044400b8ef51e560ffc02481e3042a046c793850b10ae4ca47618f1d0aea3c1a08dc4cf21f6392c78e8f0702363b0a014c1a302b200a479541e587a22d3c8cd87930a3a099c5a38ae3237901ce0398f2483c7043c97341a9828a1e0a0c7d23111b904ee17c929281a7115409d40298a16213422a8b9509de17d42fd850b094a00a48c791268157133c8f1407381a6067c0c784d3001e056405583ff095a112c93882d91fb601f49a78f2b05d2078c76181a902e23c1c0398f1d0332487a0d4cec300d2134c0078f2b08960ffc79381a92289078e269800f1e5613440b3807b003e3c1c035864703ae451479341d7951e075a0f0c04323da180429a8420831f067c06984d3002e04440c78ec30ab2124c5bf81dd80463c1a0c7c11109a6005c16c927102b2059c0c78f27099e15a48cd91d702b640041e0917b24420f120c7c44b092616e40ea8f2881a73c7c0cf80d3031d07662b8884b1d55063e950818f0347134c32c86ac831f4864795805122ee132c028906100da15c40ac8455265e4824294818f20ee412c8da910e831f12943298511031d05ce0d1817283a71d2c0e9417388aa131c908852b1f8a10e40098055206e187c21086d708ee4bc42d681730f5a4bd48bd89fe83af15a48eb90e12001068e26681a308aa10e20d1c455084a13242958fc5025a185c8bd81a30fe1028e26580510a5e14ac051407f849e01fa0eac79922c649220e9c74d01a9062609286290ab606220e6c24315ad071e3a889f2807b09bc01e804b0c22118445240d98f2a03620e1c6b3001e1ac20dbc22503ad06be36286d30a3647ca01ec445007906a63238f06818f031c97341a593b62374955419987d20f8c17f4137826e06f20cac2c30479002e326826b001643720c4c32f14b9061e08e92e9109505b64ed8f06802b154400a854e82bf0a3c43d905e802b138c00a4157871a044a065d18d116a032a0a6c49b1ec104ee5ca8e39265d04ae89f8a3a8233179c4df88e1223a38d2088c0911e5903de1079020800f00d400340f39d763dcc0938ed481d74d943d5874701a9036613580d881cf01ac25c864d04d6165c5ab4007855e092c2ad815f065e04947c68813000e203a06cc64d01b2233206fc64d1e0d0366477868881a304c475740c7828642a407e82bb04b902f669c81991e89027e3d887ab05ca1b1c11040338a4e00ca045c255035101fe24d80c680e7126c9444023896a008a019c4cf13c500b62538118805717dc0ca4027894e01fa011c3ff076500463da93ae801f003c008801781563d4a00ac0eb0a65003e0078015229203ca00ad271001e00cc3278073034a1a8400a801705c60bb41f840178066003c327808b094e205426480230efe1db403f8aa3002e1b82011c00f094e00cc00a808b102a09ec8f24015802a0b941768268802b05640198073013e003c25386a117221324327801503c6251c0f281d92152008c8898189017a00b40df919314b2) (ReplayFast.packedGroup 6 0x138443f88230bd64dcc126814c846f29948914235a6d6448a103c55506de08120ead06103a907660ce82470409047e036811e839f081c00b41618c8e15fc2ac88e6801b00340b04165801a05920e5c00d1d2d069e0068e8e832f0034749415d801a3a7a0adc00d1d35053e0068e8c829b0034745413d801a3a1a093c00d1d31042e0068e8881b312e406c40c9833a09f410d4085820206fc0dc83e9029d020e00f8013019101c62628171240a466c1078d2f04fe44e429e91c6807b18848e491f90a86266a006d147001a065c11f8085007a3c84794844d0d0d0036532800c80cb13fc689405384f2142c22c82cd1f6e154418d91828097122432886530cd24bb201ec03d02b500360068434807b021401e404785423d2a01ed147007a014c796800d1e4a3ca40258235008e3c1a025cf29228e00f402581cb0462073c0328f27001a3c940298f2d094201c409e8f1d1d560abc0418ec316b61de458093211e5e1e5465d4083801a3c940298f2d0ab60254092815d021629944078f21110e1e62032c00d1e4a014c796803d0096072c03890fb039e08c478e823f0502019412d8c9a807b05348a3800d01063b9c76e81271dc2451c0068ee7009629947758ee3088a00f20a6c053034d012e8a3804b029906b61ad85b482e712fc22b8438809705cc7bf817300a63e140068f7114ca3d6c13c8f4d088a012c5e38f1682e700340b9843482f71b7436485f7130d05ce029817315e504ae3fb812a82e72d4c0b980851e0d05ce36f8085008f3c7c14e8451008e2f1a00ec457003905360428ef4813f159c3a280d480cf11140b98b5e801b00340d6817b029a126c04f8053186e12ec2aa8af307fa019c3228085111e447403a41bb9e9e18447a541ad813e056a0bdc09f02b6014c5799147087a451c9b5817b035a155424d806712b62d4a0d6c1ad1eae3ddc226903f1e2506b69b59146813f014c04f8c37001b0034138409f8b2a2bcc8a384a1013e1b7c0428f1f1e5211440dd81ad1e421ed43ca85bb097e115c11e41bba28e027c36f80851e3e125c794855503ba2bca04fc0850b2a2bcc0dd8f2f0f2a16ec11881cf19e2027c58092b719da33bc3e28cca8377451c3da81ad8d4e3cba0d3c0831ddd037e9a581a1034502c63688016801b00348a34023898e10e497a400d96a6065c0068047010a02c47618559004502c647c8b2f1d5603a47904023801a00dc0cb8451010a12f424b83fd00ce008c06f8410804700340cb8085092e13c427c8eab01fa3c1c01180b11e41065e0298af282e7103c442400d829a10f40a68053044a0a3408b8173002e1134308800d040905b622b8fc4814315a4562916e804b0aa401280a120d2069a0a3c4a12429040e24f9336803b23ac00e81028257127c2c44127893e237c285845908fe206c337858882073f144759339025503a65af8445032d03764c4913881b701b40d6405380a604cc8a3407f80fe3fda065c64713b645fa063c14708de0a12037d0a925ce0afc0634053a28e036c037826f024e014c13280cb0462073c1fc85d9194d032e065810280a7049c0298271228e036c07484c301fa01c40a081950d4a0fe474881cf0462479c21a817b01ba2f0467584470af6335c67b84db04c5049e06d8271228e014c07e826f0d4a049c22b852b0fe23f14475854f138a145450583cf21b1049e8a3826f00a609c406d80e911f2049c8a3826f00a609c406d80e900e23a4496584f111f20ff421a803702f6125c25b8447082221dc042815b1d8615640b6412782b6021414340e98286143c22140db81b609bc0ad40db852a053203fc647040901be266806e80ef03a403f4075a59e3caa029c26f029a056c02985a480df115c295828880a71d7c14a84cd04e201bc03a84570a563f144758425165e10e4096860f00a638d42f3845102b221fc8bd87e90a9e1c7c31d40538ae23b4470c8559024e014c8bd890d0a96153c636872f063a3e0c86c875723ce01da03acb531c6a21dc4418451010a133479083310a3a160c76181d90ab22b2c0dd815322d611ca037c06f01b610d2037cb531c6a21dc44187fd10fe23940428159006e0ff402380671e423c946ff833100de14747618b3b1e0e02540a986470fc201d411b91048543111c7ac4295986e0a5421a80850aaa12ec24c83fd1e5238d414fc16d10ed09c60418270852b021414a819d053b29947904295833a3c9c04184b702b212641fe8dff1dba3ca471a887725aa01be24f84c300de2d6c8be828301c619543fb429190be3b6a0bfc72f0aa104fe141813f02fd036e22b88eb003a127c905855d01b50a267e2899b26ad033e95a80cf01a9038624f80e0850f3c1c7928f211d863c7425b807e850b1d5c32e428380de158c06a4115822a035213ec249040909ee2f4824d849a410213bc5710052086a138c0851db9095622284128067159401940f984aa03e207ac25501e909be351800e84db126c95c42698c8a4c6a131c0e30f0d0976308863e84af05145dc42558942003a125c75125d50906041808d1d1908fe13782711e0d08f657b80eb1b5505360428f1e805300a40a641d18052074211dc029202108ae0148b9a844f00a4705422580523da210fc0291c1d086e0148f66843300a4733421580523b2a102c0291e1d07ee0148e7483f300a42e641f180523d820f7c0291ce1)) (q (ReplayFast.packedGroup 6 0x16c54b414d845a05343e187bd0f92366a0a6c14d0f821f1c6f0414d9b2e1ee46cc414b93d600720a3c23b03da156c0f0411b9f023d7478c8f4f07fe12cc4ed811a828b04a40a24073893601ca0a2c24f028904e6487801c826f419c00e413583763d0a096c44d232d04ae00e804d02ea01ea090ccad00ba2e3a078c37902ad02d63528f2e80770074004803b011a03c40a58151016a05e48eb80ab07020ddc07a814708e631fa078c01d0076023421e91d50012202c76180b51e3e3aac790844701e1021e76e8eed1db63f8c775403b803a002421e91d51dc23b8c7528ee71dba00ec776826f1dd6021c777403b9dd600ec1484117970601745e140ab8156007207dc0651609035e1d48eec801b0074036849f023e194426781390aba286c0ac800c8197002448c406d80da007204cc5e9013209ea060c4a504b217fc42785110cfd021e02480e880071314001932d02ce04d4043934e8153059c09b406780c64d3a001c4c50152470c0b39286800312d412a80010006019a048c4c102f20ab47d88637152d01e60e983448087128402140719a6a0a646c9404382f60632019c06d098a0352016c79502990036006877902550026004801c801b00b40ac849f0982157406a81ad02410026021919b001200340b8803301f601c2039c7570195010e0e1800982b20022019c00d02e2133c10783e4801302440b89151099e010c048852b00e600243da81710316165406b803303a208c422d80c119b6316466a8cd303f2231446088cb10323e9416882d302c900ce039803302e2454400684cf00da1ab403c8fc30421035e048817122a2133c29f9220812305c48a884cf244205c42d887a3099e4544107917a80e705c48a884cf23364884039930d079202442d8407382e245447d884cf02c500260b89151099e035c0048159244202449228072812314f44cd407382e23ec48bd400981ae00240b8915102b2133c021c5392441002606b817122a200342678073109e00cc2958043001202443cf8601135e14f49104009801238840f181ef043239cc6c88e18808701cc0b88033008645442678a2724021e7c0ac860080e7045c8b480bd22ee014400f80d70a3a00340eb819f03e2089410a8017040a12d42ac8447211601ca082d17b13dd035e8bb81710b621e8c006919b009e09fa006c10513d6070c08291770d0205c426785950d4a1e84007915102b2035c048800c820b04140078116820b04142b4847708c645dc009801f02e2133c35291cf233645440ac8d2f0a7a14d49a781b9037e435c1f48a46822f12ac0cf410582e2242a006c25f086e003206bc04d0026007c0b89151099e040406b811701b5035e3d4812d27a214f41ab400d831607441188c55194a2e1406b814f03f2230449d88190f3a05940068cad075e041464f83a30621053e3da81c28047008c3e387c11a010386262806d093e03842ae935b0caa1a342d6868f221e14d400f88ec829b18446e940a182f202820a3c4c50ad205e450140558f5a05f402a4145865e0582099c1590266007201ec145093e00f4355413d898a3ec454b9139037904ce0a2849f098a00f4355807d1fb637fc3c14127911a007202dc3c900b5042e6688d010f8e33c2040d25f068a0f0c040405587922a5a029c05125a210fa011ccd10f72333a00ec01d039604f40a381270aaa008c0998e90804701540cb80490216057400e81cb00464dcc24d80532246214c0ad92370c22113457f916c828f448c0a3813380aa065c085815d004604cc9b94147887a3a4209ec055032e042c0ae802326e6448c22c8e91026721a40ad4055a24601549b58e9080ab042c0ae802326e6056c1fe81472246191400e81cb0936115c02a8127031e04f40a68e351d9e04cc43b814f0fde0a645644055a246115c085815d00464dcc0ad864500a605b4475860f00aa23dc7679037043a07320c7d12308ae056c1fe81470216057400e81cb00464dcc24d85bd1c6a21dc57a87ee829b049c085815d00464dcc00e81cb1d421d5c3ca85bb031d051e891936b1d2211440ad410ba2461a94085413380464dcc00e81cb07d6053c08c81a68217056c011937302163a4471a887f11ca179c00e81cb09363a8414286470299042e09991228047008c137815c815b1b7490e402382b6448c02986df1d221a0400e81cb04121144056819708ae1a9c750814f04520534140826b195e20a404781270a562434011408f892e0ff404740ad8216053a00ec01d00a6448c056815d04f23a440ad9373046e21a40cb401d80a6448c056815d04f23a440ad8451093e053c3538ea1028e065c25f801d08ae049c3ca814d050209ac52a80eb1a89051e0ad80ad02ba042e26c814c815b056c891814f04de4dcc02982791d223f8c0a64053846a3a4411e81cb0a16448c4a98053048204f4085814f04461a2c22c8147032e056c118844d1972334c15780ad04ae069a11ed123046a3a4446f84c302ba127422c9205024e042c0a78223028e065c0ad8231089a10b466a93730b761a9c7504235846a09bc891810b029e088c0a38197088e08d420593730bda094c87f887f0fd2056c11883f919d6190494d86a50f863a8211ac147032e0574085863d02b5051e11a8e910216056c228823d02ba051c9b98f99029d051e0a39122847b09bc08582351d2208dc0e5849702b6) (q (ReplayFast.packedGroup 6 0x140f2409b8452019204cc1d5029605cc72d409183f6052c731407788ae08240e64065801a067409b806500eb1a4c1164065801a067402ac457039901262eb86028077027c02a400d809209bc0068f25006a3c8401d8f270aaa12cc24b83fd1e560a7c03a40499e5a0034792803b1e4e155401a84971e420774794403b806a003479284971e423ca401d8f2d01563b0c2ac81dc80770024006803b006a019476180f503ae012403a40659e52002476e8035001a3c9424b819d024609bc79580750bce21fc43e88e52202031c05a400d807606746ff8f21006a0ff4794800d04de3cac03a849910ee040c76180651e4e12cc9484065833a127c01a8159023e038432180651d9d00360ce8f2900ee3cbc7908f2d01363c1c342800d1e4d01de0ce80b31e4100ee01d8eaa80df01bc97e87db22790126795812f1e3a3b74792887f10ee21f441990ed220207fc79380491d8601dc7834049833a05d4050403b8092026404880a5033a00ec84d4091813206747938091001a3caa048c09901223c9c32c819d093e047c32181750aba286c01a815901363ca407080fb1d9d0246024908d033a026484780912006127c2ae80330c8600248138035006e00348499091093238d42f3887f10fa2394400865d049625ea04ccf21033a026479780b38d4e1a9404dc0351e523cb44348f2a81331ed42ca8049033a05d401a815901323b747928dff1e52170424f805b013609bc795807510fe21dc47290ed02aa3b0c141813f0c8603ec882409b9e5206740b2802d1e59026602480991e4a3ca4137803501363c1c07d8aef1e55026e0ce826f026502667968f290d0a3c1a034cfa324ce05f2024c0350092111c79040498ae20674052803b00d23c9c01a905f10fa440443b849707fa3fd42aa9027009212cc81780e9206609bc80f89db206101a601a905f10ee43b42b8819d014a00ec0ba815900d202648038e571fa202cc05781531e3a0f8c1f4820f037902660ce803520be21dc03489b3092e0ff42aa80a71e5e1a9c04d8f1d07d602bc80190090966026204dc03520be21f4880828f0166402204cc9db1ffd01a60ce817502b2082c0b3812b003e004c027817d00d2047409881131bfe3c741e0819901b604040e84069833a15c4052803b1e4e0674105804f02ea04ac01a8159014e3cbc3538dff1e5627ec0af80a91e3900d678f814b033900a60c59270801b09bc006400b82ea03e41184005800a1d7c01a828d043607c40cf802924e208149aa82150132051406f4005806a00140058017033a0a3486d80bd16c6026c2288068813701440bc803f0016003c09c81e1043a06fc10c809b0359002e002800b21b6005a005c035017a067c0ce828d08a2002c034c1a3264e0812005c00903d600d40f8800f044a12e4034819d017a03f401f92cb12364d2c10a800b040901a600780e700d2070a073c005018a02ec00b80bf80a202fc3038030817f01440bc817703c501a60ce80fd0372472401a816700124d2c05e800f000a005c10a819f044a07ac09b83fd0972099c0348204806b06740468035000a005a01ac91913ae143c0cf875f02864d840374005a4e202fc0cf80ef006a00241ff842712864d540d08147269607c410d819d04ee1d7400281a5040902fe077800907fe102c3af80bd017e003c0ce81eb03e20894117855501ce081205fc0fd01de102c3af80bd001e00d401f89972696043c48d81d903e2085411280bf0409043e3af80ef081602f4004800f088e00dc278841110ee07ac0f88225223e0812077c035028603bc0cf875f0386143c9b040ef81de043a01ad2e7006903be15482a323f900d60ce803500120ffc21380ef0292003c43a8225017a07ac0d1820703e105263af81e881df00d432c80418ebe067a01ac1a303e20a3401a819d0082144c0778225001e09dc10d81b7040903be226819d085a086c0a4816c804708a40b0401d804603ba001c003003902a6054801c80a7014c00e406d80da074a03cc06d00f10246048801c80ab015400e40e181c200720eac1d5003908c6378801c845b0f6c00e40338066007209ec13d0039019e033801c8103020400e411f823e0072050c0a10039027e036809e81b7036c00e40cf80da033a08ac06d022906a60d4801c8223044400e40a381460072069c0d3003903ae03680ea843b4b4400e401580da005210cd2a9003905a60b4801c805f00bc00e402780da009a083c06d020d084e3c1801c84230a2c00e405980da0162107c20f0039082e8e1801c81f303e400e4209a3f600720fccfb1003907be9a7801c83db475400e41e3a65e00720f0c4eb0039075e50f801c83a3490400e41cda5a600720e5d061003906fe521801c837b408400e40ed80da03b20ddd25b003906b60368698834f2adc00e4197a39e0072086c10d0039038e03680e2831f3f6c00e407d80fa0072027c04f00390136026801c831b134400e40d580da0352018c06d006105f654b801c80f701ec00e417b96e600720b3c167003905ae0b5801c82df05bc00e4179899600720bac4c500390146028801c82e32e1c0308b9282db08a48c5879882cb188c00e41639f123d7c26c8f1a82bb057400e416184ba1e620aed3b715ae1bc20adc01d05f201343784157803a013c1058b72825f3c9478e812f1db9054617382f307ed016e036801d0426) (ReplayFast.packedGroup 6 0x128c067800d04c200040a581592696019403e818d05b2027c10a820502d202cc09280950c8e0cbc0a98d0b05260422033c047029649c2023c047001a1d7c01c805980c60192023c19f00b2031c093804680b301940068f5100d6019c0ba86a5242a069c02c844100c6022c7a58ec71e9e04d47a1800900de0d3432287991dd23d24757888504ce025440680f702f901ae24f819e80cf2d8c006803d02910166006805382963d32025c06d073d00e6003875e804f1c6438b871b04de001c72f8099012239940138e5c801b019402c8039013e09bc1128065001a072c0bc8159094e012c08f828303d60854033820500a60624051853526524d2a033c26f03990166006826f00b2067c069813680c70234023405994ca003602c800d002e052c0218f4280b30a340a580431e95003602c804300190166137822501560812006c44d001a023413784a702ea052c3538165008e00ec7a78f510012008c7a4871f004d011e0a580771dc1011602791af15ae0c64119404380ca00e6003808d00ed00de10883f6805b01041928a6a805746dc35580ad02fd001e0c5800381ae01940ac814b00ee000c34080071c36011c7bb8f150c9a09ac01586a71f06023c06c8b571ede3c044748127008620bc76886291e7500ae78a864d0d0200dc0008f7f01022c9a003c007000600dc228802b00024c247ad80ab1e2d00ae00184510d02001c0b281750d4e01a406f802b01b602ac38f80271e2500ae0ac81111eae3c3425c8795011e03640c98f55010e3bec4748043105e18a479940278c22026c3ca802d19f6365418f8040800f000c34080548007001c001802704de3dbc7b880a11e21009e1378027020a387a013c49f024e063c0ba807904de0004352815903de03e413080a71da63c5c7bf8f871e7a026c19783d3193e0c7c685400780060ff40a58f7b1ee6049c76a855b0072001c7c284990235001e24f8e2302b2012c019855f0d4e3e240ba806902ca3e0404d8f7b02b614cc00382f305ca05bc1088233027a161400e40079e32127c7118159009600cc2af86a71f1201bc75d81271daa05d4013817b009e06f40d4917b1e7e283c00380ed00563c12013c49f006605d40ad820d0d4e05640a580e9218a0164022804300560374013801c8073000c5328f728007000c03a8f8108a208b4031860f22b5000e0648447092e05640358063031e09bc7bc8e1f1efe07bc04d80011e2e1a6c78180671e7a098401c80a500060aec769913302520cbc6828203193e066c1938d1080733cf42aa8eb9007216ec0778f8680cf05641378e1f03de0ba403e806703323ae405480e480c715c40ba8f7b1f023e142aa86a71f1216ec78c869b1e0a01cc79f80631d76245c08e80f302ce04f2031c0fd1222018c02040739c46125c123875b00723aec0018ed5021a04a4459406b8192125c0a5806b1ef6155408d406b820a01f40c78659088e125c01b83fd02b207bc8bd8001017a01ac05086471eee25dc259855510ee223c0398749110e3e0c27891bd0a3a038205ec15903de0ba403e8f15017a3c24033819903a23aa40578ec081933d647ae826f1eb6028478640879eaa049c7644077810e3bbc03b80c881af002404380091dde07b4064cee31dd602ac76d408784de021a059c21107da06f2040c5e708160204023c441039a011a040c0650cb2179c20583fd011a3bac7c08f15001200f40358f771ede023c25c855504da3e0c5918659081600f42f383eb08ca02a475b8f6f015e3b42020c157046500f6040804102b2049c0ba8001007a1a9403e818f014e04140d440a780de019405386471e123c5478d8e350bce4a72053c4991d9e3cec78a8ed11f063adc19792cc807b0204020812700120004134803d00de01947678eb71eee3e0479d8f1503123b4201ec03d0081020602080810117056401e8e0501f1020602081270102117c7638f0b01d63cc4045806f1d5d022e0048f49006a04940c492b11e9e204c352886701163d42040c035024e00247a48ec71e1603ac798864700de0d34757886503123d4400dc6a51e9d00060008f2b00360024040401b8192052c2ee800102b2387c7bf845102063dc478b8f2b02ea03ec7bc80b31f0e023c7c2811901ae063c033807d0426006c08e80a681670004064814b0bba3dfc2288f171e5602cc22b8f5b01563e14040810300023dc470f81590192052c2ee80fb07d6019c054801b01cb02bc76940b380023dfc0648f171e561a940e68f8509b23d6a000c1131e2a043c06b80c90296177408181131e0e37d46fb8f1101f61144059860f045a3c340008f1903de019c1f4801b015202bc072411384920192087c1130192052c08785dc8207040c08cc0c90296177408c808d1e5504660878113811a3c1a087c24901423ca2082ce1b014237da081c0c902b203ec06b8065007a040c07c82491bed040e0648e1f02b23cac07d808101f305d40c7807d0351020604680d680db01b4040402d8f2a184401687c91bbd03d61358223039103be352821a80eb01d409b40eb9e623b1c1978f0a81d30b9c172827e81cf43140ae40e185d6041206fc16300c9012e23c804a81834abc06040db8136058201dc03b01d5031e0468064817b046403240b591e200d2059c09b11ed014e0bc8052800b001411540ab89b20192050cfe300c9000e0018004813f)))) (q (q (ReplayFast.packedGroup 6 0x4400084a10076002c4138041063e053200ec00d029e05d40088243000209bc0ad84a102961ed400e8231003e2b0403283cf004a084418b913900ae0fc401b817d03560e140038167016e139a012c7b5029e00ec010c00b029900760a781750022090c000826f02b61ed425085f70bfa013c17d82e7038a05ec018822103ea00940108007004e079c00e40278f6a053c0088001094200ec005824304de052c15f80b900ee03740c382728043053c0fc82fb094205640ba813b013a007633380d4803309bc02282308017053c0058058802b02d477c400b829e1ed400880070296002c08085dd001a05d400a8019000e00d4004814b094209bc0cb9215088219a406a811504ea1c7c7a58f4300463d3a005c14f0f6a05d40088021002a001c12181590296002c1c9801d037a078405a804115823be2010c00902961ed4013804c803b1ed40a78011002a002c1c980070486052c0ab8001016a19bc0fb8ef8801700340a7814b02ea1ed400880150032001c0058465016e0024023805a801700340ba801500320024023800702b2052c108838d070e0fa400e81b30042065406680830a0a00b417d86cf009a2c34005402d801a00240ac8175000212848538114804300340ba814b02b2001c00e816b016e06bc0f78213009e055c0bd805513ee018200ec00d0012083c0dc81bd01fa1c7472e80b7174d00660b3806d0151005600680070012090c0a58175115a1e4425080e30cde19a45848115041646bc5db4011829e1ed4008806f003a006400a838b00bd00660ac817500420fa402e4015803a1ed40a7806f002a03f401c8141032a1754003814b005a006201cc01d0f6a053c0ba821100de001c0a583f114660c8c00cc039003208e200ec01500de053c00380110f6a119400e403b82ea00ea00ac14f00b200440a787b5000e0054024801d80be008400e814c8093003400a814f000e0024008814b02ea1ed405480b70092011c1ca81c10202016e07f86d48093003400a814f015200240ac81750f6a01240a6805b00d2017426d807502020214061854e8093053c0a58007002a0044004815902ea1ed400e805b00d20174250818f064e1cb418e825f0f5e1b5c30190d90d2e05ea00ec14f0296019c00e803981363d2a00ac00d029e001c0088159029605d43da8211002a01241f4838b06ea00e405b805d04021c5c10981ef009e0be40ab81f902f627dc0d9805500c304d408b405d80121c640304049801a005400887b5029e05d4108800702960fc402f8a2d0646059c0108033816e0802010c00902ea016c2508260802b00340a7800702963d1c0a7800902ea06c43da821100220e241f8832302fa017c5198007029600542dd8f39217a1d6c04d883f0d2e01a200ac00d029e00240ba81b100f600840da87b5042200441c483f1064604e4009801505d2017c5198007006a052c019854d03fa076c11c809b00ba42ac3ad8b9880671ed40a781750422281c0a5853309d21b2c36c81db0472136c9ae803321b219ac024406183de01a202fc00d1265013600686c50d9e1e1a023d255011205f2008c14f00b200440a78007006a002402681750f6a011c0c780691a6a34743e3805e808f053c0038035001201340ac81750f6a011c0388d170e3201a48c9829b03de09441938ca4808f0024026814f02b205d43da80610f861f1c68c8d1d0e2e01a402d806709b607bc194804680c3053c0038035001201343da805f2326346c3e4829b1a76019c655405f9a7e34743e4829b1a7a33f46564011829e002402681750f6a084402f83e906460c7c1908061002201ac8c9812080d732ac02e8b8c802300340a780070012052c0ba87b509160044250805a80c300340a78007001201340a581750f6a34d4030806904de0042030cd33232634d202fc00d029e05d40038009009a05640a587b51c0a3d1c7a481ef0b7601a469a404d829e05640a581750f26017c030806b00de001c039804d0416080403b83e900f3053c003800902b2052c7028f4903de1e547a74077801a3d1c76381291e6101360068211009a013c7028f47037a066496b831f06423cc404180d10d6901ce006814f00be01bc003800900d605640a58175036201ec107804d1c0a3d1c7a481990b76060c798406f80b2053a035c14f00d60162036c07b003e03c2035c00d00be053c0a587b50012001c035820b02ce007c07887911e921e541378f4e80d70034004814f02ea1ed40358791115a1284334811480d7003402f83e9070e053c003803500c2052c3da8041166607dc9ae8ca90f7a3292030c05f085e053c0ba87b5064600dc10883f102b21c5c0de804f041607e40d885d50d8e1bfc93d405f80c2017a033c327008101863da80611a2e1ef43dc8d19114e346a030c7bb0f821efc6998cfd1a61017e02f806100ce1f04652805d1715019e0308b8900ba3282030c0611a2e1ef42a38d1880c31f043df85471a61017e02f87c10f76011c3da8061065203fc69940618f7e1f04698405f9942018468a404780ca011c02e829b02e1011e5c2805f194500ee02d817500761ea408386970b5205f201cc16703be00e201ec00d03e100e60dd816708fe01ea006c00d24e20164006c00d0072011c0a5803d1e99011e0a78065008e052c5d08047029600343568047001a052c10d80470a16019c8fc818d10ae) (ReplayFast.packedGroup 4 0x40058011000e052c7a88e0500260026006813902d605d402881e1026e1a9c0ac814b0012115c116802f0d4a085c4fb852922f61cbc836802b23b2031405d80be802700440a5800b000e3d0c0098001000e052c7a88f4b0f32006a009c001001a002c00880070012052c7a48f4309660ffc7a38f510d4e014c24d8555110a164c7854011801a00040058009079a0674002800f043e089c0f8809f03d6089414682930022067c00980170f3204b4444864b002a1134011816d0c921b9c1878180802b155427a80970125004e22a81cc8023003404f81f108a206140578877042a220c0b38799039d001635681c3001a07c413b875f033e086c16c815903de0014349801108aa078a008c00d040a00240f581f10aaa067400b83ff0966069439781c6800b003400481f104ee086c0f5809f031a04dc0be801702a6059c1ff84b3000a01fc10a400b80ca018c48c40018022053c00080590296001c00a40018022090c0a781750f6a004c0378001094209bc01d8045003205ec0f0815701ce07dc01f83cf004200340a7817500f6002c0a58007041606c401940138022090c0a7800b02ea1ed400084a104de17f401d801f003a004c0f9817b00f608c4074802502a226240d8820b00950096032800b0022053c02c829700f2042a00fc7b5029e)) (q (ReplayFast.packedGroup 2 0x3e0038f4e801b001c7a54001800e00047a840078296001601480cb000e0014007803d051a027c0f5819f044a081488f8190800f001c002800f033a0a34112800d040a03d405580b10345003600281c305b2067410281d9048a4d2c0d1877b0181001693886ad00fa06340e1815905b202cc0024007818e) (q (ReplayFast.packedGroup 1 0x34009800f0156001a001c0c70016031c0e580050003000c00040058012001200ac0430009000e001800480271a940024007800e3c2a008c0071e85) (ReplayFast.packedGroup 0 0x180c70001000e00a80030022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34561 : (runProg 6 (evenMask 217) (s34561,get4 s34561 0) p34561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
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
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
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
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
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
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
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
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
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
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h6 h8 h68 h70 h85 h88 h108 h112 h116 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34561 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R Z7321 u85 85),(R u1 Z3 1)⟩,⟨Z936,Z4284,Z936,Z936⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5128,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2587,(R (R Z6060 u6 6) u70 70),Z2587,Z2587⟩⟩,⟨⟨Z352,Z3641,(R Z7643 u88 88),Z352⟩,⟨(R (R Z1197 u85 85) u88 88),Z4432,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z1896 101),Z5275,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2806,Z6710,Z2806,Z2806⟩⟩,⟨⟨(R u108 Z610 108),Z3861,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1394,Z4570,Z1394,Z1394⟩,⟨(R u108 Z2144 108),Z5417,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2977 121),(R (R (R Z6955 u6 6) u70 70) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z772,Z4144,Z772,Z772⟩,⟨Z1536,Z4910,Z1536,Z1536⟩,⟨Z2353,(R Z5692 u112 112),Z2353,Z2353⟩,⟨Z3202,(R (R (R Z7032 u6 6) u70 70) u116 116),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3488,(R Z7418 u85 85),(R u65 Z26 65)⟩,⟨(R u4 Z999 4),Z4320,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1761,Z5152,Z1761,Z1761⟩,⟨(R Z2644 u116 116),(R (R Z6094 u6 6) u70 70),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3703,(R Z7677 u88 88),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4468,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1934 101),Z5316,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u120 Z2887 120),(R (R Z6900 u6 6) u70 70),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z674,Z3885,Z674,Z674⟩,⟨(R u91 Z1426 91),Z4612,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2193 u44 44),(R Z5466 u112 112),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z3073 u44 44),(R (R (R Z6973 u6 6) u70 70) u88 88),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u8 Z791 8),Z4184,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1552,Z5061,Z1552,Z1552⟩,⟨Z2391,Z5760,Z2391,Z2391⟩,⟨Z3245,Z7085,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3550,Z7450,(R u65 Z70 65)⟩,⟨Z1067,Z4360,Z1067,Z1067⟩,⟨Z1818,(R Z5177 u112 112),Z1818,Z1818⟩,⟨(R Z2673 u56 56),(R Z6354 u88 88),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z499,Z3758,(R Z7765 u116 116),Z499⟩,⟨Z1351,Z4506,Z1351,Z1351⟩,⟨(R u101 Z1986 101),(R Z5356 u112 112),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2926 57),(R (R (R Z6919 u6 6) u70 70) u85 85),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z709,Z4076,Z709,Z709⟩,⟨Z1496,Z4648,Z1496,Z1496⟩,⟨(R u108 Z2263 108),(R Z5525 u112 112),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3137 121),(R (R Z6991 u6 6) u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z829 u72 72) u112 112),Z4216,(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨(R u91 Z1590 91),Z5082,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2445,Z5805,Z2445,Z2445⟩,⟨Z3274,Z7182,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3596,(R Z7518 u116 116),(R u8 (R u4 Z160 4) 8)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),(R Z4394 u112 112),(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u37 Z1876 37),Z5206,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2776 u56 56),Z6562,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3813,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1377 27),Z4536,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2086,(R Z5383 u112 112),Z2086,Z2086⟩,⟨(R u121 Z2945 121),(R (R Z6936 u6 6) u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z746,Z4112,Z746,Z746⟩,⟨Z1513,Z4688,Z1513,Z1513⟩,⟨(R u101 Z2310 101),Z5669,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3180,(R (R Z7010 u6 6) u70 70),Z3180,Z3180⟩⟩,⟨⟨Z918,Z4253,Z918,Z918⟩,⟨Z1631,Z5100,Z1631,Z1631⟩,⟨Z2541,Z5872,Z2541,Z2541⟩,⟨Z3317,Z7238,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3439,(R Z7340 u88 88),(R u1 Z10 1)⟩,⟨(R u91 Z964 91),Z4292,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5133,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2591 u116 116),(R (R Z6068 u6 6) u70 70),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R u8 Z361 8),Z3647,(R Z7650 u88 88),(R u8 Z361 8)⟩,⟨Z1202,Z4440,Z1202,Z1202⟩,⟨(R u101 Z1901 101),Z5283,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2830 u56 56),(R (R Z6887 u6 6) u70 70),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z639,Z3866,Z639,Z639⟩,⟨(R u27 Z1398 27),Z4582,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2150,Z5441,Z2150,Z2150⟩,⟨(R u121 Z2981 121),(R (R (R Z6960 u6 6) u70 70) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z776,Z4152,Z776,Z776⟩,⟨Z1540,Z4955,Z1540,Z1540⟩,⟨(R Z2376 u112 112),Z5706,(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3206,(R (R Z7036 u6 6) u70 70),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3510,(R Z7426 u88 88),(R u65 Z30 65)⟩,⟨(R u4 Z1008 4),Z4328,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1773,(R Z5158 u112 112),Z1773,Z1773⟩,⟨Z2650,Z6180,Z2650,Z2650⟩⟩,⟨⟨Z472,Z3718,Z7691,Z472⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4476,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z1957 u70 70),Z5324,(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨(R u120 (R Z2906 u116 116) 120),(R (R (R Z6904 u6 6) u70 70) u85 85),(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨Z681,Z4052,Z681,Z681⟩,⟨(R u91 Z1430 91),Z4620,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2198 108),(R Z5481 u112 112),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R Z3077 u44 44),(R (R (R (R Z6978 u6 6) u70 70) u88 88) u116 116),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u8 Z795 8),Z4192,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u27 Z1559 27),(R Z5066 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2424,(R Z5772 u112 112),Z2424,Z2424⟩,⟨Z3257,(R Z7112 u88 88),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3568,Z7478,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1099,Z4368,Z1099,Z1099⟩,⟨Z1824,Z5182,Z1824,Z1824⟩,⟨(R u37 Z2712 37),Z6394,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z506,Z3763,Z7803,Z506⟩,⟨Z1355,Z4513,Z1355,Z1355⟩,⟨(R u101 Z1996 101),Z5363,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2932 121),(R (R Z6923 u6 6) u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z718 u70 70),Z4084,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1501,(R Z4656 u112 112),Z1501,Z1501⟩,⟨(R (R u108 Z2270 108) u112 112),Z5557,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R u121 Z3144 121),(R (R Z6996 u6 6) u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z878 u85 85),(R Z4226 u112 112),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1597 91),Z5087,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2457 u44 44),Z5826,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3283,Z7192,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3604,(R Z7553 u116 116),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1151,Z4404,Z1151,Z1151⟩,⟨(R u37 Z1881 37),Z5219,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u120 Z2781 120),Z6572,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u91 Z557 91),Z3820,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),Z4548,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2102 121),Z5395,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2949 57),(R (R Z6941 u6 6) u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z754,Z4120,Z754,Z754⟩,⟨Z1517,Z4700,Z1517,Z1517⟩,⟨(R u101 Z2317 101),Z5674,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3187,(R (R Z7014 u6 6) u70 70),Z3187,Z3187⟩⟩,⟨⟨Z923,Z4260,Z923,Z923⟩,⟨Z1644,Z5106,Z1644,Z1644⟩,⟨Z2554,(R (R Z6036 u6 6) u70 70),Z2554,Z2554⟩,⟨Z3326,(R Z7253 u116 116),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3446,Z7372,(R u1 Z18 1)⟩,⟨(R u91 Z973 91),Z4304,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1734,Z5139,Z1734,Z1734⟩,⟨Z2600,(R (R Z6072 u6 6) u70 70),Z2600,Z2600⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3665,(R (R Z7656 u88 88) u116 116),(R u8 (R u4 Z372 4) 8)⟩,⟨(R u8 Z1207 8),Z4448,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 Z1906 37),Z5301,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u120 Z2837 120),(R (R Z6891 u6 6) u70 70),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z647,Z3875,Z647,Z647⟩,⟨(R u27 Z1402 27),Z4590,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2157 108),Z5451,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z6965 u6 6) u70 70) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z783,(R Z4164 u112 112),Z783,Z783⟩,⟨Z1544,Z4980,Z1544,Z1544⟩,⟨Z2380,(R Z5736 u112 112),Z2380,Z2380⟩,⟨Z3210,Z7047,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,(R Z7431 u88 88),(R u65 Z34 65)⟩,⟨(R (R (R Z1038 u68 68) u88 88) u116 116),Z4340,(R (R (R Z1038 u68 68) u88 88) u116 116),(R (R (R Z1038 u68 68) u88 88) u116 116)⟩,⟨Z1799,Z5163,Z1799,Z1799⟩,⟨Z2657,Z6222,Z2657,Z2657⟩⟩,⟨⟨Z481,Z3724,(R Z7737 u116 116),Z481⟩,⟨Z1328,Z4484,Z1328,Z1328⟩,⟨(R u37 Z1961 37),(R Z5333 u112 112),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 (R (R Z2910 u88 88) u116 116) 120),(R (R Z6908 u6 6) u70 70),(R u120 (R (R Z2910 u88 88) u116 116) 120),(R u120 (R (R Z2910 u88 88) u116 116) 120)⟩⟩,⟨⟨Z690,Z4060,Z690,Z690⟩,⟨Z1461,Z4628,Z1461,Z1461⟩,⟨Z2207,(R Z5491 u112 112),Z2207,Z2207⟩,⟨(R Z3100 u116 116),(R (R Z6982 u6 6) u70 70),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z806,Z4200,Z806,Z806⟩,⟨(R u27 Z1566 27),Z5072,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2431 u112 112),Z5778,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3262,Z7134,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,(R Z7491 u85 85),(R u65 Z127 65)⟩,⟨Z1106,Z4378,Z1106,Z1106⟩,⟨(R u4 Z1834 4),Z5191,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u101 Z2732 101),(R Z6446 u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z510,Z3783,(R Z7838 u116 116),Z510⟩,⟨(R u27 Z1363 27),Z4520,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2000 101),Z5372,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2936 121),(R (R (R Z6928 u6 6) u70 70) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z723 u70 70),Z4092,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1505,(R Z4668 u112 112),Z1505,Z1505⟩,⟨(R (R u108 Z2275 108) u112 112),Z5588,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3158,(R (R Z7000 u6 6) u70 70),Z3158,Z3158⟩⟩,⟨⟨Z898,Z4236,Z898,Z898⟩,⟨Z1620,Z5091,Z1620,Z1620⟩,⟨Z2488,(R Z5841 u112 112),Z2488,Z2488⟩,⟨(R u120 Z3295 120),Z7204,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨Z300,Z3616,(R (R Z7573 u85 85) u88 88),Z300⟩,⟨Z1164,Z4416,Z1164,Z1164⟩,⟨(R u37 Z1888 37),Z5248,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u120 Z2791 120),Z6606,(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R u4 Z576 4),Z3830,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R u91 Z1385 91),Z4556,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2117,(R Z5402 u112 112),Z2117,Z2117⟩,⟨(R u57 Z2953 57),(R (R Z6945 u6 6) u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z759,Z4128,Z759,Z759⟩,⟨Z1524,Z4708,Z1524,Z1524⟩,⟨Z2329,Z5679,Z2329,Z2329⟩,⟨Z3194,(R (R Z7024 u6 6) u70 70),Z3194,Z3194⟩⟩,⟨⟨Z927,Z4268,Z927,Z927⟩,⟨(R Z1654 u88 88),Z5112,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2565,(R (R Z6044 u6 6) u70 70),Z2565,Z2565⟩,⟨Z3335,(R Z7279 u116 116),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,Z7406,(R u65 Z22 65)⟩,⟨(R u91 Z982 91),Z4312,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1752,Z5147,Z1752,Z1752⟩,⟨Z2633,(R (R (R Z6086 u6 6) u70 70) u116 116),Z2633,Z2633⟩⟩,⟨⟨(R u1 Z417 1),Z3689,(R (R Z7663 u88 88) u116 116),(R u1 Z417 1)⟩,⟨(R u8 Z1215 8),Z4460,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z1911 37),Z5312,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2847,(R (R Z6896 u6 6) u70 70),Z2847,Z2847⟩⟩,⟨⟨Z669,Z3880,Z669,Z669⟩,⟨(R u91 Z1422 91),Z4600,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2161,Z5461,Z2161,Z2161⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z6969 u6 6) u70 70) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z787,Z4172,Z787,Z787⟩,⟨Z1548,(R Z5040 u112 112),Z1548,Z1548⟩,⟨Z2385,Z5751,Z2385,Z2385⟩,⟨Z3233,(R Z7069 u85 85),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3538,Z7439,(R u1 Z43 1)⟩,⟨Z1044,Z4348,Z1044,Z1044⟩,⟨Z1812,(R Z5172 u112 112),Z1812,Z1812⟩,⟨Z2667,Z6276,Z2667,Z2667⟩⟩,⟨⟨Z491,Z3749,(R Z7755 u116 116),Z491⟩,⟨Z1344,Z4492,Z1344,Z1344⟩,⟨(R u37 Z1972 37),Z5342,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2917 57),(R (R Z6914 u6 6) u70 70),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z701,Z4068,Z701,Z701⟩,⟨Z1473,Z4640,Z1473,Z1473⟩,⟨(R u108 Z2253 108),Z5496,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3117 57),(R (R Z6987 u6 6) u70 70),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R Z825 u72 72) u112 112),Z4208,(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨(R u91 Z1580 91),Z5078,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2437,Z5788,Z2437,Z2437⟩,⟨Z3267,Z7173,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3589,(R Z7504 u88 88),(R u4 Z149 4)⟩,⟨Z1139,Z4386,Z1139,Z1139⟩,⟨(R u108 Z1855 108),Z5198,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2753,Z6516,Z2753,Z2753⟩⟩,⟨⟨(R u27 Z522 27),Z3792,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1371 27),(R Z4528 u112 112),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u120 Z2043 120),Z5377,(R u120 Z2043 120),(R u120 Z2043 120)⟩,⟨(R u121 Z2940 121),(R (R Z6932 u6 6) u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z731,Z4100,Z731,Z731⟩,⟨Z1509,Z4676,Z1509,Z1509⟩,⟨(R u37 Z2285 37),Z5616,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3173,(R (R (R Z7005 u6 6) u70 70) u116 116),Z3173,Z3173⟩⟩,⟨⟨Z910,Z4248,Z910,Z910⟩,⟨Z1627,(R Z5095 u112 112),Z1627,Z1627⟩,⟨(R u121 Z2525 121),(R Z5852 u112 112),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3303,(R Z7216 u85 85),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3633,(R Z7618 u85 85),(R Z347 u72 72)⟩,⟨Z1193,Z4424,Z1193,Z1193⟩,⟨(R u101 Z1892 101),Z5255,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2795 120),Z6680,(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨(R u108 Z598 108),Z3854,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1390 91),(R Z4564 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2135,Z5409,Z2135,Z2135⟩,⟨(R u121 Z2973 121),(R (R Z6949 u6 6) u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z765,Z4136,Z765,Z765⟩,⟨Z1530,Z4728,Z1530,Z1530⟩,⟨Z2342,(R Z5687 u112 112),Z2342,Z2342⟩,⟨Z3198,(R (R Z7028 u6 6) u70 70),Z3198,Z3198⟩⟩,⟨⟨Z932,Z4276,Z932,Z932⟩,⟨(R Z1658 u88 88),Z5116,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2577,(R (R (R Z6053 u6 6) u70 70) u88 88),Z2577,Z2577⟩,⟨Z3351,(R Z7295 u88 88),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3432,(R Z7334 u88 88),(R u1 Z4 1)⟩,⟨(R u27 Z941 27),(R Z4286 u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5129,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2588 u116 116),(R (R Z6062 u6 6) u70 70),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3642,(R Z7644 u88 88),(R u8 (R u4 Z358 4) 8)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4434,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z1897 101),Z5276,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2824,(R (R Z6884 u6 6) u70 70),Z2824,Z2824⟩⟩,⟨⟨(R Z612 u68 68),Z3862,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u27 Z1395 27),Z4572,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2145 108),(R Z5424 u112 112),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2978 121),(R (R Z6956 u6 6) u70 70),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z773,Z4146,Z773,Z773⟩,⟨Z1537,Z4916,Z1537,Z1537⟩,⟨Z2354,Z5696,Z2354,Z2354⟩,⟨Z3203,(R (R (R Z7033 u6 6) u70 70) u116 116),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3495,(R Z7423 u88 88),(R u65 Z27 65)⟩,⟨(R u4 Z1001 4),Z4322,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1762,Z5154,Z1762,Z1762⟩,⟨(R Z2645 u116 116),(R (R Z6096 u6 6) u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z455,Z3708,(R (R Z7682 u88 88) u116 116),Z455⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4470,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1936 101),Z5317,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u120 Z2888 120),(R (R Z6901 u6 6) u70 70),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z675,Z3886,Z675,Z675⟩,⟨(R u91 Z1427 91),Z4614,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2194 u44 44),Z5472,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3074,(R (R (R Z6974 u6 6) u70 70) u88 88),Z3074,Z3074⟩⟩,⟨⟨(R u8 Z792 8),Z4186,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1553,Z5063,Z1553,Z1553⟩,⟨Z2392,Z5766,Z2392,Z2392⟩,⟨Z3247,(R Z7091 u116 116),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3563,Z7451,(R u65 Z71 65)⟩,⟨Z1095,Z4362,Z1095,Z1095⟩,⟨Z1819,Z5178,Z1819,Z1819⟩,⟨Z2700,Z6362,Z2700,Z2700⟩⟩,⟨⟨Z501,Z3759,Z7771,Z501⟩,⟨Z1352,Z4508,Z1352,Z1352⟩,⟨(R u101 Z1987 101),Z5360,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u57 Z2929 57),(R (R (R Z6920 u6 6) u70 70) u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z710,Z4078,Z710,Z710⟩,⟨(R Z1498 u85 85),(R Z4650 u112 112),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2264 108),Z5530,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3138 121),(R (R Z6992 u6 6) u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u1 Z836 1),Z4220,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1591 91),Z5083,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2449,Z5814,Z2449,Z2449⟩,⟨Z3276,Z7183,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3598,Z7525,(R u4 Z161 4)⟩,⟨(R (R Z1146 u70 70) u85 85),(R Z4396 u112 112),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 Z1878 37),Z5212,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2777 u56 56),Z6564,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3814,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1378 91),Z4542,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2093 121),Z5388,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2946,(R (R Z6937 u6 6) u70 70),Z2946,Z2946⟩⟩,⟨⟨Z747,Z4114,Z747,Z747⟩,⟨Z1514,Z4690,Z1514,Z1514⟩,⟨(R u101 Z2311 101),Z5670,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3181,(R (R Z7011 u6 6) u70 70),Z3181,Z3181⟩⟩,⟨⟨Z920,Z4254,Z920,Z920⟩,⟨Z1635,Z5101,Z1635,Z1635⟩,⟨Z2544,(R (R Z6030 u6 6) u70 70),Z2544,Z2544⟩,⟨Z3321,Z7242,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3441,Z7347,(R u1 Z15 1)⟩,⟨(R u91 Z967 91),Z4294,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1712,Z5135,Z1712,Z1712⟩,⟨Z2592,(R (R Z6069 u6 6) u70 70),Z2592,Z2592⟩⟩,⟨⟨(R u8 Z363 8),Z3649,(R Z7651 u88 88),(R u8 Z363 8)⟩,⟨Z1203,(R Z4442 u112 112),Z1203,Z1203⟩,⟨(R u101 Z1902 101),Z5290,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2833 120),(R (R (R Z6888 u6 6) u70 70) u85 85),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z640,Z3868,Z640,Z640⟩,⟨(R u27 Z1399 27),Z4584,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2154 108),Z5443,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2982 121),(R (R (R Z6961 u6 6) u70 70) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z777,Z4156,Z777,Z777⟩,⟨Z1541,(R Z4959 u112 112),Z1541,Z1541⟩,⟨(R Z2377 u112 112),Z5707,(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3207,Z7037,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3512,(R Z7428 u88 88),(R u65 Z31 65)⟩,⟨Z1011,Z4332,Z1011,Z1011⟩,⟨Z1787,Z5159,Z1787,Z1787⟩,⟨Z2651,(R Z6182 u85 85),Z2651,Z2651⟩⟩,⟨⟨Z475,Z3719,(R Z7693 u116 116),Z475⟩,⟨Z1307,Z4478,Z1307,Z1307⟩,⟨Z1958,Z5325,Z1958,Z1958⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),(R (R (R Z6905 u6 6) u70 70) u88 88),(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩⟩,⟨⟨Z683,Z4054,Z683,Z683⟩,⟨Z1446,(R Z4622 u112 112),Z1446,Z1446⟩,⟨(R u108 Z2201 108),Z5485,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u108 Z3090 108),(R (R (R Z6979 u6 6) u70 70) u88 88),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z796,Z4194,Z796,Z796⟩,⟨(R u27 Z1560 27),Z5067,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2427,(R Z5773 u112 112),Z2427,Z2427⟩,⟨Z3258,(R Z7113 u88 88),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3569,(R Z7483 u116 116),(R u1 Z101 1)⟩,⟨Z1100,Z4370,Z1100,Z1100⟩,⟨(R u4 Z1825 4),Z5184,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u37 Z2714 37),(R Z6432 u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z507,Z3776,Z7810,Z507⟩,⟨Z1356,Z4514,Z1356,Z1356⟩,⟨(R u101 Z1997 101),(R Z5366 u112 112),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2933 121),(R (R Z6924 u6 6) u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z719 u70 70),Z4086,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1502,(R Z4662 u112 112),Z1502,Z1502⟩,⟨(R (R u108 Z2271 108) u112 112),Z5564,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R u121 Z3149 121),(R (R (R Z6997 u6 6) u70 70) u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z883,(R Z4228 u112 112),Z883,Z883⟩,⟨(R u91 Z1598 91),Z5088,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2458 u44 44),Z5829,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3291,Z7196,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3613,(R Z7557 u116 116),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1152,Z4410,Z1152,Z1152⟩,⟨(R u37 Z1882 37),Z5220,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u120 Z2783 120),Z6584,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u91 Z558 91),Z3823,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1382 91),Z4550,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u121 Z2106 121),(R Z5397 u112 112),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2950 57),(R (R (R Z6942 u6 6) u70 70) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z755,Z4122,Z755,Z755⟩,⟨Z1518,Z4702,Z1518,Z1518⟩,⟨(R u101 Z2320 101),Z5675,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3188,(R (R Z7015 u6 6) u70 70),Z3188,Z3188⟩⟩,⟨⟨Z924,Z4262,Z924,Z924⟩,⟨Z1648,Z5107,Z1648,Z1648⟩,⟨Z2557,(R (R Z6038 u6 6) u70 70),Z2557,Z2557⟩,⟨Z3327,Z7254,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3447,(R Z7398 u85 85),(R u65 Z19 65)⟩,⟨(R u91 Z977 91),Z4306,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1735,(R Z5141 u112 112),Z1735,Z1735⟩,⟨Z2616,(R (R Z6078 u6 6) u70 70),Z2616,Z2616⟩⟩,⟨⟨(R u8 Z373 8),Z3666,(R Z7657 u88 88),(R u8 Z373 8)⟩,⟨(R u8 Z1209 8),Z4450,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z1907 37),Z5305,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u120 Z2839 120),(R (R Z6892 u6 6) u70 70),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z665,Z3876,Z665,Z665⟩,⟨(R u27 Z1403 27),(R Z4594 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2158 108),Z5452,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z6966 u6 6) u70 70) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z784,Z4166,Z784,Z784⟩,⟨Z1545,Z5002,Z1545,Z1545⟩,⟨(R Z2381 u112 112),(R Z5737 u112 112),(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3211,(R Z7056 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3524,(R Z7432 u88 88),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R (R Z1040 u68 68) u88 88) u116 116),(R Z4342 u112 112),(R (R (R Z1040 u68 68) u88 88) u116 116),(R (R (R Z1040 u68 68) u88 88) u116 116)⟩,⟨Z1800,Z5164,Z1800,Z1800⟩,⟨Z2661,Z6224,Z2661,Z2661⟩⟩,⟨⟨Z484,Z3742,(R Z7744 u116 116),Z484⟩,⟨Z1329,(R Z4486 u112 112),Z1329,Z1329⟩,⟨(R u37 Z1969 37),Z5337,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 (R (R Z2911 u88 88) u116 116) 120),(R (R Z6909 u6 6) u70 70),(R u120 (R (R Z2911 u88 88) u116 116) 120),(R u120 (R (R Z2911 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z697 u6 6),Z4062,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1468,Z4630,Z1468,Z1468⟩,⟨Z2222,(R Z5492 u112 112),Z2222,Z2222⟩,⟨Z3105,(R (R Z6983 u6 6) u70 70),Z3105,Z3105⟩⟩,⟨⟨Z809,Z4202,Z809,Z809⟩,⟨(R u27 Z1570 27),Z5073,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2432 u112 112),Z5780,(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3263,Z7158,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,(R Z7493 u85 85),(R u65 Z129 65)⟩,⟨Z1108,Z4380,Z1108,Z1108⟩,⟨(R u4 Z1837 4),Z5192,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u101 Z2734 101),(R Z6456 u88 88),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z511,Z3784,(R Z7844 u116 116),Z511⟩,⟨(R u27 Z1365 27),Z4522,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2011,Z5373,Z2011,Z2011⟩,⟨(R u121 Z2937 121),(R (R Z6929 u6 6) u70 70),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z724,(R Z4094 u112 112),Z724,Z724⟩,⟨Z1506,(R Z4670 u112 112),Z1506,Z1506⟩,⟨Z2276,Z5596,Z2276,Z2276⟩,⟨Z3161,(R (R Z7001 u6 6) u70 70),Z3161,Z3161⟩⟩,⟨⟨Z901,Z4242,Z901,Z901⟩,⟨Z1621,Z5092,Z1621,Z1621⟩,⟨(R u57 Z2490 57),(R Z5846 u112 112),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3297,Z7205,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3619,(R (R (R Z7574 u85 85) u88 88) u116 116),(R u8 Z308 8)⟩,⟨Z1169,Z4418,Z1169,Z1169⟩,⟨(R u101 Z1889 101),Z5249,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2792 120),Z6618,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R Z588 u44 44),Z3833,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1387 91),Z4558,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2122,Z5403,Z2122,Z2122⟩,⟨(R u57 Z2954 57),(R (R (R Z6946 u6 6) u70 70) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z760,Z4130,Z760,Z760⟩,⟨Z1527,Z4722,Z1527,Z1527⟩,⟨Z2332,(R Z5680 u112 112),Z2332,Z2332⟩,⟨Z3195,(R (R Z7025 u6 6) u70 70),Z3195,Z3195⟩⟩,⟨⟨Z929,Z4270,Z929,Z929⟩,⟨Z1655,Z5113,Z1655,Z1655⟩,⟨Z2566,(R (R Z6046 u6 6) u70 70),Z2566,Z2566⟩,⟨Z3337,(R Z7283 u116 116),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R Z7407 u116 116),(R u65 Z23 65)⟩,⟨Z985,Z4314,Z985,Z985⟩,⟨Z1755,Z5148,Z1755,Z1755⟩,⟨Z2639,(R (R (R Z6088 u6 6) u70 70) u116 116),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z434 65),Z3690,(R Z7673 u88 88),(R u65 Z434 65)⟩,⟨(R u8 Z1218 8),Z4462,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z1913 37),Z5313,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2850,(R (R (R Z6897 u6 6) u70 70) u116 116),Z2850,Z2850⟩⟩,⟨⟨Z670,Z3881,Z670,Z670⟩,⟨(R u91 Z1423 91),Z4602,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2168,Z5462,Z2168,Z2168⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z6970 u6 6) u70 70) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4178,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1549,Z5057,Z1549,Z1549⟩,⟨Z2387,Z5752,Z2387,Z2387⟩,⟨Z3234,Z7071,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3539,Z7444,(R u1 Z44 1)⟩,⟨Z1063,Z4350,Z1063,Z1063⟩,⟨Z1813,(R Z5173 u112 112),Z1813,Z1813⟩,⟨(R Z2668 u56 56),Z6328,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z492,Z3750,Z7756,Z492⟩,⟨Z1347,Z4496,Z1347,Z1347⟩,⟨(R u37 Z1973 37),Z5351,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2918 57),(R (R Z6915 u6 6) u70 70),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z703,Z4070,Z703,Z703⟩,⟨Z1483,Z4642,Z1483,Z1483⟩,⟨(R u108 Z2257 108),Z5506,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3118 57),(R (R (R Z6988 u6 6) u70 70) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z826 u112 112),Z4210,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u91 Z1584 91),Z5079,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2438,(R Z5796 u112 112),Z2438,Z2438⟩,⟨Z3268,(R Z7176 u88 88),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z153 4) 8),Z3591,(R Z7506 u88 88),(R u8 (R u4 Z153 4) 8)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z4388,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R (R Z1867 u68 68) u116 116),Z5199,(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨Z2771,Z6536,Z2771,Z2771⟩⟩,⟨⟨(R u27 Z531 27),Z3799,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1372 27),Z4530,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u120 Z2049 120),Z5379,(R u120 Z2049 120),(R u120 Z2049 120)⟩,⟨(R u121 Z2941 121),(R (R (R Z6933 u6 6) u70 70) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z737,Z4102,Z737,Z737⟩,⟨Z1510,Z4682,Z1510,Z1510⟩,⟨(R u37 Z2291 37),Z5653,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3174,(R (R Z7006 u6 6) u70 70),Z3174,Z3174⟩⟩,⟨⟨Z911,Z4249,Z911,Z911⟩,⟨Z1628,Z5096,Z1628,Z1628⟩,⟨(R u121 Z2529 121),Z5854,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u120 Z3305 120),(R Z7221 u85 85),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3635,(R (R Z7629 u85 85) u116 116),(R Z348 u72 72)⟩,⟨Z1194,Z4426,Z1194,Z1194⟩,⟨(R u101 Z1893 101),Z5256,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2796,Z6684,Z2796,Z2796⟩⟩,⟨⟨Z603,Z3858,Z603,Z603⟩,⟨(R u91 Z1391 91),Z4566,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2138 u44 44),Z5411,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2974 121),(R (R Z6950 u6 6) u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z768,Z4138,Z768,Z768⟩,⟨Z1533,Z4730,Z1533,Z1533⟩,⟨Z2345,(R Z5688 u112 112),Z2345,Z2345⟩,⟨Z3199,(R (R Z7029 u6 6) u70 70),Z3199,Z3199⟩⟩,⟨⟨Z933,Z4278,Z933,Z933⟩,⟨Z1659,Z5124,Z1659,Z1659⟩,⟨Z2584,(R (R (R Z6054 u6 6) u70 70) u88 88),Z2584,Z2584⟩,⟨Z3359,Z7296,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,(R Z7337 u88 88),(R u1 Z5 1)⟩,⟨(R u27 Z945 27),(R Z4288 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5131 u112 112),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2589 u116 116),(R (R Z6064 u6 6) u70 70),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3644,(R (R Z7648 u88 88) u116 116),(R u8 (R u4 Z359 4) 8)⟩,⟨(R Z1199 u88 88),Z4436,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z1898 101),(R Z5278 u112 112),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2827 u56 56),(R (R Z6885 u6 6) u70 70),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z618,Z3863,Z618,Z618⟩,⟨(R u27 Z1396 27),Z4578,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2147 108),Z5431,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2979 121),(R (R Z6957 u6 6) u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z774,Z4148,Z774,Z774⟩,⟨Z1538,Z4937,Z1538,Z1538⟩,⟨Z2365,Z5700,Z2365,Z2365⟩,⟨Z3204,(R (R Z7034 u6 6) u70 70),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,(R Z7424 u88 88),(R u65 Z28 65)⟩,⟨Z1002,Z4324,Z1002,Z1002⟩,⟨Z1763,Z5155,Z1763,Z1763⟩,⟨Z2646,(R (R Z6098 u6 6) u70 70),Z2646,Z2646⟩⟩,⟨⟨Z459,Z3713,(R (R Z7683 u88 88) u116 116),Z459⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4472,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1937 101),(R Z5320 u112 112),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u120 Z2893 120),(R (R Z6902 u6 6) u70 70),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z677,Z3910,Z677,Z677⟩,⟨(R u91 Z1428 91),Z4616,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2195 u44 44),(R Z5474 u112 112),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R Z3075 u44 44),(R (R (R Z6976 u6 6) u70 70) u88 88),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z793,Z4188,Z793,Z793⟩,⟨(R u27 Z1554 27),Z5064,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2401,Z5767,Z2401,Z2401⟩,⟨Z3251,Z7092,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3564,Z7474,(R (R Z87 u68 68) u70 70)⟩,⟨Z1096,Z4364,Z1096,Z1096⟩,⟨Z1821,Z5180,Z1821,Z1821⟩,⟨(R u37 Z2703 37),Z6364,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z503,Z3760,Z7774,Z503⟩,⟨Z1353,Z4510,Z1353,Z1353⟩,⟨(R u101 Z1988 101),Z5361,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2930 121),(R (R Z6921 u6 6) u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z713,Z4080,Z713,Z713⟩,⟨(R Z1499 u85 85),(R Z4652 u112 112),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2265 108),Z5550,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3142 121),(R (R Z6993 u6 6) u70 70),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4222,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1592 91),Z5085,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2451,Z5816,Z2451,Z2451⟩,⟨Z3277,Z7188,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3602,Z7526,(R u4 Z165 4)⟩,⟨(R (R Z1147 u70 70) u88 88),Z4398,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u37 Z1879 37),Z5214,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2779 u56 56),Z6568,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3816,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1379 91),Z4544,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2096 121),(R Z5390 u112 112),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2947 57),(R (R Z6938 u6 6) u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z749,Z4116,Z749,Z749⟩,⟨Z1515,Z4692,Z1515,Z1515⟩,⟨(R u101 Z2313 101),Z5671,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3183,(R (R (R Z7012 u6 6) u70 70) u116 116),Z3183,Z3183⟩⟩,⟨⟨Z921,Z4256,Z921,Z921⟩,⟨Z1636,Z5103,Z1636,Z1636⟩,⟨Z2545,(R (R Z6032 u6 6) u70 70),Z2545,Z2545⟩,⟨Z3323,(R Z7244 u116 116),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3443,Z7348,(R u1 Z16 1)⟩,⟨(R u91 Z970 91),Z4296,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1726,Z5136,Z1726,Z1726⟩,⟨(R Z2593 u116 116),(R (R Z6070 u6 6) u70 70),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3661,(R Z7654 u88 88),(R u8 (R u4 Z370 4) 8)⟩,⟨(R u8 Z1204 8),(R Z4444 u112 112),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z1903 101),(R Z5292 u112 112),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2834 120),(R (R (R Z6889 u6 6) u70 70) u88 88),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z642,Z3873,Z642,Z642⟩,⟨(R u27 Z1400 27),Z4586,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2155 108),Z5444,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2998,(R (R (R Z6962 u6 6) u70 70) u85 85),Z2998,Z2998⟩⟩,⟨⟨(R u8 Z779 8),Z4160,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1542,Z4964,Z1542,Z1542⟩,⟨(R Z2378 u112 112),Z5716,(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3208,Z7038,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R Z7429 u88 88),(R u65 Z32 65)⟩,⟨(R (R Z1036 u68 68) u88 88),Z4334,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1788,Z5160,Z1788,Z1788⟩,⟨Z2655,(R Z6188 u88 88),Z2655,Z2655⟩⟩,⟨⟨Z478,Z3721,Z7696,Z478⟩,⟨Z1319,Z4480,Z1319,Z1319⟩,⟨(R u37 Z1959 37),Z5326,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 (R (R Z2908 u88 88) u116 116) 120),(R (R Z6906 u6 6) u70 70),(R u120 (R (R Z2908 u88 88) u116 116) 120),(R u120 (R (R Z2908 u88 88) u116 116) 120)⟩⟩,⟨⟨Z684,Z4056,Z684,Z684⟩,⟨Z1447,(R Z4624 u112 112),Z1447,Z1447⟩,⟨(R u108 Z2203 108),Z5486,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u108 Z3094 108),(R (R (R Z6980 u6 6) u70 70) u88 88),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u8 Z797 8),Z4196,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1564 27),Z5070,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2429 u112 112),Z5774,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3259,Z7122,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3570,(R Z7485 u116 116),(R u65 Z125 65)⟩,⟨Z1102,Z4372,Z1102,Z1102⟩,⟨(R u4 Z1828 4),Z5185,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u37 Z2716 37),(R (R Z6434 u85 85) u116 116),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z508,Z3778,(R Z7833 u116 116),Z508⟩,⟨Z1357,Z4516,Z1357,Z1357⟩,⟨(R u101 Z1998 101),Z5370,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2934 121),(R (R Z6926 u6 6) u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z721 u70 70),Z4088,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1503,(R Z4664 u112 112),Z1503,Z1503⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z5570 u112 112),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨(R u121 Z3150 121),(R (R Z6998 u6 6) u70 70),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z894,Z4230,Z894,Z894⟩,⟨Z1606,Z5089,Z1606,Z1606⟩,⟨(R Z2460 u44 44),Z5835,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨(R u120 Z3292 120),Z7199,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3614,(R (R Z7567 u85 85) u88 88),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1155,Z4412,Z1155,Z1155⟩,⟨(R u37 Z1883 37),Z5221,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2784,Z6594,Z2784,Z2784⟩⟩,⟨⟨Z560,Z3824,Z560,Z560⟩,⟨(R u91 Z1383 91),Z4552,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u121 Z2109 121),(R Z5400 u112 112),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2951 57),(R (R Z6943 u6 6) u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z757,Z4124,Z757,Z757⟩,⟨Z1519,Z4704,Z1519,Z1519⟩,⟨(R u101 Z2322 101),Z5677,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3192,(R (R Z7022 u6 6) u70 70),Z3192,Z3192⟩⟩,⟨⟨Z925,Z4264,Z925,Z925⟩,⟨Z1651,(R Z5108 u112 112),Z1651,Z1651⟩,⟨Z2560,(R (R Z6040 u6 6) u70 70),Z2560,Z2560⟩,⟨Z3331,Z7266,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3449,(R Z7399 u88 88),(R u65 Z20 65)⟩,⟨(R u91 Z979 91),Z4308,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1737,Z5145,Z1737,Z1737⟩,⟨Z2618,(R (R Z6080 u6 6) u70 70),Z2618,Z2618⟩⟩,⟨⟨(R u1 Z411 1),Z3668,(R Z7661 u88 88),(R u1 Z411 1)⟩,⟨Z1212,Z4452,Z1212,Z1212⟩,⟨(R u37 Z1908 37),Z5310,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u120 Z2840 120),(R (R Z6893 u6 6) u70 70),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z666,Z3878,Z666,Z666⟩,⟨(R u27 Z1404 27),(R Z4596 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2159 108),Z5454,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R (R Z6967 u6 6) u70 70) u85 85) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u8 Z785 8),Z4168,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1546,Z5003,Z1546,Z1546⟩,⟨Z2382,Z5746,Z2382,Z2382⟩,⟨Z3219,Z7057,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3525,Z7434,(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R (R Z1041 u68 68) u88 88) u116 116),(R Z4344 u112 112),(R (R (R Z1041 u68 68) u88 88) u116 116),(R (R (R Z1041 u68 68) u88 88) u116 116)⟩,⟨Z1801,(R Z5165 u112 112),Z1801,Z1801⟩,⟨Z2662,Z6234,Z2662,Z2662⟩⟩,⟨⟨Z485,Z3743,Z7745,Z485⟩,⟨Z1330,(R Z4488 u112 112),Z1330,Z1330⟩,⟨(R u37 Z1970 37),Z5338,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2915 57),(R (R Z6911 u6 6) u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z698,Z4064,Z698,Z698⟩,⟨Z1469,Z4632,Z1469,Z1469⟩,⟨(R u108 Z2251 108),(R Z5493 u112 112),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z3106 57),(R (R Z6984 u6 6) u70 70),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z815,Z4204,Z815,Z815⟩,⟨(R u27 Z1571 27),Z5074,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2433 u112 112),Z5782,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3264,Z7162,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,(R Z7495 u85 85),(R u65 Z130 65)⟩,⟨Z1110,Z4382,Z1110,Z1110⟩,⟨(R u108 Z1846 108),Z5193,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 Z2738 101),(R Z6472 u88 88),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z512,Z3787,Z512,Z512⟩,⟨(R u27 Z1367 27),Z4524,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u8 Z2029 8),(R Z5375 u112 112),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u121 Z2938 121),(R (R Z6930 u6 6) u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z728,(R Z4096 u112 112),Z728,Z728⟩,⟨Z1507,(R Z4672 u112 112),Z1507,Z1507⟩,⟨(R u37 Z2278 37),Z5599,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3168,(R (R Z7003 u6 6) u70 70),Z3168,Z3168⟩⟩,⟨⟨Z904,Z4244,Z904,Z904⟩,⟨Z1622,Z5093,Z1622,Z1622⟩,⟨(R u121 Z2516 121),(R Z5850 u112 112),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u120 Z3299 120),Z7209,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨Z326,Z3620,(R (R Z7601 u85 85) u116 116),Z326⟩,⟨Z1170,Z4420,Z1170,Z1170⟩,⟨(R u101 Z1890 101),Z5250,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2793 120),Z6624,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨Z592,Z3835,Z592,Z592⟩,⟨(R u91 Z1388 91),(R Z4561 u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2124,Z5405,Z2124,Z2124⟩,⟨(R u57 Z2955 57),(R (R (R Z6947 u6 6) u70 70) u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z761,Z4132,Z761,Z761⟩,⟨Z1528,Z4724,Z1528,Z1528⟩,⟨Z2335,Z5685,Z2335,Z2335⟩,⟨Z3196,(R (R Z7026 u6 6) u70 70),Z3196,Z3196⟩⟩,⟨⟨Z930,Z4272,Z930,Z930⟩,⟨(R Z1656 u88 88),Z5114,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2573,(R (R (R Z6050 u6 6) u70 70) u85 85),Z2573,Z2573⟩,⟨Z3339,(R Z7287 u116 116),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,Z7408,(R u65 Z24 65)⟩,⟨Z989,Z4316,Z989,Z989⟩,⟨Z1759,(R Z5150 u112 112),Z1759,Z1759⟩,⟨(R Z2641 u116 116),(R (R Z6090 u6 6) u70 70),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3691,(R (R Z7674 u88 88) u116 116),(R u65 Z437 65)⟩,⟨(R Z1223 u56 56),Z4464,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z1932 101),Z5314,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2852,(R (R Z6898 u6 6) u70 70),Z2852,Z2852⟩⟩,⟨⟨Z671,Z3882,Z671,Z671⟩,⟨(R u91 Z1424 91),Z4604,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2170,Z5463,Z2170,Z2170⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z6971 u6 6) u70 70) u88 88),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z789,Z4180,Z789,Z789⟩,⟨Z1550,Z5058,Z1550,Z1550⟩,⟨Z2388,(R Z5754 u112 112),Z2388,Z2388⟩,⟨Z3236,Z7076,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3545,Z7448,(R u1 Z45 1)⟩,⟨Z1065,Z4352,Z1065,Z1065⟩,⟨Z1814,(R Z5175 u112 112),Z1814,Z1814⟩,⟨(R Z2670 u56 56),Z6332,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z497,Z3756,(R Z7759 u116 116),Z497⟩,⟨Z1348,Z4502,Z1348,Z1348⟩,⟨(R u37 Z1974 37),Z5353,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2924 57),(R (R Z6916 u6 6) u70 70),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z704,Z4072,Z704,Z704⟩,⟨(R Z1494 u85 85),Z4644,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2258 108),Z5507,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3132 121),(R (R Z6989 u6 6) u70 70),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z827 u72 72) u112 112),Z4212,(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨(R u91 Z1585 91),Z5080,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2439,(R Z5799 u112 112),Z2439,Z2439⟩,⟨Z3270,Z7177,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3593,Z7512,(R u8 (R u4 Z158 4) 8)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4390,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u37 Z1873 37),(R Z5201 u112 112),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2774 u56 56),Z6552,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u91 Z541 91),Z3810,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1374 27),Z4532,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R Z2059 u72 72) u112 112),Z5380,(R (R Z2059 u72 72) u112 112),(R (R Z2059 u72 72) u112 112)⟩,⟨(R u121 Z2942 121),(R (R (R Z6934 u6 6) u70 70) u88 88),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z739,Z4104,Z739,Z739⟩,⟨Z1511,Z4684,Z1511,Z1511⟩,⟨(R u101 Z2304 101),Z5661,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3178,(R (R Z7007 u6 6) u70 70),Z3178,Z3178⟩⟩,⟨⟨Z913,Z4250,Z913,Z913⟩,⟨Z1629,Z5097,Z1629,Z1629⟩,⟨(R u121 Z2532 121),Z5862,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u120 Z3308 120),(R Z7228 u88 88),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3637,(R Z7633 u88 88),(R Z349 u72 72)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4428,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z1894 101),Z5257,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2797,(R Z6694 u116 116),Z2797,Z2797⟩⟩,⟨⟨(R u108 Z604 108),Z3859,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1392 91),Z4568,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2140 u44 44),Z5415,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2975 121),(R (R Z6951 u6 6) u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z770,Z4140,Z770,Z770⟩,⟨Z1534,Z4732,Z1534,Z1534⟩,⟨Z2348,(R Z5690 u112 112),Z2348,Z2348⟩,⟨Z3200,(R (R Z7030 u6 6) u70 70),Z3200,Z3200⟩⟩,⟨⟨Z934,Z4280,Z934,Z934⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5125,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2585,(R (R (R Z6055 u6 6) u70 70) u88 88),Z2585,Z2585⟩,⟨Z3382,Z7301,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3437,(R Z7338 u88 88),(R u1 Z9 1)⟩,⟨(R u27 Z954 27),Z4290,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5132,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2590 u116 116),(R (R Z6066 u6 6) u70 70),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3645,(R Z7649 u88 88),(R u8 (R u4 Z360 4) 8)⟩,⟨(R Z1200 u85 85),Z4438,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1899 101),Z5282,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2829 u56 56),(R (R Z6886 u6 6) u70 70),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z621,Z3864,Z621,Z621⟩,⟨(R u27 Z1397 27),Z4580,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2148,Z5432,Z2148,Z2148⟩,⟨(R u121 Z2980 121),(R (R (R (R Z6959 u6 6) u70 70) u85 85) u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z775,Z4150,Z775,Z775⟩,⟨Z1539,Z4941,Z1539,Z1539⟩,⟨Z2374,Z5705,Z2374,Z2374⟩,⟨Z3205,(R (R Z7035 u6 6) u70 70),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3508,(R Z7425 u88 88),(R u65 Z29 65)⟩,⟨(R u4 Z1005 4),Z4326,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1765,Z5156,Z1765,Z1765⟩,⟨Z2649,Z6178,Z2649,Z2649⟩⟩,⟨⟨Z471,Z3716,(R (R Z7684 u88 88) u116 116),Z471⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4474,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z1939 101),Z5321,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2899 120),(R (R Z6903 u6 6) u70 70),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z678,Z3966,Z678,Z678⟩,⟨(R u91 Z1429 91),Z4618,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2197 108),Z5479,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R Z3076 u44 44),(R (R (R Z6977 u6 6) u70 70) u88 88),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u8 Z794 8),Z4190,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u27 Z1558 27),Z5065,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2404,(R Z5771 u112 112),Z2404,Z2404⟩,⟨Z3252,(R (R Z7095 u85 85) u88 88),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3566,Z7476,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1097,Z4366,Z1097,Z1097⟩,⟨(R u4 Z1822 4),Z5181,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u37 Z2710 37),Z6390,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z504,Z3762,Z7789,Z504⟩,⟨Z1354,Z4512,Z1354,Z1354⟩,⟨(R u101 Z1995 101),Z5362,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2931 121),(R (R Z6922 u6 6) u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z716,Z4082,Z716,Z716⟩,⟨Z1500,(R Z4654 u112 112),Z1500,Z1500⟩,⟨(R u108 Z2269 108),(R Z5552 u112 112),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3143 121),(R (R Z6995 u6 6) u70 70),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4224,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1596 91),Z5086,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2456 u44 44),(R Z5821 u112 112),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3280,(R Z7189 u85 85),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3603,(R Z7527 u116 116),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1148,Z4400,Z1148,Z1148⟩,⟨(R u37 Z1880 37),(R Z5215 u112 112),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2780 120),Z6570,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3817,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1380 91),Z4546,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2100 121),Z5394,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2948 57),(R (R Z6940 u6 6) u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z752,Z4118,Z752,Z752⟩,⟨Z1516,Z4698,Z1516,Z1516⟩,⟨(R u101 Z2316 101),(R Z5673 u112 112),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3186,(R (R Z7013 u6 6) u70 70),Z3186,Z3186⟩⟩,⟨⟨Z922,Z4258,Z922,Z922⟩,⟨Z1642,Z5105,Z1642,Z1642⟩,⟨Z2553,(R (R Z6034 u6 6) u70 70),Z2553,Z2553⟩,⟨Z3325,Z7251,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3445,Z7371,(R u1 Z17 1)⟩,⟨(R u91 Z971 91),Z4302,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1733,Z5137,Z1733,Z1733⟩,⟨Z2594,(R (R Z6071 u6 6) u70 70),Z2594,Z2594⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3663,(R Z7655 u88 88),(R u8 (R u4 Z371 4) 8)⟩,⟨Z1206,Z4446,Z1206,Z1206⟩,⟨(R u101 Z1904 101),(R Z5296 u112 112),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2836 120),(R (R Z6890 u6 6) u70 70),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z643,Z3874,Z643,Z643⟩,⟨(R u27 Z1401 27),Z4588,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2156 108),(R Z5447 u112 112),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z6963 u6 6) u70 70) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z781,(R Z4162 u112 112),Z781,Z781⟩,⟨Z1543,Z4965,Z1543,Z1543⟩,⟨(R Z2379 u112 112),(R Z5735 u112 112),(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3209,Z7042,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3519,(R (R Z7430 u88 88) u116 116),(R u65 Z33 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4336,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1798,Z5162,Z1798,Z1798⟩,⟨Z2656,Z6191,Z2656,Z2656⟩⟩,⟨⟨Z480,Z3722,Z7733,Z480⟩,⟨Z1324,Z4482,Z1324,Z1324⟩,⟨(R u37 Z1960 37),Z5330,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 (R Z2909 u88 88) 120),(R (R Z6907 u6 6) u70 70),(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨Z687,Z4058,Z687,Z687⟩,⟨Z1455,Z4626,Z1455,Z1455⟩,⟨(R u108 Z2205 108),Z5487,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u108 Z3097 108),(R (R (R Z6981 u6 6) u70 70) u88 88),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z804,Z4198,Z804,Z804⟩,⟨(R u27 Z1565 27),Z5071,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2430 u112 112),Z5776,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3260,(R Z7133 u116 116),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R (R Z7489 u85 85) u88 88),(R u65 Z126 65)⟩,⟨Z1104,Z4374,Z1104,Z1104⟩,⟨(R u4 Z1831 4),Z5190,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u101 Z2729 101),(R Z6442 u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z509,Z3780,Z7834,Z509⟩,⟨Z1358,Z4518,Z1358,Z1358⟩,⟨(R u101 Z1999 101),Z5371,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2935 121),(R (R Z6927 u6 6) u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z722 u70 70),Z4090,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1504,(R Z4666 u112 112),Z1504,Z1504⟩,⟨(R (R u108 Z2274 108) u112 112),Z5587,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3155,(R (R Z6999 u6 6) u70 70),Z3155,Z3155⟩⟩,⟨⟨Z896,Z4232,Z896,Z896⟩,⟨Z1616,Z5090,Z1616,Z1616⟩,⟨(R Z2461 u44 44),Z5837,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3294,(R Z7203 u88 88),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3615,(R (R Z7572 u85 85) u88 88),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1158,Z4414,Z1158,Z1158⟩,⟨(R u37 Z1885 37),Z5233,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2790 120),Z6598,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z565,Z3825,Z565,Z565⟩,⟨(R u91 Z1384 91),Z4554,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2112,(R Z5401 u112 112),Z2112,Z2112⟩,⟨(R u57 Z2952 57),(R (R Z6944 u6 6) u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z758,Z4126,Z758,Z758⟩,⟨Z1520,Z4706,Z1520,Z1520⟩,⟨Z2325,Z5678,Z2325,Z2325⟩,⟨Z3193,(R (R (R Z7023 u6 6) u70 70) u116 116),Z3193,Z3193⟩⟩,⟨⟨Z926,Z4266,Z926,Z926⟩,⟨(R Z1653 u88 88),Z5109,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2563,(R (R Z6042 u6 6) u70 70),Z2563,Z2563⟩,⟨Z3333,Z7278,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,Z7401,(R u65 Z21 65)⟩,⟨(R u91 Z980 91),Z4310,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1750,Z5146,Z1750,Z1750⟩,⟨Z2632,(R (R Z6084 u6 6) u70 70),Z2632,Z2632⟩⟩,⟨⟨(R u1 Z415 1),Z3670,(R Z7662 u88 88),(R u1 Z415 1)⟩,⟨(R u8 Z1213 8),Z4458,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z1910 37),Z5311,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u120 Z2841 120),(R (R Z6895 u6 6) u70 70),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z668,Z3879,Z668,Z668⟩,⟨(R u91 Z1421 91),Z4598,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2160,(R Z5457 u112 112),Z2160,Z2160⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z6968 u6 6) u70 70) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4170,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1547,Z5020,Z1547,Z1547⟩,⟨Z2383,Z5750,Z2383,Z2383⟩,⟨Z3232,Z7062,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3536,Z7436,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1043,Z4346,Z1043,Z1043⟩,⟨Z1811,Z5171,Z1811,Z1811⟩,⟨Z2663,Z6262,Z2663,Z2663⟩⟩,⟨⟨Z488,Z3746,Z7754,Z488⟩,⟨Z1331,Z4490,Z1331,Z1331⟩,⟨(R u37 Z1971 37),Z5339,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2916 57),(R (R (R Z6913 u6 6) u70 70) u116 116),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z700,Z4066,Z700,Z700⟩,⟨Z1470,Z4638,Z1470,Z1470⟩,⟨(R u108 Z2252 108),Z5494,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3112 57),(R (R Z6986 u6 6) u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z824 u72 72),Z4206,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1572 27),Z5076,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2434,Z5786,Z2434,Z2434⟩,⟨Z3265,(R Z7167 u116 116),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3579,(R Z7502 u88 88),(R Z139 u68 68)⟩,⟨Z1113,Z4384,Z1113,Z1113⟩,⟨(R u108 Z1849 108),Z5196,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u101 Z2740 101),(R Z6476 u88 88),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3789,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1369 27),(R Z4526 u112 112),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2032 u56 56),Z5376,(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u121 Z2939 121),(R (R Z6931 u6 6) u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z729,Z4098,Z729,Z729⟩,⟨Z1508,Z4674,Z1508,Z1508⟩,⟨(R u37 Z2281 37),Z5606,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3172,(R (R Z7004 u6 6) u70 70),Z3172,Z3172⟩⟩,⟨⟨Z906,Z4246,Z906,Z906⟩,⟨Z1626,Z5094,Z1626,Z1626⟩,⟨(R u121 Z2519 121),(R Z5851 u112 112),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u120 Z3301 120),(R Z7211 u116 116),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨Z343,Z3632,(R Z7609 u85 85),Z343⟩,⟨Z1173,Z4422,Z1173,Z1173⟩,⟨(R u101 Z1891 101),(R Z5251 u112 112),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2794 120),(R Z6676 u116 116),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u108 Z595 108),Z3841,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1389 91),(R Z4562 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2134,Z5406,Z2134,Z2134⟩,⟨(R u57 Z2956 57),(R (R Z6948 u6 6) u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z764,Z4134,Z764,Z764⟩,⟨Z1529,Z4726,Z1529,Z1529⟩,⟨Z2341,Z5686,Z2341,Z2341⟩,⟨Z3197,(R (R (R Z7027 u6 6) u70 70) u116 116),Z3197,Z3197⟩⟩,⟨⟨Z931,Z4274,Z931,Z931⟩,⟨(R Z1657 u88 88),Z5115,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2574,(R (R (R Z6052 u6 6) u70 70) u85 85),Z2574,Z2574⟩,⟨Z3341,(R Z7294 u85 85),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R (R Z7411 u85 85) u88 88),(R u65 Z25 65)⟩,⟨Z993,Z4318,Z993,Z993⟩,⟨Z1760,Z5151,Z1760,Z1760⟩,⟨(R Z2642 u116 116),(R (R Z6092 u6 6) u70 70),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3692,(R Z7676 u88 88),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4466,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1933 101),Z5315,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2858,(R (R Z6899 u6 6) u70 70),Z2858,Z2858⟩⟩,⟨⟨Z672,Z3883,Z672,Z672⟩,⟨(R u91 Z1425 91),Z4610,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2181,Z5465,Z2181,Z2181⟩,⟨Z3052,(R (R (R Z6972 u6 6) u70 70) u88 88),Z3052,Z3052⟩⟩,⟨⟨Z790,Z4182,Z790,Z790⟩,⟨Z1551,Z5059,Z1551,Z1551⟩,⟨Z2389,Z5759,Z2389,Z2389⟩,⟨Z3240,Z7077,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3546,(R Z7449 u116 116),(R u65 Z69 65)⟩,⟨Z1066,Z4358,Z1066,Z1066⟩,⟨Z1817,(R Z5176 u112 112),Z1817,Z1817⟩,⟨(R Z2672 u56 56),(R Z6350 u85 85),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z498,Z3757,(R Z7763 u116 116),Z498⟩,⟨Z1350,Z4504,Z1350,Z1350⟩,⟨(R u101 Z1985 101),Z5354,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2925 57),(R (R Z6917 u6 6) u70 70),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z707,Z4074,Z707,Z707⟩,⟨(R Z1495 u85 85),Z4646,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2259 108),Z5508,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3136 121),(R (R Z6990 u6 6) u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z828 u72 72) u112 112),Z4214,(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨(R u91 Z1586 91),(R Z5081 u112 112),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2443,(R Z5800 u112 112),Z2443,Z2443⟩,⟨Z3271,Z7180,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3595,Z7517,(R u8 (R u4 Z159 4) 8)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z4392,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u37 Z1875 37),Z5205,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2775 u56 56),(R Z6556 u116 116),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3811,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1376 27),Z4534,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u57 Z2067 57),Z5381,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2943 121),(R (R Z6935 u6 6) u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z745,Z4110,Z745,Z745⟩,⟨Z1512,Z4686,Z1512,Z1512⟩,⟨(R u101 Z2307 101),(R Z5665 u112 112),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3179,(R (R Z7008 u6 6) u70 70),Z3179,Z3179⟩⟩,⟨⟨Z914,Z4252,Z914,Z914⟩,⟨Z1630,Z5099,Z1630,Z1630⟩,⟨Z2537,Z5867,Z2537,Z2537⟩,⟨(R Z3313 u112 112),(R Z7232 u88 88),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3639,(R Z7638 u88 88),(R Z350 u72 72)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4430,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z1895 101),Z5266,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2804,(R Z6698 u116 116),Z2804,Z2804⟩⟩,⟨⟨(R u108 Z607 108),Z3860,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1393 91),Z4569,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2143 u44 44),Z5416,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2976 121),(R (R Z6953 u6 6) u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z771,Z4142,Z771,Z771⟩,⟨Z1535,Z4906,Z1535,Z1535⟩,⟨Z2351,(R Z5691 u112 112),Z2351,Z2351⟩,⟨Z3201,(R (R (R Z7031 u6 6) u70 70) u116 116),Z3201,Z3201⟩⟩,⟨⟨Z935,Z4282,Z935,Z935⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5127,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2586,(R (R (R Z6056 u6 6) u70 70) u88 88),Z2586,Z2586⟩,⟨Z3415,(R (R Z7320 u85 85) u88 88),Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34561 ok34561)
