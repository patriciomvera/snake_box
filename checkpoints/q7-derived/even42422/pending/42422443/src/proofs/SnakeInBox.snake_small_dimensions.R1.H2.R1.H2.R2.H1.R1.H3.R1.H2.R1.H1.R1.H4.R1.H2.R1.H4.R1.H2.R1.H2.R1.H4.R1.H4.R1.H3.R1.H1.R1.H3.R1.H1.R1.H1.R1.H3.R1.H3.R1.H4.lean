import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s37905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 990879885126402080) (lf 57349)) (node (lf 130304812916909) (lf 138554572824700) (lf 130304812916909) (lf 130304812916909)) (node (lf 7315628109) (lf 98415820701710) (lf 7315628109) (lf 7315628109)) (node (lf 132507057627309) (lf 9445732841830971326476) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5436088333) (lf 3424633) (lf 120958090969136) (lf 5436088333)) (node (lf 93696104730989123072213014) (lf 9371846803936382615596) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6510272537) (lf 16577691740) (lf 6510272537) (lf 6510272537)) (node (lf 1728691) (lf 7305703364793423233038) (lf 1728691) (lf 1728691))) (node (node (lf 14832378011) (lf 131954482970668) (lf 8707854091473201627184) (lf 14832378011)) (node (lf 139101174472885) (lf 1117024661063794740) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918370892693662) (lf 1062970470351863900) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224768221) (lf 120956211920916) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 123708011454623) (lf 131954281373760) (lf 1071978764487606352) (lf 123708011454623)) (node (lf 97926681115943860034904130) (lf 8486511196778003169364) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 108203214782563297027211302) (lf 6936714439023520940044) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 141304224751809) (lf 8191147086930162090010) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1335443) (lf 3195211) (lf 11006410788) (lf 1335443)) (node (lf 91277957943850287122137102) (lf 9371846792941266337816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449731087) (lf 1112511163684077588) (lf 7449731087) (lf 7449731087)) (node (lf 13503584176538449985582) (lf 8781316789903305113614) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10182981044251920580612) (lf 3309953) (lf 655428) (lf 10182981044251920580612)) (node (lf 1515577) (lf 9372062976718496792620) (lf 1515577) (lf 1515577)) (node (lf 6376104027) (lf 98418102501424) (lf 6376104027) (lf 6376104027)) (node (lf 16980549845) (lf 1062927584633323534) (lf 16980549845) (lf 16980549845))) (node (node (lf 14832607373) (lf 1008913530592428078) (lf 8781541995173441486908) (lf 14832607373)) (node (lf 8523341883) (lf 8265042170506912530496) (lf 8523341883) (lf 8523341883)) (node (lf 70925010313297) (lf 7305550241306580729868) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513900345131196) (lf 891794094777991188) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10773348927599370608674) (lf 1144024265844047944) (lf 8781713156148537688168) (lf 10773348927599370608674)) (node (lf 8486430125394151096454) (lf 1080989269927690336) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738633) (lf 122055186694156) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326211) (lf 8781650062872800903194) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134610055) (lf 3277149) (lf 8781442902787499622436) (lf 10134610055)) (node (lf 3288719405) (lf 8486403080700132130846) (lf 3288719405) (lf 3288719405)) (node (lf 14698569875) (lf 891811143248035872) (lf 14698569875) (lf 14698569875)) (node (lf 9372022478413690945710) (lf 720654010268516366) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671562903) (lf 1144021517937393688) (lf 17180917840) (lf 10671562903)) (node (lf 16711622809) (lf 1080987067548958766) (lf 16711622809) (lf 16711622809)) (node (lf 105181121531399715726983244) (lf 1071960077420576828) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 113643749955258445950943288) (lf 8707854072781503954958) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122606352326811) (lf 963877534721294388) (lf 1044956066809086020) (lf 122606352326811)) (node (lf 70922862567457) (lf 1080990367291850816) (lf 70922862567457) (lf 70922862567457)) (node (lf 6913040483) (lf 8117234002149041668108) (lf 6913040483) (lf 6913040483)) (node (lf 140204578824383) (lf 8781641052375011262484) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1433767) (lf 1008923977362178134) (lf 1433767) (lf 1433767)) (node (lf 647245) (lf 1112467182681440268) (lf 647245) (lf 647245)) (node (lf 136905372803273) (lf 8117414146134136815628) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162395) (lf 103364830920736) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9887797121270128132100) (lf 3228009) (lf 1153011673150914596) (lf 9887797121270128132100)) (node (lf 1482931) (lf 7084387488397454164012) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 135800692539428) (lf 1761367) (lf 1761367)) (node (lf 1007733) (lf 8191093037137563779086) (lf 1007733) (lf 1007733))) (node (node (lf 12416458905) (lf 1135014319085289502) (lf 999895880608284720) (lf 12416458905)) (node (lf 68723570860085) (lf 8412580087702768582708) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418591) (lf 1112510067527876678) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816747) (lf 720657309608706068) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140627843072142) (lf 1026927929907249210) (lf 8781641079862801956934) (lf 8191210140627843072142)) (node (lf 141300197728417) (lf 1080987069293789256) (lf 141300197728417) (lf 141300197728417)) (node (lf 107598678076773038304034852) (lf 8781343810401557757964) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 70926889394241) (lf 8707601877799440515098) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1908913) (lf 1135030264486920288) (lf 1908913) (lf 1908913)) (node (lf 1794255) (lf 999897532962947084) (lf 1794255) (lf 1794255)) (node (lf 68726792478765) (lf 8781541968785162420236) (lf 68726792478765) (lf 68726792478765)) (node (lf 3309873) (lf 8781442900588476366880) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 1071944679627030560) (lf 155655)) (node (lf 130303739076749) (lf 1135043458626453624) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832738445) (lf 990890333842407438) (lf 14832738445) (lf 14832738445)) (node (lf 139104127393965) (lf 9445804899425009385484) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1812111379) (lf 3187075) (lf 130853695766576) (lf 1812111379)) (node (lf 1515671) (lf 8412679162496524402732) (lf 1515671) (lf 1515671)) (node (lf 8120967253) (lf 16577790056) (lf 8120967253) (lf 8120967253)) (node (lf 8121131109) (lf 8560081961807954444302) (lf 8121131109) (lf 8121131109))) (node (node (lf 12684845197) (lf 1144008872681259052) (lf 8781650074967428808752) (lf 12684845197)) (node (lf 12685058221) (lf 8265006138411358617658) (lf 12685058221) (lf 12685058221)) (node (lf 53332690051153) (lf 1153057309192093790) (lf 53332690051153) (lf 53332690051153)) (node (lf 139105067049149) (lf 140747421515796) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 123708011454617) (lf 1135012668542779456) (lf 1153049056546455632) (lf 123708011454617)) (node (lf 97926681115943859833552900) (lf 9371954912317672259668) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108608413863) (lf 8117306059743079727116) (lf 128108608413863) (lf 128108608413863)) (node (lf 141303956250849) (lf 84667764604954) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 122056797306916) (lf 1409392645)) (node (lf 131404458762415) (lf 9298113859841822457880) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040845519) (lf 806234503587856410) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090799) (lf 6493947546356924235790) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10268876947) (lf 783709907374686232) (lf 15838576708) (lf 10268876947)) (node (lf 4362543129) (lf 8264979110216524578862) (lf 4362543129) (lf 4362543129)) (node (lf 14832853203) (lf 1112511165563125808) (lf 14832853203) (lf 14832853203)) (node (lf 16443416757) (lf 8117459183229922230286) (lf 16443416757) (lf 16443416757))) (node (node (lf 990895282450497676) (lf 131954482987054) (lf 108857020432452) (lf 990895282450497676)) (node (lf 12953575583) (lf 8265096213702441074752) (lf 12953575583) (lf 12953575583)) (node (lf 6510223393) (lf 8559928838321111941132) (lf 6510223393) (lf 6510223393)) (node (lf 9445872510601273245884) (lf 1153002877057794068) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10773348927599370608644) (lf 1008922874092453972) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 44535120453701) (lf 1144046261780856928) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608659657) (lf 140746884644876) (lf 128108608659657) (lf 128108608659657)) (node (lf 3178765) (lf 90170691190816) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3211615) (lf 990882084149559332) (lf 13356032135)) (node (lf 11879702701) (lf 1080987066475216926) (lf 11879702701) (lf 11879702701)) (node (lf 6241820741) (lf 1112516662047604768) (lf 6241820741) (lf 6241820741)) (node (lf 141303419363561) (lf 8191075022739054264334) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14429642899) (lf 878300893987373086) (lf 130856648556636) (lf 14429642899)) (node (lf 138001528627387) (lf 1080990366083891246) (lf 138001528627387) (lf 138001528627387)) (node (lf 12839492374438441812044) (lf 16576544836) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 1153058410315284664) (lf 8781650056275731136526) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606352326799) (lf 1035935128759353396) (lf 1153043558988234820) (lf 122606352326799)) (node (lf 96718788228421268288241696) (lf 1144046259633373248) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15504007331) (lf 8781316788803793485836) (lf 15504007331) (lf 15504007331)) (node (lf 9445881521099733975230) (lf 9445777882225291624468) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15503515811) (lf 131955758227542) (lf 15503515811) (lf 15503515811)) (node (lf 745551) (lf 806234502648332300) (lf 745551) (lf 745551)) (node (lf 9150666052579048063176) (lf 76971183210508) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293467) (lf 120957017227296) (lf 3293467) (lf 3293467)))) (node (node (node (lf 783713206178758790) (lf 3244397) (lf 8781641061171104284708) (lf 783713206178758790)) (node (lf 33538661720085) (lf 9297996777246626889772) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 1062947929356861476) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056437) (lf 96766553096206) (lf 2056437) (lf 2056437))) (node (node (lf 50031738740763) (lf 878300894926897196) (lf 891809488611885104) (lf 50031738740763)) (node (lf 68723839311917) (lf 7822320306140008218676) (lf 68723839311917) (lf 68723839311917)) (node (lf 105785658228184424395685918) (lf 1112518863621029958) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9372081034554964132026) (lf 90169885884436) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53328528793625) (lf 1116994971498381370) (lf 8707908146763358076998) (lf 53328528793625)) (node (lf 9445602264933595545776) (lf 9371972920119112007752) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 134706081112293) (lf 6936696424625011425292) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304359002361) (lf 10335322138) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 33538393350181) (lf 1035953271707844708) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925315) (lf 1062947927746248716) (lf 1925315) (lf 1925315)) (node (lf 13429788191944845590572) (lf 1044912086343876620) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3473717) (lf 87966299488288) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548883) (lf 3293509) (lf 8707854082677108604960) (lf 548883)) (node (lf 1062946280693858444) (lf 1144052856904466556) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6376005711) (lf 806234503185203220) (lf 6376005711) (lf 6376005711)) (node (lf 9298240007368015970476) (lf 6493920524759159963662) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14161191059) (lf 3441021) (lf 12617121852) (lf 14161191059)) (node (lf 1466519) (lf 9150593961442522431532) (lf 1466519) (lf 1466519)) (node (lf 8120868889) (lf 15973376110) (lf 8120868889) (lf 8120868889)) (node (lf 8389566549) (lf 7305757407988951777294) (lf 8389566549) (lf 8389566549))) (node (node (lf 12684894357) (lf 864786795295408174) (lf 990895278289092668) (lf 12684894357)) (node (lf 9298023808194401697964) (lf 7822320309438543102010) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8657838175) (lf 5460875833932270125068) (lf 8657838175) (lf 8657838175)) (node (lf 141304224653533) (lf 8117360107336654782484) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11208532131) (lf 954873085252239432) (lf 8781650099156684619868) (lf 11208532131)) (node (lf 56629748359175) (lf 1135039061720793172) (lf 56629748359175) (lf 56629748359175)) (node (lf 9076870068535266394278) (lf 8781388846397831544844) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9482770506747171700960) (lf 9445624763136495632410) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 4630683653) (lf 3260753) (lf 6936768495413189017636) (lf 4630683653)) (node (lf 855780697969049742) (lf 1080987066072563736) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6510223439) (lf 135800021352474) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735727) (lf 693632413309550606) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295441557) (lf 963877532842246168) (lf 122059079008326) (lf 14295441557)) (node (lf 1515701) (lf 9371810776238875213870) (lf 1515701) (lf 1515701)) (node (lf 16846151899) (lf 1071955129416925232) (lf 16846151899) (lf 16846151899)) (node (lf 974951) (lf 990869989521752078) (lf 974951) (lf 974951))) (node (node (lf 52229017165851) (lf 1135014320159031342) (lf 1153030364848504900) (lf 52229017165851)) (node (lf 17114325179) (lf 9298113881832055013440) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490593) (lf 5682263784414951669772) (lf 141302345490593) (lf 141302345490593)) (node (lf 115457138711704186634616894) (lf 9445624759837960749076) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12148121765) (lf 1035944475614822484) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874311) (lf 1117024664285020260) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016103) (lf 792710505600253964) (lf 16712016103) (lf 16712016103)) (node (lf 3293453) (lf 7305649331493499338784) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13423018118) (lf 3342687) (lf 8117459195324550135844) (lf 13423018118)) (node (lf 132504104607919) (lf 1080959579623637036) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510330785941) (lf 806241101328810020) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507057856689) (lf 9445453619753585475598) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7895918115861830975622) (lf 954870333990141982) (lf 130856782774366) (lf 7895918115861830975622)) (node (lf 9224227824150620029082) (lf 7084387492795500675124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305045) (lf 135805256138820) (lf 15101305045) (lf 15101305045)) (node (lf 8523849851) (lf 9445804900524521013262) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014032031887) (lf 1135014320561684532) (lf 999907975236288582) (lf 105014032031887)) (node (lf 106115691421857) (lf 9150539933640156676168) (lf 106115691421857) (lf 106115691421857)) (node (lf 59930430972003) (lf 84671790792716) (lf 59930430972003) (lf 59930430972003)) (node (lf 70927023841401) (lf 87971265249306) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1450151) (lf 1144031966183538774) (lf 1450151) (lf 1450151)) (node (lf 876635) (lf 806241099718197260) (lf 876635) (lf 876635)) (node (lf 8255283307) (lf 1062926485121695756) (lf 8255283307) (lf 8255283307)) (node (lf 3195173) (lf 130852622024736) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7600842271574514024582) (lf 3260783) (lf 8781695104366632828964) (lf 7600842271574514024582)) (node (lf 101716973625493) (lf 9298023798844391161900) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553853078) (lf 16577331248) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056439) (lf 9530114062) (lf 2056439) (lf 2056439))) (node (node (lf 12550660251) (lf 900827139401121836) (lf 8781541988576371720240) (lf 12550660251)) (node (lf 139101174472891) (lf 9371846808334429126708) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862815) (lf 135804584968272) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889492541) (lf 738671708118220820) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6509830169) (lf 1144021520219095098) (lf 9445795924111591833670) (lf 6509830169)) (node (lf 9445602263833815416992) (lf 1135039060915486792) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9003074085041039229092) (lf 8117288045344570212364) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304358969585) (lf 122056126218266) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 59927477755949) (lf 1144039662764933220) (lf 59927477755949) (lf 59927477755949)) (node (lf 8634058124478226382986) (lf 806225706689396750) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13429788191944442740780) (lf 8191345237617185357836) (lf 13429788191944442740780) (lf 13429788191944442740780)) (node (lf 3359035) (lf 1071944679626932256) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 8707908125872637149216) (lf 1597575)) (node (lf 1433647) (lf 1080958478769815576) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 846775146168942612) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324327) (lf 666610815545278478) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 129754989428796) (lf 7748434236364146507923)) (node (lf 1368215) (lf 9298185928430976794668) (lf 1368215) (lf 1368215)) (node (lf 8120770585) (lf 98418102403120) (lf 8120770585) (lf 8120770585)) (node (lf 16712114405) (lf 78070694838286) (lf 16712114405) (lf 16712114405))) (node (node (lf 14832607393) (lf 954870335063883822) (lf 891816085681651772) (lf 14832607393)) (node (lf 4362592287) (lf 9298167921729048674362) (lf 4362592287) (lf 4362592287)) (node (lf 70925010329633) (lf 78074720927756) (lf 70925010329633) (lf 70925010329633)) (node (lf 139104664527037) (lf 8781442893991406600212) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 55528894275619) (lf 1035937878545055816) (lf 9445777921807710224476) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 1080990368768245846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 9395798028) (lf 1908841) (lf 1908841)) (node (lf 9482770504547611443392) (lf 1062934181703188506) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1171591) (lf 3277145) (lf 8117360116132747804708) (lf 1171591)) (node (lf 8781505959783715618958) (lf 7084360459103108497438) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 1112518860668239898) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 6051252710184853962766) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 1035935126880305176) (lf 14898937936) (lf 1237015)) (node (lf 12953526425) (lf 9371846805035894243374) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675162) (lf 990895284127760444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023655) (lf 1071934784022380558) (lf 2023655) (lf 2023655))) (node (node (lf 86441664369572614550765582) (lf 864790093830291508) (lf 129749620490308) (lf 86441664369572614550765582)) (node (lf 9371810785588751483038) (lf 9298167925027583557696) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1153045214564941984) (lf 6936642381429482881036) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358887647) (lf 1062930883168305172) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1026919682631049378) (lf 1135023667417153620) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7047028805) (lf 1144050660901109880) (lf 7047028805) (lf 7047028805)) (node (lf 16175145189) (lf 8707655913298387664908) (lf 16175145189) (lf 16175145189)) (node (lf 3277077) (lf 8560027928508030550048) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1155211) (lf 3359079) (lf 999889283538616356) (lf 1155211)) (node (lf 16174817457) (lf 7379508371979579588652) (lf 16174817457) (lf 16174817457)) (node (lf 1098999269653364884) (lf 135800692441124) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1085498367919587504) (lf 738668408778031118) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10268893333) (lf 1008913529518686238) (lf 8707709976285125509168) (lf 10268893333)) (node (lf 35738222026805) (lf 9297996781644673400884) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826911) (lf 140749501890628) (lf 1826911) (lf 1826911)) (node (lf 17114833147) (lf 6051252713483388846100) (lf 17114833147) (lf 17114833147))) (node (node (lf 7010483411371519295630) (lf 900827140340645946) (lf 1153030364848586822) (lf 7010483411371519295630)) (node (lf 106115557171361) (lf 1080981571735568456) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930162274341) (lf 693631313797922828) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023808577) (lf 738675005847797786) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1515685) (lf 131956429316192) (lf 1515685) (lf 1515685)) (node (lf 1794253) (lf 135799081828364) (lf 1794253) (lf 1794253)) (node (lf 16846282987) (lf 8117459182130410602508) (lf 16846282987) (lf 16846282987)) (node (lf 3326245) (lf 8117360113933724549152) (lf 3326245) (lf 3326245)))) (node (node (node (lf 3288604687) (lf 3359091) (lf 103365904662576) (lf 3288604687)) (node (lf 9002857885867424759956) (lf 8412616112101741101100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120885333) (lf 13289021510) (lf 8120885333) (lf 8120885333)) (node (lf 2056403) (lf 129751902421006) (lf 2056403) (lf 2056403))) (node (node (lf 8043618172539877081226) (lf 1008900883859898412) (lf 1062946276331094064) (lf 8043618172539877081226)) (node (lf 139100906021037) (lf 9298113875234985246772) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918371161194702) (lf 130853897093200) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852675792889672658288700) (lf 96766955749396) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12953329823) (lf 1008911878976176192) (lf 1071977664975962192) (lf 12953329823)) (node (lf 1630403) (lf 8265105231896812109908) (lf 1630403) (lf 1630403)) (node (lf 1099008067021611172) (lf 8781370831999322030092) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141304358904001) (lf 792718201376342042) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 59926403915789) (lf 1144040762276560998) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448781) (lf 792711603165724686) (lf 5436448781) (lf 5436448781)) (node (lf 132507057823949) (lf 9445723834631716569100) (lf 132507057823949) (lf 132507057823949)) (node (lf 3309885) (lf 8560181050895361425440) (lf 3309885) (lf 3309885)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 999887084515360800) (lf 90117)) (node (lf 130304007577741) (lf 139654083993726) (lf 130304007577741) (lf 130304007577741)) (node (lf 6241755149) (lf 891811142040076302) (lf 6241755149) (lf 6241755149)) (node (lf 139104127590605) (lf 8707908114877520871436) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5436219405) (lf 3449251) (lf 122057602613296) (lf 5436219405)) (node (lf 1515699) (lf 8265096202707324796972) (lf 1515699) (lf 1515699)) (node (lf 8120885321) (lf 14899634270) (lf 8120885321) (lf 8120885321)) (node (lf 9224480056518695862450) (lf 792711605111881742) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403094669) (lf 1116987274916986924) (lf 8781641067768174051376) (lf 10403094669)) (node (lf 12953559213) (lf 1135039059573309492) (lf 12953559213) (lf 12953559213)) (node (lf 9371950412022486253726) (lf 1112518865097424988) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224768189) (lf 122055723565076) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 12953329817) (lf 131954483134528) (lf 1153043558988234832) (lf 12953329817)) (node (lf 97926090784102505085681668) (lf 1080987070099095636) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777123) (lf 738667309266403340) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224686305) (lf 8560081968405024210970) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1597587) (lf 3244363) (lf 108862657576996) (lf 1597587)) (node (lf 97318524477583) (lf 7896161310237346398232) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966972615) (lf 1044933529773604884) (lf 14966972615) (lf 14966972615)) (node (lf 13503584176538181550126) (lf 9445399576558056931342) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10182981059645284720658) (lf 107215269134347) (lf 14764703812) (lf 10182981059645284720658)) (node (lf 4362543157) (lf 9372080991117006307372) (lf 4362543157) (lf 4362543157)) (node (lf 6241869851) (lf 135801497845808) (lf 6241869851) (lf 6241869851)) (node (lf 16980549813) (lf 1071934784022282254) (lf 16980549813) (lf 16980549813))) (node (node (lf 990879889287708812) (lf 1026927929101942830) (lf 9445624781828193304636) (lf 990879889287708812)) (node (lf 8523341871) (lf 8486403099391829803072) (lf 8523341871) (lf 8523341871)) (node (lf 53332555735073) (lf 639588118269378572) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872513900345000124) (lf 81369229721620) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10773348923200854310916) (lf 1144024269602144328) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466154191170060422) (lf 1080990369439334496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621353597059760200) (lf 127552744914956) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3514795) (lf 9445777885523826507802) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3293533) (lf 846766894463025188) (lf 11208351879)) (node (lf 4362477615) (lf 1080973872335487006) (lf 4362477615) (lf 4362477615)) (node (lf 8043744303020015894674) (lf 1112497970349654048) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107241) (lf 7305631307199385174030) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268893319) (lf 774706006654812190) (lf 122060555403356) (lf 10268893319)) (node (lf 1531963) (lf 9150593962542034059310) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406669900) (lf 108863664209988) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 141303956283625) (lf 8781641049076476379150) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88521357582479) (lf 1008905281906409524) (lf 1062970465587003460) (lf 88521357582479)) (node (lf 70922862469153) (lf 9298194946625347829824) (lf 70922862469153) (lf 70922862469153)) (node (lf 15504023779) (lf 8191020978444014092300) (lf 15504023779) (lf 15504023779)) (node (lf 140203773386943) (lf 9445723839029763080212) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1368199) (lf 1026938375871692886) (lf 1368199) (lf 1368199)) (node (lf 745549) (lf 806225706555179020) (lf 745549) (lf 745549)) (node (lf 16712081641) (lf 8560136003903971360780) (lf 16712081641) (lf 16712081641)) (node (lf 3195163) (lf 10737975328) (lf 3195163) (lf 3195163)))) (node (node (node (lf 112161729912970) (lf 3309929) (lf 8191345250811324891172) (lf 112161729912970)) (node (lf 1532083) (lf 7379535393577343860780) (lf 1532083) (lf 1532083)) (node (lf 6376054855) (lf 990890335318802468) (lf 6376054855) (lf 6376054855)) (node (lf 958563) (lf 8560027918612425900046) (lf 958563) (lf 958563))) (node (node (lf 828750302635278484) (lf 1144001176099864606) (lf 1044931877553078320) (lf 828750302635278484)) (node (lf 68723570860077) (lf 1080969475765305396) (lf 68723570860077) (lf 68723570860077)) (node (lf 105785658228184424664186958) (lf 1044943977214443590) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114816731) (lf 8117288049742616723476) (lf 17114816731) (lf 17114816731))) (node (node (lf 8191210140077751713934) (lf 1035935129162006586) (lf 9445723866517553774662) (lf 8191210140077751713934)) (node (lf 141300197695649) (lf 9371954905720602493000) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307766132963) (lf 6051252709085342334988) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926620958785) (lf 9445471640749164757018) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1908921) (lf 1144037459983581280) (lf 1908921) (lf 1908921)) (node (lf 1925327) (lf 1112511163147206668) (lf 1925327) (lf 1925327)) (node (lf 68726792429645) (lf 9445624755439914237964) (lf 68726792429645) (lf 68726792429645)) (node (lf 3375413) (lf 846764695439769632) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286727) (lf 3195205) (lf 1153009474127659040) (lf 286727)) (node (lf 130304812884109) (lf 1144050654123114616) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906480269) (lf 1044933529370951694) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007368016167116) (lf 5903624714399380570126) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5570256915) (lf 3219847) (lf 140749300564016) (lf 5570256915)) (node (lf 2023609) (lf 1080981569856520236) (lf 2023609) (lf 2023609)) (node (lf 6510256153) (lf 15839158380) (lf 6510256153) (lf 6510256153)) (node (lf 8121131093) (lf 8707655914397899292686) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832328845) (lf 1144021519279570988) (lf 8781695110963702595632) (lf 14832328845)) (node (lf 139100905971885) (lf 1080969476167958586) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010329693) (lf 1062977067421630568) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719085) (lf 792714902841458708) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1008911880453079192) (lf 1135014321366990912) (lf 1071986461069115472) (lf 1008911880453079192)) (node (lf 1630279) (lf 1080989269122383956) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 8191093036038052151308) (lf 131407143526599) (lf 131407143526599)) (node (lf 141303956250817) (lf 990876586591420442) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 127554355527716) (lf 2483134469)) (node (lf 131403519221903) (lf 8265105198911463276568) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966972559) (lf 1112479278249050138) (lf 14966972559) (lf 14966972559)) (node (lf 140203907735783) (lf 6936669404126758780942) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12147925139) (lf 878307490654584856) (lf 15972810820) (lf 12147925139)) (node (lf 8120705081) (lf 9150422825756193669166) (lf 8120705081) (lf 8120705081)) (node (lf 16846135515) (lf 1044933531652653104) (lf 16846135515) (lf 16846135515)) (node (lf 9298276040562678857908) (lf 8191246159524894654478) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 990895282853150860) (lf 1116988374428614702) (lf 990900775847247940) (lf 990895282853150860)) (node (lf 17114341567) (lf 8412670166292385923136) (lf 17114341567) (lf 17114341567)) (node (lf 70925010214945) (lf 8707502790911056789516) (lf 70925010214945) (lf 70925010214945)) (node (lf 2089087) (lf 891794095449096212) (lf 2089087) (lf 2089087))) (node (node (lf 11611185315) (lf 1008922877850550356) (lf 11611185315) (lf 11611185315)) (node (lf 4899528773) (lf 9298276029010826690656) (lf 4899528773) (lf 4899528773)) (node (lf 15638257893) (lf 6936768482219049484300) (lf 15638257893) (lf 15638257893)) (node (lf 3195149) (lf 6493992592248802672672) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253511) (lf 3244383) (lf 1062939679261229092) (lf 1253511)) (node (lf 132503030849709) (lf 9298167906335885885470) (lf 132503030849709) (lf 132503030849709)) (node (lf 6241820693) (lf 1112519960582537248) (lf 6241820693) (lf 6241820693)) (node (lf 132507192074417) (lf 8560009904213916385294) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671546503) (lf 878304192522305566) (lf 140752253354076) (lf 10671546503)) (node (lf 138001528610971) (lf 1117024660661141550) (lf 138001528610971) (lf 138001528610971)) (node (lf 14832853205) (lf 120958292295748) (lf 14832853205) (lf 14832853205)) (node (lf 1121531563521933496) (lf 8707908115977032499214) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122608365609119) (lf 131953476067380) (lf 1071984262045827140) (lf 122608365609119)) (node (lf 96718788228421268288176160) (lf 8265096218100487585864) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15772442787) (lf 9445399575458545303564) (lf 15772442787) (lf 15772442787)) (node (lf 9445881518900173848766) (lf 8781713109969049321492) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11745419399) (lf 1117010368419266646) (lf 11745419399) (lf 11745419399)) (node (lf 876623) (lf 1112479277309526028) (lf 876623) (lf 876623)) (node (lf 1925227) (lf 990868890010025996) (lf 1925227) (lf 1925227)) (node (lf 3326235) (lf 122056528871456) (lf 3326235) (lf 3326235)))) (node (node (node (lf 927828394254614662) (lf 3260781) (lf 9445723847825856102436) (lf 927828394254614662)) (node (lf 93091568025198314593337380) (lf 8265006130714777223212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951430) (lf 1071955128611618852) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007267) (lf 103363622961166) (lf 2007267) (lf 2007267))) (node (node (lf 10404368998033136959498) (lf 878304193461829676) (lf 8117459201921619902512) (lf 10404368998033136959498)) (node (lf 68723570810925) (lf 8265042163909842763828) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025195679) (lf 120958292295760) (lf 123710025195679) (lf 123710025195679)) (node (lf 2072701) (lf 6493992585651732906004) (lf 2072701) (lf 2072701))) (node (node (lf 4362346527) (lf 1116999922454822970) (lf 8781695123058330501190) (lf 4362346527)) (node (lf 9445602264933595545760) (lf 1080990367828721736) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 130307766132901) (lf 720652910756888588) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304359002353) (lf 108861986488346) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 26941055082509) (lf 131956697751652) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925339) (lf 1112518859728715788) (lf 1925339) (lf 1925339)) (node (lf 13429720636300764741676) (lf 1062926485121794060) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3506485) (lf 990879885126303776) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 9445723845626832846880) (lf 77978150488493595035746308)) (node (lf 1062952877965025420) (lf 6641602569237720039448) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449747535) (lf 12013699092) (lf 7449747535) (lf 7449747535)) (node (lf 9298226494919463764140) (lf 6936642382528994508814) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10403111059) (lf 3539325) (lf 120958896275516) (lf 10403111059)) (node (lf 1564839) (lf 9298167914032467279916) (lf 1564839) (lf 1564839)) (node (lf 8120967241) (lf 16577839214) (lf 8120967241) (lf 8120967241)) (node (lf 8389566517) (lf 8117414147233648443406) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832378005) (lf 878307492130979886) (lf 1044938474622844988) (lf 14832378005)) (node (lf 1564735) (lf 9371846811632964010042) (lf 1564735) (lf 1564735)) (node (lf 6510338081) (lf 5682236762817187397644) (lf 6510338081) (lf 6510338081)) (node (lf 141304224653501) (lf 8191147083631627206676) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15235063971) (lf 963880284506996808) (lf 9445732885811436437596) (lf 15235063971)) (node (lf 56630687948871) (lf 9298276022413756923988) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076843046387410583718) (lf 9445471633052583362572) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9482770506747171700928) (lf 990876586591518746) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 4630814725) (lf 3293521) (lf 792723698934480932) (lf 4630814725)) (node (lf 1071961176731410598) (lf 9150593950447406153752) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6510223433) (lf 98416626106394) (lf 6510223433) (lf 6510223433)) (node (lf 132507191861423) (lf 8117261024846317568014) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 117110136316053) (lf 1008889888743620632) (lf 129755660517446) (lf 117110136316053)) (node (lf 12416622745) (lf 7822320302841473335342) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 103366106054716) (lf 14967070875) (lf 14967070875)) (node (lf 974935) (lf 999877188910710798) (lf 974935) (lf 974935))) (node (node (lf 52229017165839) (lf 1144021519413788718) (lf 120952453726276) (lf 52229017165839)) (node (lf 12819226783) (lf 9298122889031309770816) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474209) (lf 6051198665889813790732) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457101795695841518534718) (lf 990873288056635412) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15369347237) (lf 131955623100427) (lf 15369347237) (lf 15369347237)) (node (lf 7047028807) (lf 1135039062794535012) (lf 7047028807) (lf 7047028807)) (node (lf 15638257865) (lf 8117360102938608271372) (lf 15638257865) (lf 15638257865)) (node (lf 3326221) (lf 738678305187987488) (lf 3326221) (lf 3326221)))) (node (node (node (lf 106507) (lf 3424613) (lf 8560181053094384680996) (lf 106507)) (node (lf 12953460909) (lf 9371729710346070769708) (lf 12953460909) (lf 12953460909)) (node (lf 134705007206549) (lf 1112485875990003748) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419347121) (lf 90169483231246) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1253401) (lf 963857191004717086) (lf 129757942218856) (lf 1253401)) (node (lf 1126003273486450842) (lf 7822257255745224917044) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16980386013) (lf 135805524607044) (lf 16980386013) (lf 16980386013)) (node (lf 8389615707) (lf 6493947549655459119124) (lf 8389615707) (lf 8389615707))) (node (node (lf 122606218076303) (lf 1144021519816441908) (lf 1044943972181082182) (lf 122606218076303)) (node (lf 106115691323553) (lf 9298113886230101524552) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930430971973) (lf 6493947545257412608012) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023841377) (lf 720660608143589402) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1908903) (lf 1026943873429831776) (lf 1908903) (lf 1908903)) (node (lf 99740291233317385855844362) (lf 1112485874379390988) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 16040960235) (lf 1071933684510654476) (lf 16040960235) (lf 16040960235)) (node (lf 3227941) (lf 140748226822176) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2214715405) (lf 3285391) (lf 8781713118765142343716) (lf 2214715405)) (node (lf 134702859460773) (lf 9371810775139363586092) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798001593970114710) (lf 12617932860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023651) (lf 120955809267726) (lf 2023651) (lf 2023651))) (node (node (lf 14698143899) (lf 954870334929666092) (lf 990888681219424304) (lf 14698143899)) (node (lf 12685107381) (lf 8265096207105371308084) (lf 12685107381) (lf 12685107381)) (node (lf 140202699612375) (lf 127555362160720) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889361469) (lf 8117306064141126238228) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6510092321) (lf 900827140743299136) (lf 999920069864292432) (lf 6510092321)) (node (lf 1597507) (lf 1144046260170244168) (lf 1597507) (lf 1597507)) (node (lf 1062977070778040484) (lf 8191075021639542636556) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 141304358969569) (lf 129752707727386) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 59926672416781) (lf 131956831969382) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448837) (lf 806229005224329230) (lf 5436448837) (lf 5436448837)) (node (lf 139104396091627) (lf 8560280119092047478796) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391803) (lf 891800692518862880) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 8781713116566119088160) (lf 1204363)) (node (lf 61027123601455) (lf 7084360455804573614104) (lf 61027123601455) (lf 61027123601455)) (node (lf 5302181903) (lf 98416223354900) (lf 5302181903) (lf 5302181903)) (node (lf 69826438291503) (lf 8117234003248553295886) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 3441023) (lf 130854501072956) (lf 1220629)) (node (lf 2023591) (lf 1117024660526923820) (lf 2023591) (lf 2023591)) (node (lf 12691792315561036808216) (lf 135801497747504) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 16712114389) (lf 990869989521653774) (lf 16712114389) (lf 16712114389))) (node (node (lf 12684796045) (lf 963865987097739310) (lf 8117459208518689669180) (lf 12684796045)) (node (lf 8523358271) (lf 1117024661466447930) (lf 8523358271) (lf 8523358271)) (node (lf 6510321745) (lf 6493893502061884063756) (lf 6510321745) (lf 6510321745)) (node (lf 139104664395965) (lf 846758098370002964) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 55528894341157) (lf 131954818703432) (lf 8781713149551467921500) (lf 55528894341157)) (node (lf 127008023060679) (lf 9150621006130030886998) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755045) (lf 108861046964236) (lf 66527500755045) (lf 66527500755045)) (node (lf 9482761497348356702400) (lf 1071941381092147226) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1237127) (lf 3178845) (lf 8191147092427720228900) (lf 1237127)) (node (lf 1071961176664227982) (lf 8264952079822667284510) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916691) (lf 12013797408) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017742) (lf 87970459942926) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080579607) (lf 131954482806808) (lf 15570108496) (lf 2080579607)) (node (lf 16711688377) (lf 8265096203806836424750) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 1112510066856788028) (lf 1810525) (lf 1810525)) (node (lf 2023639) (lf 1152999578523009038) (lf 2023639) (lf 2023639))) (node (node (lf 88521357615255) (lf 878307492533633076) (lf 130849266335812) (lf 88521357615255)) (node (lf 1581121) (lf 9371954901322555981888) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 666609715228344332) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358887615) (lf 1071938082557263892) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1368103) (lf 1144030866671910996) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 1144052859924365436) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899593) (lf 8781442889593360089100) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293461) (lf 8707601881097975398432) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1171595) (lf 3408231) (lf 1044925280483409956) (lf 1171595)) (node (lf 1080969475564880044) (lf 8264952087519248678956) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 134154714497172) (lf 891811143516471332) (lf 134154714497172) (lf 134154714497172)) (node (lf 1153054011731837104) (lf 7305649321597894688782) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805780631) (lf 1026927928028200990) (lf 891809487940780080) (lf 10805780631)) (node (lf 35738222026797) (lf 7822284277342989189172) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701911) (lf 108863664291910) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980599019) (lf 87970862596116) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191075032088930599054) (lf 954870335869190202) (lf 8191345269503022563398) (lf 8191075032088930599054)) (node (lf 141300197728441) (lf 9150548940839411433544) (lf 141300197728441) (lf 141300197728441)) (node (lf 107598678076773038304280644) (lf 8191048000041778364428) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023611969) (lf 738675006653104154) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15637880997) (lf 1117015862219309152) (lf 15637880997) (lf 15637880997)) (node (lf 1925325) (lf 1112497969007476748) (lf 1925325) (lf 1925325)) (node (lf 1941613) (lf 8191246158425383026700) (lf 1941613) (lf 1941613)) (node (lf 3408175) (lf 8191147090228696973344) (lf 3408175) (lf 3408175)))) (node (node (node (lf 5436088335) (lf 3252619) (lf 11811717168) (lf 5436088335)) (node (lf 9002839869819446395028) (lf 8486403088396713525292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167513) (lf 1466448) (lf 5839167513) (lf 5839167513)) (node (lf 2056371) (lf 130851414065166) (lf 2056371) (lf 2056371))) (node (node (lf 10805797013) (lf 1008913530458210348) (lf 1071953475720052784) (lf 10805797013)) (node (lf 16980091067) (lf 1080987067951611956) (lf 16980091067) (lf 16980091067)) (node (lf 8265145767599913156766) (lf 140749501890640) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792889672121417788) (lf 103364025614356) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15100813471) (lf 1008913531800387648) (lf 1153042459476590672) (lf 15100813471)) (node (lf 1728707) (lf 1080981572540874836) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 9445453618654073847820) (lf 1892455) (lf 1892455)) (node (lf 141304358772929) (lf 7305703371390492999706) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 59927477723149) (lf 136355549110392) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241755205) (lf 806241099852414990) (lf 6241755205) (lf 6241755205)) (node (lf 132507057823917) (lf 8560289126291302236172) (lf 132507057823917) (lf 132507057823917)) (node (lf 3326269) (lf 8707755003485306273824) (lf 3326269) (lf 3326269)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 1044923081460154400) (lf 155653)) (node (lf 103915460010125) (lf 139654084452478) (lf 103915460010125) (lf 103915460010125)) (node (lf 7315496973) (lf 98415820800014) (lf 7315496973) (lf 7315496973)) (node (lf 139104127590573) (lf 8781695091172493295628) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5436219425) (lf 3473785) (lf 127555160834096) (lf 5436219425)) (node (lf 1564857) (lf 8412670155297269645356) (lf 1564857) (lf 1564857)) (node (lf 5839069209) (lf 16577708126) (lf 5839069209) (lf 5839069209)) (node (lf 2007157) (lf 8117360104038119899150) (lf 2007157) (lf 2007157))) (node (node (lf 12684845205) (lf 1116999921515298860) (lf 8560289146082511536176) (lf 12684845205)) (node (lf 139101174472877) (lf 7822284280641524072506) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843297) (lf 1153042462899437660) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 129752305074196) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15100813465) (lf 1116998270033264704) (lf 1062977062656868432) (lf 15100813465)) (node (lf 97926681079912863791333380) (lf 9150593983432754987092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643271) (lf 7305649320498383061004) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224686273) (lf 8707655920994969059354) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1597603) (lf 3260747) (lf 11006509092) (lf 1597603)) (node (lf 131403519221927) (lf 8265096191712208519192) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040714439) (lf 1062947928283119636) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090855) (lf 6051225688587089690638) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10182981059645083369476) (lf 878288798956634136) (lf 14898937924) (lf 10182981059645083369476)) (node (lf 3825639449) (lf 7822230230848925761582) (lf 3825639449) (lf 3825639449)) (node (lf 6376087579) (lf 990890336124108848) (lf 6376087579) (lf 6376087579)) (node (lf 16443547861) (lf 1152999578522910734) (lf 16443547861) (lf 16443547861))) (node (node (lf 990895282853200020) (lf 1035935128356700206) (lf 8560280145480326545468) (lf 990895282853200020)) (node (lf 12953575611) (lf 1080973874617188416) (lf 12953575611) (lf 12953575611)) (node (lf 70925010313249) (lf 8117206980551277395980) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445872513899808129212) (lf 990873288056537108) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10773348927598900822020) (lf 963886881576763476) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486466157489704943750) (lf 1117024664016584800) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621361843598311496) (lf 129751768203276) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3547567) (lf 8781713113267584204826) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3342685) (lf 8707709969688055742500) (lf 13355835527)) (node (lf 4362477613) (lf 9371846796239801221150) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 98417028759584) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 720654011073822734) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14429659287) (lf 878296495940796446) (lf 127558113624156) (lf 14429659287)) (node (lf 11585104751533025091634) (lf 9298167915131978907694) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12839492374438441861196) (lf 135802974158916) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1153058410315284712) (lf 9445723835731228196878) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122606352326807) (lf 1008913530995081268) (lf 1153042459476590660) (lf 122606352326807)) (node (lf 96716463925156082222497824) (lf 1117024661869101120) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15369789603) (lf 8559955859918876213260) (lf 15369789603) (lf 15369789603)) (node (lf 9445881521099734106334) (lf 8781650059574266019860) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1892519) (lf 1035945575126450262) (lf 1892519) (lf 1892519)) (node (lf 876621) (lf 1112470481216372748) (lf 876621) (lf 876621)) (node (lf 16175145161) (lf 8781496932788888633356) (lf 16175145161) (lf 16175145161)) (node (lf 3244315) (lf 108862389141536) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1171471) (lf 3178861) (lf 8560280132286187012132) (lf 1171471)) (node (lf 1466531) (lf 8264979109117012951084) (lf 1466531) (lf 1466531)) (node (lf 122609976631495) (lf 1112510065246175268) (lf 122609976631495) (lf 122609976631495)) (node (lf 111830139851395718072385586) (lf 8707601871202370748430) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269787) (lf 1144021518340046878) (lf 1062946276330995760) (lf 1269787)) (node (lf 35738221977645) (lf 9150449850652492824628) (lf 35738221977645) (lf 35738221977645)) (node (lf 105784551419033653416149022) (lf 1112516664597741638) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816699) (lf 8707583860102396117012) (lf 17114816699) (lf 17114816699))) (node (node (lf 1318945) (lf 131953878720570) (lf 8707863110767084290118) (lf 1318945)) (node (lf 141300197630113) (lf 8486529204579442917448) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108474425509) (lf 87970325725196) (lf 128108474425509) (lf 128108474425509)) (node (lf 14167680482238421270592) (lf 96767358402586) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 1044936280432230564) (lf 1144037463741677664) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1695883) (lf 1044933529236733964) (lf 1695883) (lf 1695883)) (node (lf 68726792429613) (lf 990868890010124300) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391797) (lf 7305757417884556427296) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286731) (lf 3227973) (lf 8191345248612301635616) (lf 286731)) (node (lf 846773498580074636) (lf 1144050657881211000) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 1071955127135223822) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167084) (lf 6051198666989325418510) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10134659219) (lf 3391869) (lf 12617023548) (lf 10134659219)) (node (lf 1564851) (lf 8412724198492798189612) (lf 1564851) (lf 1564851)) (node (lf 8120868937) (lf 16577822828) (lf 8120868937) (lf 8120868937)) (node (lf 8121131061) (lf 8781442890692871716878) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832607387) (lf 878300895061114926) (lf 8781713125362212110384) (lf 14832607387)) (node (lf 16980091061) (lf 9150449853951027707962) (lf 16980091061) (lf 16980091061)) (node (lf 53332690051105) (lf 1112518865902731368) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224719069) (lf 7305703368091958116372) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1335331) (lf 1144019867797536832) (lf 1153052355081388112) (lf 1335331)) (node (lf 56630151028807) (lf 9298185950421209350228) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 8560027917512914272268) (lf 131407143297191) (lf 131407143297191)) (node (lf 141303956119745) (lf 1153006175592677402) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4630618117) (lf 3211601) (lf 129753378816036) (lf 4630618117)) (node (lf 131403384938639) (lf 1080981568514342936) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040714383) (lf 16577151002) (lf 16040714383) (lf 16040714383)) (node (lf 132507192058031) (lf 693632412504244238) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14295408787) (lf 900827138058944536) (lf 17180917828) (lf 14295408787)) (node (lf 8120639513) (lf 1080969475362652206) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 1112516663121346608) (lf 14832853147) (lf 14832853147)) (node (lf 991351) (lf 8707754993589701623822) (lf 991351) (lf 991351))) (node (node (lf 1302559) (lf 1116999921649516590) (lf 1044943972181000260) (lf 1302559)) (node (lf 12819325103) (lf 1080980471687053376) (lf 12819325103) (lf 12819325103)) (node (lf 141302345490653) (lf 8781289767206029213708) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023726687) (lf 8117459186528457113620) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 12148056227) (lf 1026937269984591883) (lf 12148056227) (lf 12148056227)) (node (lf 57729259987013) (lf 9372063005305799114848) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145191) (lf 792710504794947596) (lf 16175145191) (lf 16175145191)) (node (lf 3244301) (lf 6936714450018637217824) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646727) (lf 3277151) (lf 1071946878650187812) (lf 1646727)) (node (lf 12953460911) (lf 1080990365010149406) (lf 12953460911) (lf 12953460911)) (node (lf 5704818709) (lf 12013830180) (lf 5704818709) (lf 5704818709)) (node (lf 141303419363505) (lf 8707583856803861233678) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14429708439) (lf 878307491057238046) (lf 127558247841886) (lf 14429708439)) (node (lf 855787295844221082) (lf 1135039059170656302) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16980353243) (lf 135804584968260) (lf 16980353243) (lf 16980353243)) (node (lf 1153058410315186360) (lf 8781695092272004923406) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 87421577519247) (lf 131954483036212) (lf 1153049056546455620) (lf 87421577519247)) (node (lf 96718788228421268019740704) (lf 8412670170690432434248) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8634112179769926238370) (lf 5903651734897633214476) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9408965512754617893054) (lf 9445804903823055896596) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15503581351) (lf 1135024766928781398) (lf 15503581351) (lf 15503581351)) (node (lf 647179) (lf 12013633548) (lf 647179) (lf 647179)) (node (lf 7449976939) (lf 999876089398984716) (lf 7449976939) (lf 7449976939)) (node (lf 3440927) (lf 127554087092256) (lf 3440927) (lf 3440927)))) (node (node (node (lf 927837190347636870) (lf 3309933) (lf 8707863092075386617892) (lf 927837190347636870)) (node (lf 93091568025198314593337364) (lf 1080969475228434476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951382) (lf 1153019921904435236) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007251) (lf 9530015758) (lf 2007251) (lf 2007251))) (node (node (lf 10404369013426299748362) (lf 864785695783780396) (lf 8191246178216592326704) (lf 10404369013426299748362)) (node (lf 11658900736126696718380) (lf 8412616116499787612212) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 140202833862871) (lf 135804450734160) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889607277) (lf 6936714443421567451156) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 6509830175) (lf 1135009370007896122) (lf 9445777909713082318918) (lf 6509830175)) (node (lf 9445602264933595480224) (lf 9371981927318366765128) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 134706081079461) (lf 7305631306099873546252) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304359002337) (lf 10335420442) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 59926672416805) (lf 1117018065000661092) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794187) (lf 1153019920293822476) (lf 1794187) (lf 1794187)) (node (lf 13429788191944845393964) (lf 1071933684510752780) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3522869) (lf 1044923081460056096) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 8781650066171335786528) (lf 1138823)) (node (lf 1062952877763625100) (lf 8264916047727113371672) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465167) (lf 16577101844) (lf 5436465167) (lf 5436465167)) (node (lf 9298240007367613317292) (lf 666610814739972110) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161207443) (lf 3359103) (lf 122058407919676) (lf 14161207443)) (node (lf 1564823) (lf 1080989266438029356) (lf 1564823) (lf 1564823)) (node (lf 6510157849) (lf 17181335680) (lf 6510157849) (lf 6510157849)) (node (lf 7852564533) (lf 8781496933888400261134) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684894349) (lf 900827139535339566) (lf 1071960072789721148) (lf 12684894349)) (node (lf 4362592315) (lf 8265096210403906191418) (lf 4362592315) (lf 4362592315)) (node (lf 70925010329681) (lf 5903597691702104670220) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224522429) (lf 8560081965106489327636) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1017911383462019235) (lf 1008916280780783688) (lf 8707908158857985982556) (lf 1017911383462019235)) (node (lf 98531217821735768226848834) (lf 1080987070233313366) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870068535266164902) (lf 96766418878476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9482770506747171569856) (lf 999883785980477466) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1105927) (lf 3211609) (lf 7305703376888051138596) (lf 1105927)) (node (lf 1071953480082833550) (lf 1080989265095852056) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12396644407632502292552) (lf 990890334647713818) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 131407411994799) (lf 8781343811501069385742) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14295670933) (lf 1008913529116033048) (lf 130855172161606) (lf 14295670933)) (node (lf 16711622837) (lf 8265042160611307880494) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 891816092325429308) (lf 14698569883) (lf 14698569883)) (node (lf 2040055) (lf 1044913185855504398) (lf 2040055) (lf 2040055))) (node (node (lf 52228882915343) (lf 837768496066019380) (lf 122052099571780) (lf 52228882915343)) (node (lf 17114325167) (lf 1080987068756918336) (lf 17114325167) (lf 17114325167)) (node (lf 140752589668572) (lf 81373255860236) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358985967) (lf 999880487445594132) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15369412773) (lf 131955624009812) (lf 15369412773) (lf 15369412773)) (node (lf 5436416069) (lf 1144046262183510118) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803301) (lf 8191147079233580695564) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178773) (lf 8117306070738196004896) (lf 3178773) (lf 3178773)))) (node (node (node (lf 122891) (lf 3457381) (lf 8707755005684329529380) (lf 122891)) (node (lf 16174686381) (lf 6862999537914772619308) (lf 16174686381) (lf 16174686381)) (node (lf 134155184283858) (lf 846775147242684452) (lf 134155184283858) (lf 134155184283858)) (node (lf 141303419314353) (lf 6493992582353198022670) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2214797333) (lf 963877533244899358) (lf 130857722298476) (lf 2214797333)) (node (lf 1126004372998078618) (lf 8264979113515059462196) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353237) (lf 130853897093188) (lf 16980353237) (lf 16980353237)) (node (lf 8389615675) (lf 693635711844433940) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218043535) (lf 864793392365174842) (lf 1062958370958999622) (lf 122606218043535)) (node (lf 141300197744817) (lf 9371900862525073948744) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930430971941) (lf 693631312992616460) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023841345) (lf 8781370839695903424538) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1450149) (lf 1035951072684589152) (lf 1450149) (lf 1450149)) (node (lf 1695949) (lf 846775145632071692) (lf 1695949) (lf 1695949)) (node (lf 15906726115) (lf 1152998479011282956) (lf 15906726115) (lf 15906726115)) (node (lf 3260709) (lf 792721499911225376) (lf 3260709) (lf 3260709)))) (node (node (node (lf 3288457229) (lf 3309935) (lf 9445795905419894161444) (lf 3288457229)) (node (lf 6936804533563976614036) (lf 7822320301741961707564) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510272597) (lf 1466436) (lf 6510272597) (lf 6510272597)) (node (lf 2023635) (lf 122055320911886) (lf 2023635) (lf 2023635))) (node (node (lf 12550627475) (lf 963864887586111532) (lf 999895880608383024) (lf 12550627475)) (node (lf 139100906021045) (lf 8412670159695316156468) (lf 139100906021045) (lf 139100906021045)) (node (lf 122610245099679) (lf 135805256138832) (lf 122610245099679) (lf 122610245099679)) (node (lf 68726792364093) (lf 8707601874500905631764) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10625756967207516225560) (lf 954870336271843392) (lf 1044956066809086032) (lf 10625756967207516225560)) (node (lf 565315) (lf 9372062992111659581512) (lf 565315) (lf 565315)) (node (lf 1099005867797004452) (lf 8560009903114404757516) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 141304358969537) (lf 130852219371546) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 33538124849165) (lf 1117019164512288870) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241787981) (lf 806234502782550030) (lf 6241787981) (lf 6241787981)) (node (lf 139104127639725) (lf 8707854071681992327180) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440955) (lf 8117459193125526880288) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 96768029491236) (lf 1335435)) (node (lf 61026184060943) (lf 7084387477402337886232) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449862223) (lf 135799618699284) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538450182222) (lf 8191020979543525720078) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 46732801155093) (lf 3539327) (lf 140750105870396) (lf 46732801155093)) (node (lf 2023575) (lf 1144046258291195948) (lf 2023575) (lf 2023575)) (node (lf 12691900407449651839000) (lf 891811144321777712) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 16712114357) (lf 999877188910612494) (lf 16712114357) (lf 16712114357))) (node (node (lf 14832279693) (lf 963877534318641198) (lf 8191246184813662093372) (lf 14832279693)) (node (lf 4228341807) (lf 1135039059975962682) (lf 4228341807) (lf 4228341807)) (node (lf 8657838173) (lf 6936615359831718608908) (lf 8657838173) (lf 8657838173)) (node (lf 139104127525053) (lf 8117414150532183326740) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 55528894275589) (lf 1117002671837872200) (lf 9445804943405474496604) (lf 55528894275589)) (node (lf 127008023044231) (lf 1117024663345496150) (lf 127008023044231) (lf 127008023044231)) (node (lf 57731273498697) (lf 9395896332) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162371) (lf 1153006175592775706) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1368199) (lf 3195229) (lf 8560081973902582349860) (lf 1368199)) (node (lf 1450033) (lf 7084387480700872769566) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 16577200160) (lf 14698602707) (lf 14698602707)) (node (lf 8855513644349823500462) (lf 6493974567954688507918) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5838675991) (lf 1116999920173121560) (lf 15838576720) (lf 5838675991)) (node (lf 1515673) (lf 1080980470479093806) (lf 1515673) (lf 1515673)) (node (lf 68725987057755) (lf 999902483382517820) (lf 68725987057755) (lf 68725987057755)) (node (lf 2039929) (lf 8191345238716696985614) (lf 2039929) (lf 2039929))) (node (node (lf 88521357615247) (lf 900827139937992756) (lf 140746078945348) (lf 88521357615247)) (node (lf 35738221944865) (lf 1080989267780206656) (lf 35738221944865) (lf 35738221944865)) (node (lf 140752589668512) (lf 7305577262904345001996) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358756543) (lf 1153002877057892372) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6912598055) (lf 1008923970718318603) (lf 6912598055) (lf 6912598055)) (node (lf 15638012103) (lf 639588116323221516) (lf 15638012103) (lf 15638012103)) (node (lf 16712016101) (lf 846753700323491852) (lf 16712016101) (lf 16712016101)) (node (lf 3326229) (lf 8781388857392947822624) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1269899) (lf 3424615) (lf 1062939679261327396) (lf 1269899)) (node (lf 434227) (lf 1080962878158569516) (lf 434227) (lf 434227)) (node (lf 1098999269653364884) (lf 1112497970618089508) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153054011731804336) (lf 738668409583337486) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10805780629) (lf 131954482855966) (lf 96762392510512) (lf 10805780629)) (node (lf 68723839311931) (lf 7896071253637961613364) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690001951) (lf 135802974240838) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599003) (lf 6493974571253223391252) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140627843104918) (lf 963877535123947578) (lf 8560280150977884684358) (lf 8191210140627843104918)) (node (lf 106115557105825) (lf 9371909869724328706120) (lf 106115557105825) (lf 106115557105825)) (node (lf 107598382910851810972958756) (lf 8559982881516640485388) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70926889590881) (lf 8117306067439661121562) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1908901) (lf 1117015865977405536) (lf 1908901) (lf 1908901)) (node (lf 1679499) (lf 98415686582284) (lf 1679499) (lf 1679499)) (node (lf 68726792478821) (lf 8560181039900245147660) (lf 68726792478821) (lf 68726792478821)) (node (lf 3440943) (lf 8560081971703559094304) (lf 3440943) (lf 3440943)))) (node (node (node (lf 5436219407) (lf 3375481) (lf 108863462883376) (lf 5436219407)) (node (lf 9002857884217955877012) (lf 1080973873275011116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510272585) (lf 2023504) (lf 6510272585) (lf 6510272585)) (node (lf 1859795) (lf 140747018862606) (lf 1859795) (lf 1859795))) (node (node (lf 10805797005) (lf 1026927928967725100) (lf 8191345257408394657840) (lf 10805797005)) (node (lf 106115557138605) (lf 9298167918430513791028) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918371161194654) (lf 140754065293392) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 114852675792886373586534460) (lf 9932668948) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 106113677910169) (lf 1026927930309902400) (lf 1044957166320730192) (lf 106113677910169)) (node (lf 1859779) (lf 9150548947436481200212) (lf 1859779) (lf 1859779)) (node (lf 61029942616135) (lf 90169349013516) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304224751857) (lf 792718202181648410) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 97318390243469) (lf 136355549569144) (lf 97318390243469) (lf 97318390243469)) (node (lf 7315497029) (lf 1112485874513608718) (lf 7315497029) (lf 7315497029)) (node (lf 139104396091597) (lf 8707863078881247084556) (lf 139104396091597) (lf 139104396091597)) (node (lf 3350935) (lf 8781541979780278698016) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 1062937480238071840) (lf 286725)) (node (lf 130304812884133) (lf 1135043454868357240) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906611405) (lf 135799216144398) (lf 15906611405) (lf 15906611405)) (node (lf 130307497500845) (lf 9445777877827245113356) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1204243) (lf 3539321) (lf 129754184122416) (lf 1204243)) (node (lf 1515687) (lf 1080980470344876076) (lf 1515687) (lf 1515687)) (node (lf 8120885273) (lf 15570722920) (lf 8120885273) (lf 8120885273)) (node (lf 8389599349) (lf 8191147080333092323342) (lf 8389599349) (lf 8389599349))) (node (node (lf 14832328853) (lf 1135014320024813612) (lf 8707863098672456384560) (lf 14832328853)) (node (lf 16980123837) (lf 7896071256936496496698) (lf 16980123837) (lf 16980123837)) (node (lf 6510338141) (lf 1153057309057876060) (lf 6510338141) (lf 6510338141)) (node (lf 139105067180221) (lf 130851816718356) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15101075617) (lf 1116999922857476160) (lf 1071984262045827152) (lf 15101075617)) (node (lf 97926681115941660810297348) (lf 9298167936022699835476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777095) (lf 738667310071709708) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224555201) (lf 8781442897289941483546) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 873787397950750854) (lf 3293515) (lf 120957285662756) (lf 873787397950750854)) (node (lf 105015240155279) (lf 9150539907251877609496) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893165199) (lf 1112518860265586708) (lf 13893165199) (lf 13893165199)) (node (lf 140203907735787) (lf 84671925010446) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10182981059645284720644) (lf 878296495538143256) (lf 15570108484) (lf 10182981059645284720644)) (node (lf 8120639541) (lf 8264952088618760306734) (lf 8120639541) (lf 8120639541)) (node (lf 14967087323) (lf 1112510066051481648) (lf 14967087323) (lf 14967087323)) (node (lf 16443547829) (lf 891790796914212878) (lf 16443547829) (lf 16443547829))) (node (node (lf 990895282853200012) (lf 131953073414190) (lf 8781641074365243818044) (lf 990895282853200012)) (node (lf 12953575599) (lf 9371846814931498893376) (lf 12953575599) (lf 12953575599)) (node (lf 8657838161) (lf 8190993956846249820172) (lf 8657838161) (lf 8657838161)) (node (lf 9335178535360133824700) (lf 1044916484390289428) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274414894044026257412) (lf 1008922871206674443) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 1135039062526099552) (lf 1646665) (lf 1646665)) (node (lf 1621361843598295112) (lf 130851279847436) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3383707) (lf 9445804907121590779930) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355901063) (lf 3162463) (lf 90165322743844) (lf 13355901063)) (node (lf 1369129474381430828) (lf 1080980469405351966) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6241820755) (lf 135800424103968) (lf 6241820755) (lf 6241820755)) (node (lf 132507192107185) (lf 8117288046444081840142) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671546515) (lf 878297595452440606) (lf 129757136912476) (lf 10671546515)) (node (lf 94905178124558541550665754) (lf 1080989266572247086) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492372788973043788) (lf 12013142084) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 9445854497302812360888) (lf 8560289127390813863950) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 105014166282383) (lf 1026927929504596020) (lf 1071978764487606340) (lf 105014166282383)) (node (lf 96718788228421268288241712) (lf 1135039060378615872) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15772475619) (lf 8707529812508821061644) (lf 15772475619) (lf 15772475619)) (node (lf 9445881521099734106302) (lf 8707908119275567382548) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11745419427) (lf 131955757334539) (lf 11745419427) (lf 11745419427)) (node (lf 647235) (lf 1112477078286237708) (lf 647235) (lf 647235)) (node (lf 16712016073) (lf 891789696731480076) (lf 16712016073) (lf 16712016073)) (node (lf 3277083) (lf 10738073632) (lf 3277083) (lf 3277083)))) (node (node (node (lf 3154370575) (lf 3195245) (lf 8707854084876131860516) (lf 3154370575)) (node (lf 1466515) (lf 1080966176693501996) (lf 1466515) (lf 1466515)) (node (lf 118211661586583) (lf 1112516662316040228) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023669) (lf 9445471634152094990350) (lf 2023669) (lf 2023669))) (node (node (lf 32437673615379) (lf 878297596391964716) (lf 1071953475719954480) (lf 32437673615379)) (node (lf 68723839311925) (lf 9298023803242437673012) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424664121374) (lf 1062958375723958342) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16846119099) (lf 8781370836397368541204) (lf 16846119099) (lf 16846119099))) (node (node (lf 35736342749209) (lf 131954483085370) (lf 8781650087062056714310) (lf 35736342749209)) (node (lf 7121298999747529801888) (lf 1080989268317077576) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 130307497681061) (lf 6493974566855176880140) (lf 130307497681061) (lf 130307497681061)) (node (lf 14167680481138641207360) (lf 103364428267546) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 1417261) (lf 1035953265466703883) (lf 1417261) (lf 1417261)) (node (lf 1794243) (lf 1112516660705427468) (lf 1794243) (lf 1794243)) (node (lf 13429788191944845590604) (lf 999876089399083020) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3424565) (lf 8117414157129253093408) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286739) (lf 3260741) (lf 8560280130087163756576) (lf 286739)) (node (lf 1062952877965025444) (lf 1144052853146370172) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436465223) (lf 1153057303823384590) (lf 5436465223) (lf 5436465223)) (node (lf 8855504637150434525356) (lf 81373390077966) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10403094675) (lf 3416479) (lf 108864268189756) (lf 10403094675)) (node (lf 1466535) (lf 1080987067414741036) (lf 1466535) (lf 1466535)) (node (lf 5704851481) (lf 15972810803) (lf 5704851481) (lf 5704851481)) (node (lf 8389566565) (lf 846754799835119630) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805747853) (lf 878304193596047406) (lf 891816085010546748) (lf 10805747853)) (node (lf 16980091053) (lf 9298023806540972556346) (lf 16980091053) (lf 16980091053)) (node (lf 6510338129) (lf 1153051258992459884) (lf 6510338129) (lf 6510338129)) (node (lf 141304224719037) (lf 792714903646765076) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2617548835) (lf 1144021520621748288) (lf 8707863122861712195676) (lf 2617548835)) (node (lf 56630687899719) (lf 1117024663211278420) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394310) (lf 8707601870102859120652) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141303419248833) (lf 891797393983979546) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 2483200005) (lf 3244369) (lf 130852890460196) (lf 2483200005)) (node (lf 131404458745999) (lf 9150548914451132366872) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071978770998018190) (lf 846775146571595802) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140203907735759) (lf 7305604285601620901902) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12147957909) (lf 954870333587488792) (lf 13288210502) (lf 12147957909)) (node (lf 12953526453) (lf 9298023799943902789678) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 1062947930162167856) (lf 14967070931) (lf 14967070931)) (node (lf 1040503) (lf 9445624756539425865742) (lf 1040503) (lf 1040503))) (node (node (lf 18144022454287) (lf 1135002772938129454) (lf 1062958370958917700) (lf 18144022454287)) (node (lf 12819325087) (lf 9150539929242110165056) (lf 12819325087) (lf 12819325087)) (node (lf 123710025212065) (lf 9445372553860781031436) (lf 123710025212065) (lf 123710025212065)) (node (lf 115457138711704186634747966) (lf 8707754996888236507156) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15369281699) (lf 1026937276360065108) (lf 15369281699) (lf 15369281699)) (node (lf 5436416071) (lf 9372081019704308629600) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915977) (lf 7305703363693911605260) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260685) (lf 738678304382681120) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646745) (lf 3318163) (lf 891802891542118436) (lf 1646745)) (node (lf 16174686383) (lf 1135039058096914462) (lf 16174686383) (lf 16174686383)) (node (lf 51132995510293) (lf 16577232932) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419347177) (lf 8781370833098833657870) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14429642887) (lf 900827138461597726) (lf 129757271130206) (lf 14429642887)) (node (lf 1126004373065261234) (lf 1144046258425413678) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218709) (lf 127555362160708) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056315) (lf 8781713106670514438158) (lf 2056315) (lf 2056315))) (node (node (lf 122606218076311) (lf 1116999922052169780) (lf 990900775847329862) (lf 122606218076311)) (node (lf 96718788228420168508112928) (lf 1080980472223924296) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1876069) (lf 6051225687487578062860) (lf 1876069) (lf 1876069)) (node (lf 2105473) (lf 6051252716781923729434) (lf 2105473) (lf 2105473))) (node (node (lf 1368229) (lf 1144031962425442390) (lf 1368229) (lf 1368229)) (node (lf 876611) (lf 16577036300) (lf 876611) (lf 876611)) (node (lf 7315742819) (lf 1044912086343778316) (lf 7315742819) (lf 7315742819)) (node (lf 3178785) (lf 129753110380576) (lf 3178785) (lf 3178785)))) (node (node (node (lf 927837191354310794) (lf 3342701) (lf 8781650068370359042084) (lf 927837191354310794)) (node (lf 93091568007182266614972436) (lf 9150449846254446313516) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108003719927611542) (lf 12013928496) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007219) (lf 108861181181966) (lf 2007219) (lf 2007219))) (node (node (lf 10671579283) (lf 878307491996762156) (lf 8560181059691454447664) (lf 10671579283)) (node (lf 106115557187757) (lf 1080973873811882036) (lf 106115557187757) (lf 106115557187757)) (node (lf 123710025162911) (lf 122057803939920) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889492573) (lf 738671707312914452) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 4362346521) (lf 1135014320964337722) (lf 8781713137456840015942) (lf 4362346521)) (node (lf 9445602264933327044768) (lf 1117024662405972040) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1099008067021611234) (lf 720652911562194956) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304359002305) (lf 120956614574106) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 33538393350157) (lf 1135032463510175844) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925259) (lf 1153057303689166860) (lf 1925259) (lf 1925259)) (node (lf 110016824868412175078228012) (lf 1152998479011381260) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3424567) (lf 1062937480237973536) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 9445732852826087604256) (lf 1335431)) (node (lf 8707709976289488437388) (lf 8412490000317058220056) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 1112485874916261908) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 7305577264003856629774) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 3383707) (lf 127555966140476) (lf 14161240211)) (node (lf 2023615) (lf 9150611975841031946284) (lf 2023615) (lf 2023615)) (node (lf 8120967193) (lf 846775148047990832) (lf 8120967193) (lf 8120967193)) (node (lf 16980582645) (lf 891790796243107854) (lf 16980582645) (lf 16980582645))) (node (node (lf 14832377997) (lf 954858787842981934) (lf 1153024867290349628) (lf 14832377997)) (node (lf 4362592303) (lf 1080987068354265146) (lf 4362592303) (lf 4362592303)) (node (lf 53332689952801) (lf 6051171644292049518604) (lf 53332689952801) (lf 53332689952801)) (node (lf 139104664527069) (lf 8707655917696434176020) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1351717) (lf 1026930679290298440) (lf 8781695135152958406748) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 9150593984532266614870) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 103363488743436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9482770506746634698944) (lf 1044919782925271066) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 4764852231) (lf 3227993) (lf 792723699739787300) (lf 4764852231)) (node (lf 1071961176731410574) (lf 8264916051025648255006) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5839167571) (lf 1062947928685772826) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 9445426598155821203470) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087250813074) (lf 1026927927625547800) (lf 14764703824) (lf 954862087250813074)) (node (lf 1581241) (lf 8412616113201252728878) (lf 1581241) (lf 1581241)) (node (lf 16846119067) (lf 1112497972228702268) (lf 16846119067) (lf 16846119067)) (node (lf 2089207) (lf 1062927584633421838) (lf 2089207) (lf 2089207))) (node (node (lf 86441664369572614550798350) (lf 878304193998700596) (lf 127550328799300) (lf 86441664369572614550798350)) (node (lf 17114325151) (lf 9150593972437638709312) (lf 17114325151) (lf 17114325151)) (node (lf 123709958095008) (lf 6493920523659648335884) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304358985951) (lf 1044916484390387732) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 125906229502117) (lf 1117009268907638868) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 1135043461646352504) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388489) (lf 8560081960708442816524) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227925) (lf 8191093047033168429088) (lf 3227925) (lf 3227925)))) (node (node (node (lf 221195) (lf 3539301) (lf 990882084149657636) (lf 221195)) (node (lf 132504104607917) (lf 7084360466799689891884) (lf 132504104607917) (lf 132504104607917)) (node (lf 120960574963860) (lf 98417297096740) (lf 120960574963860) (lf 120960574963860)) (node (lf 9445818464107210014896) (lf 6936714440123032567822) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10330428900450345598996) (lf 1008893187278503966) (lf 846773491532791856) (lf 10330428900450345598996)) (node (lf 1548349) (lf 1080966177230372916) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344076) (lf 135805658841156) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8523833403) (lf 8117261028144852451348) (lf 8523833403) (lf 8523833403))) (node (node (lf 122608365592719) (lf 878307492936286266) (lf 1071965570347958342) (lf 122608365592719)) (node (lf 141300197744801) (lf 8486466154184659615816) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731139018789) (lf 7305604284502109274124) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023808609) (lf 6493992588950267789338) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15637815461) (lf 131956428857440) (lf 15637815461) (lf 15637815461)) (node (lf 1679555) (lf 98415686483980) (lf 1679555) (lf 1679555)) (node (lf 16846266603) (lf 891789697402585100) (lf 16846266603) (lf 16846266603)) (node (lf 3309861) (lf 792721500716531744) (lf 3309861) (lf 3309861)))) (node (node (node (lf 5435940877) (lf 3482023) (lf 9445804912619148918820) (lf 5435940877)) (node (lf 9002857885867424759972) (lf 8265042159511796252716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167561) (lf 2023492) (lf 5839167561) (lf 5839167561)) (node (lf 2056419) (lf 127552879132686) (lf 2056419) (lf 2056419))) (node (node (lf 14698111123) (lf 963877534184423468) (lf 1044931877553176624) (lf 14698111123)) (node (lf 12685107373) (lf 1080980470881746996) (lf 12685107373) (lf 12685107373)) (node (lf 140202699579551) (lf 129754385449040) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852675792889672658419772) (lf 9445471637450629873684) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10805829785) (lf 963877535526600768) (lf 1062970465587003472) (lf 10805829785)) (node (lf 581699) (lf 9372081006510169096264) (lf 581699) (lf 581699)) (node (lf 1099008066820260004) (lf 8707583855704349605900) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304358904033) (lf 140747824168986) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 59927477723173) (lf 1135033563021803622) (lf 59927477723173) (lf 59927477723173)) (node (lf 7315529805) (lf 12013649934) (lf 7315529805) (lf 7315529805)) (node (lf 139104396091621) (lf 8781641047976964751372) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522875) (lf 8191246169420499304480) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597579) (lf 3162443) (lf 103365099356196) (lf 1597579)) (node (lf 11142328850567662002214) (lf 9298023787849274884120) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6375989263) (lf 98416223453204) (lf 6375989263) (lf 6375989263)) (node (lf 13503516619794991923246) (lf 8707529813608332689422) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10182836929063844724740) (lf 3211649) (lf 13288128580) (lf 10182836929063844724740)) (node (lf 9076653869361316282518) (lf 9298276000423524368428) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1794139) (lf 1112497971423395888) (lf 1794139) (lf 1794139)) (node (lf 16980549861) (lf 1044913185855406094) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832607381) (lf 1008901983371526190) (lf 8707755018878469062716) (lf 14832607381)) (node (lf 4228341791) (lf 7822320312737077985344) (lf 4228341791) (lf 4228341791)) (node (lf 6510321697) (lf 639588117464072204) (lf 6510321697) (lf 6510321697)) (node (lf 9445872513900345131228) (lf 8781496937186935144468) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10773132750418740527108) (lf 1135017070347386952) (lf 8781713150650979549278) (lf 10773132750418740527108)) (node (lf 7896134315035445444742) (lf 1144046261109768278) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755017) (lf 120955675049996) (lf 66527500755017) (lf 66527500755017)) (node (lf 3318163) (lf 8707854079378573721626) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1630343) (lf 3244381) (lf 8707655926492527198244) (lf 1630343)) (node (lf 35737416622125) (lf 9298023791147809767454) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 1112485875721568288) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762365821102) (lf 6936696425724523053070) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10268893331) (lf 1135014318682636312) (lf 15972810832) (lf 10268893331)) (node (lf 2039993) (lf 9298113871936450363438) (lf 2039993) (lf 2039993)) (node (lf 68725987057749) (lf 1062952878165819452) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034793) (lf 8560280120191559106574) (lf 8658034793) (lf 8658034793))) (node (node (lf 105014166282395) (lf 954870335466537012) (lf 999920069864292420) (lf 105014166282395)) (node (lf 70922862567473) (lf 9298185939426093072448) (lf 70922862567473) (lf 70922862567473)) (node (lf 140752589652128) (lf 666609716033650700) (lf 140752589652128) (lf 140752589652128)) (node (lf 140204578824415) (lf 8707854076080038838292) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1368227) (lf 1008923973604081750) (lf 1368227) (lf 1368227)) (node (lf 15570903238) (lf 806222408020246540) (lf 15570903238) (lf 15570903238)) (node (lf 15638241481) (lf 7305757406889440149516) (lf 15638241481) (lf 15638241481)) (node (lf 3490073) (lf 96767761055776) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1155085) (lf 3211625) (lf 1071946878650286116) (lf 1155085)) (node (lf 483379) (lf 9297969755648862617644) (lf 483379) (lf 483379)) (node (lf 134155184283796) (lf 98417297195044) (lf 134155184283796) (lf 134155184283796)) (node (lf 1153054011597586608) (lf 8117306060842591354894) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12416393365) (lf 1116999920575774750) (lf 990888681219326000) (lf 12416393365)) (node (lf 33539064504365) (lf 8265006135112823734324) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701855) (lf 990900781685899334) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980598971) (lf 720657308803399700) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140627843104910) (lf 1008913531397734458) (lf 8707854103567829532742) (lf 8191210140627843104910)) (node (lf 141300197728433) (lf 8412724213885960978504) (lf 141300197728433) (lf 141300197728433)) (node (lf 107598678058756990325784612) (lf 8707556834106585333772) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70926889590849) (lf 8560027925209495666714) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1515697) (lf 1135030260728823904) (lf 1515697) (lf 1515697)) (node (lf 1695939) (lf 135799081926668) (lf 1695939) (lf 1695939)) (node (lf 59930565189677) (lf 8707754992490189996044) (lf 59930565189677) (lf 59930565189677)) (node (lf 3211569) (lf 8707655924293503942688) (lf 3211569) (lf 3211569)))) (node (node (node (lf 3288604685) (lf 3408249) (lf 11811815472) (lf 3288604685)) (node (lf 516153) (lf 9298059827641410191404) (lf 516153) (lf 516153)) (node (lf 8120967255) (lf 14765416540) (lf 8120967255) (lf 8120967255)) (node (lf 1859763) (lf 792711604306575374) (lf 1859763) (lf 1859763))) (node (node (lf 12684894363) (lf 1035935128222482476) (lf 8560280138883256778800) (lf 12684894363)) (node (lf 12953559221) (lf 9298185932829023305780) (lf 12953559221) (lf 12953559221)) (node (lf 9371954918371161129118) (lf 1044956071842349148) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224768237) (lf 9932767252) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 123705863954585) (lf 1035935129564659776) (lf 1062971565098647632) (lf 123705863954585)) (node (lf 55531042054213) (lf 8412724220483030745172) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 6493992581253686394892) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224751841) (lf 8117360110635189665818) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 130304007577765) (lf 138554572365948) (lf 130304007577765) (lf 130304007577765)) (node (lf 5167947789) (lf 846775145766289422) (lf 5167947789) (lf 5167947789)) (node (lf 139104396091565) (lf 8781650055176219508748) (lf 139104396091565) (lf 139104396091565)) (node (lf 3375425) (lf 9445624766435030515744) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p37905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ece3fe87b288630f2c1e0841508224b14960812d259e3ab475585ed10ca21ac44488730f8221042188083010a348472181411c5e0f341e483c101d613140448ea9023a385a967d2c108224b3c0a490b0a5a3020c6ed52cf810a3f1241ec88b10794b0696292c0a59b010423752cb90d64b268f084c4a58f129c39c852d09fd4b1684781f121654b0620a840d07960f241e092c10bda21ac43988410862020c0428d6d2586348408b84c51d514b0e20692be9adb390c6b692bd80b24af2960c415081a3ab495fc05b257b00e403552bba2461ce489050738aa6155c83952b990c60e123e3c8730f8d4ade39c84fea56b146c69247038e061c3c34152b38a02210a958c35706c60a7a957c3d707ba4ab61338265004d4aae28d852920194aa60708050a54f146c6f847e1909e1f82952c7390f214a8e95192a50a1e146c8c952a5a54645ec2839182a5471444293851d22e50f961bc91c1053e0e841d181bf07ca108c013843f08d94a8602882bd01c54a7e0a18147053d4a0e202802900c247242f54501909e21b227ec50107c213f2913c3e307d613ea90bc0c908d9283e35b8331244d1d2635b8748940f098405782b304f10b3613182cc931b281c50789890ea22632507c7590ebe283a4ffc9ff13f5057e941815f242e276a414c82907a54a76405882c859b0cbc166529b86560da2364c6b50d9147e635a91f8a5331afc74446cd8d6a1b3294bc0671cd14a5602c805b1cd2365403b907ea527222c43351d58d6a4752948d22904d94a3e16091d4a51b170c940528b86561de41b742c784be0b1a44bc1b30421225644b8894a513016402d9285250f346c0408e82a50b01cc03d8db0a507057c4c252818d6a0afc363527f894a04d4075527d852a0dba93dc18706d949e604480ea9017222c405527781d6472c3d451f98b8e47e293ac0cd24e710e423752718f661ff4409526f908e2224415526d80b648ea402c805100e224a3f3c8830fcd49ae04e826c8fe3225c3f85269838208c414281e492130ccc11848ed91da2422933ce111e1e01dc69b522f8b7248ba932cdcf1d3e01dc89b50ef8b5a498a17ac2f52421240e87b90ef0752438a476c8ed0eb2240a931c1c50b2549864008344a4b70c9c92d525f8ac61a0a911c6b524454976187860ea4470afc911525b8382093411852598d6a16f436352578482365292ac69f0bee1c7a11dc3350c62070411d52538d6a0afc34b85c30d8d49462e187a6a49f19e4391524d866a18f2921c9d713f61d8c4c052338d3e48ca519c2b7065609641b4492f925e28ca91ec5c500a1280e4eb8757140524be91e92428fdb1d7c49747a58f4a1fb2136c25d04d9492e35b86d90e8949261308301055e1a8c13c49ff93fe1d7c4c0524784c61b9416a52458bfe1c92921c98d0ec6278a920c8031103220c440523f8d3e1c8a13ec26104f948f63ab875912f148ee3188234a4731b64390523784c20abc13c52358bfe084a919c5f70e4148c63f2887e82bf057c4ef875f12f1057e3ae87631311056e0ad829502bd48be34f85f70ade19dc38f522d8d461c8a43cc7a510091e9e35a869d056a1b1a332c7a710f21992915c5430b2548a640087e5911e1f92913c6e50e91216644b8858a44b07343168594a4471a5c36352218cf60a7a3dfc0d1053d1e8e3d187bea43f098c35b86e50d0509de130827684f7098413d4a0ba03a421c0fc8d94940f281c5058755130948760fd9078a4370c7490cc6d5058b097c16252178ec2281a11bc6d90e8d08d611a8293046d48560509213901e1ee643987b88e5310e422d427584c209d2392c7290cd21c92908c2630dbe0b4a907c6b50d32289a906c2630599482635a9208a4171a843934a2b8d6a28aa2bcc6b9039215242c845738ae619ac2bc43718892113470d436d86e20a141b65209857e1a6c3655207968a2edc3aa8bb8a40b1a942b748639022168c3cfc79f10c5480e02c82090816018a900c86923ff21ec40651fd85260da241ac2bb0d991f76405888b1069088611082810fba220c3f743a186f20e828fdc6b523f30afc3664a339416276c3ad89848c4f154c5d844f394660a543a5445f8d76189c1f8843d09e61b8c23682950e91115e22b866d08bd47de334867908a907f60fe8062a3eb099c06391c094671adc23686790e8928be0e28594944f0afc3654a25944a289c5178475146547ce059845aa3e30b043664a2b85821b2a512ca23145611e45124a2388fe122451151ef80b601b28f6c1cd0a861642362c6990d8947ae06684f7066e11b433c8748a3d3016c035806d00a2033419982bd2381479e1fe85530bd5479626291e38f5e47864398840a3bf0dd41fe855900660e128eec5d307e1476e40887d7909e1f5a8ecc4af0d05475e25983f0a3ab1a5c36451d38066155c0d151d180a2473e15e81e4902b222440a51c5866e1b648e251cd81b60a7a8e5c8890f814726436884f0f611f4e3d6887b0fa5471e2aa85eaa38b1adc278876d0e91470e0548026a3831ae40e2829ea37f0cc437282d0a37b10b403851bb835e009a8dcc2b90306038a8dbc6b70c7246d60e68596a36707142c851b1838a16cc1cd8592a35f0a8c12e819b05ca09aa8d6c0c508d92e6e35886b317352aae18a8317155546ae02383a4a3530a8c16c8346a34f15042bf51a587de0fa48d1c1ab004d) (ReplayFast.packedGroup 6 0x483e2de920e97371ab45cd487189ce21c4426c873109949de029808924ee0182960c6bf0b4d4aee21283f0a24712ac8915275827e04ec14f481788c60f4c1cb88211116205a939c223053d21d64278874a3e31cb431051c9845618f28dfc03b007a0a7a8b0c38522bf48042f5406d8dea1312021c05b008608b4036515b829a0a7a891c4a90d05447e97084170832460288dc1e3053d445e0ec829e9feb09a40524f538f2e4b643cc47c391161f0a755c021016d32ee0f98d968f57222c3d54cb9997232ec14f4cb786f60fc2436c1e723cd219e88886ef222d217613191be908325ec4c78757130d0f1e01883c9078e0f0422784c7070620364208873101d1f3e37a85ec8f830a141194637816e04a2037c05b00dd0b46131832f05a10e4e1e583c907821bd41c946298d6a47c2037c06b00de0064314443184c60b42167c263059d05d6218841b081e05d4738446f8d7611ba312c88310b905d60ba8431082e103c961814921710f3621c868282eb10c4207817521210e4e96585ec82eb10c420790bd02ea10c41c981f1081e0f2c1e483c1079a17b44358873108242dc28f84c4879b1bd485b43938f9e10c20bac6370f8214f42188637079a14143e7833d0726106c2078eb7081a4af40968153023a3e640ba8f38872710c420d840f1ce210c431b83cd0f8208f41b687cf067a129c20c840f081a203495e812d02a613bc20480590a0a103c206811d09a6219c3788b4713162ccc1f883930c4a2d0a433cf3d02ea3e723e7c40f1f8d1f062188637079a103c20b852d20060cf4433812d0a5a141408e90031e6a457c0baceab01aa1f043e7817490cf105c207841b1d66103495e43cd881e3fd42969123079920368c6865b0de2134c5a346378862203431b840f083639c231bc637082e103c85c46378c6e103c85e463787960f040f8863710da17b4433888b0fbe0cf4206915a90db103c37890c08c6f07c44368419081e10341e583c12016402437885ed10ca22243e08f53094e102402c84ff00de01ac31b8cb690db103c1e6840f22450f361e583c1200e402c6b781f10de217b4436884f0f620f341e08061005a3fa2406c431081e42f421884190836105c207840d07960f040f8880d0bda219444487c12236447c7598eb9258e04b408e8e191d56042c718511f87820f2c0f885ed10ca22243e0911f081e105c206811d1e6a4af40968eab22bf042c7ca511f87820f2c0f885ed10ce222c3ef886511121f04206911f067a456e7218219048d447e20c840f081a40249638f53825a054c7a9811d1d563b8288dc4310836103c7fa911b22393fd620b840f1fe9446e21881f107820f2c40685ed2236103c20692c7025a054c88f912380fe367288fcd6f258a3d4a88dc419081e446a406c4310832106c20b840f081a1bac4068409223e20343758431082e103c85c84090832103c206915f217d447e6038eb31d72129c93a480d901a10c288dd11b1bd9203620d840f101a4476691911980fe3912406c6eb082e103c4068ff59bce01fc801480d83e21064207823d081a0f341e583c9078e0f047fa8ded1b924b1c88c812d02a619246ac8de9075a154c8f3886510d2222443d87c1101a03ac00283849feb07c420c840f047a103488d91190c9201fc7f48ff52009446e03f9008a2331ce48b04fe58a3e130a66fc0c1254132de00c83f08863337c88f84312232104488e915b22361bbc8918cb70a623f928b8c4c31d2320f44164cb799be44642098411223a447c218915b22361bbc95d9123082a3a4402d9121196e10347f2814925ca01ac27e84af25994596433888b105945863cb879105760d9c0ab822f09fe0fac31f515b99be44648ad81171fcb02147f2515fa58e0554939515b99be44640418dbe9fff0a541b34ff78d561a0a7fac3cd07960f0401691e7239201826efc1c1046535b635d80cd08dd1ede43d87b699c31f04444880899bf337c85747cf91121f3a66fcddf0862103420a8413082235b49608ff719be02147fa4cdfa2be0164375814900de01ac021804119be1bd46748ce722de3ffc8b84cdf8292337c670916122c63ffe958822f0a621ce43ca818b05820a7a7fbd15b0dea45927facffb0dea3fd2721c03923dd35b66ef81171bbe10242088413082a017c21886eb081a02147fd8e431ffa3fdc6b686f102aa49cc7ff5275a58e1ce426b927509f149ce253852d0e72135c27c8e178d7649ca6efc4311c2e377c04192e2a5cb052495b515f8de21bcc8af52e3a2aa1bd48a752d180b601ba960cead0dea3aa26efcddf0dea376270bc43125824b8c9688e170dd60f341e483c1094e14bc26b8113020211149728dd71e563e3c014808925d20182972c41525ce4b92974c7a90f5a222443d87c10f6e03b417080a4a5c74b8c968d0af08224b42971d2c125c64b7c973c40d02924afa971d2e30106377a971c41525c64b960418d20a5c710c4378841307b210340a480831bc64adc6f052e1a2ce455c20e9150a2cf104c2089166a5bf375c03a8ea6a56f14c495b52dd8e8613fa314c62907e14b6e39c863ea5b31a5c39352d78dbe0b3a96ac37d0d054b4e15c8366a59f142c2624431886242ba962c3cd07920f04432886d1112213c3e087b101d6001403052c19b3601fc7e2527981be0a7a755c3cd079249e2717c0dd00a1385e0f881ef1bbd)) (q (ReplayFast.packedGroup 6 0x10ac0a4806a8fb31f644375395a2b617349ca53b1905610d29d7c86101f14eb621a93ab903220ba982c14926094ea62c4829ea3a700cc2ab91d323b60e129d3c423074145861ba9160a727174c31f47ef8d4e4e4a30fc61f0fdd4e9622483ab27154e8e36f8430a743476c0d1539fa4e64e760aa806aa73714043f75399885601aa9cbc0330ab20e22971d38b000a4b8a9cac81910414e4e0db8276a7234af41998e4282af10ac0ab92bca7170fec9c58382a71f109c317c03f0c5d4e361fd844f26324e2e40691cca7131bbc29284c8a70f0a9c36051618aa645829acc08900624d649bc87b50786472c075536581124d929c2c6e506621d1a98cc03126314e0e215815325794e06101806287a747841e9532b8f864caa66fccdf00a13f962248fe4a6ff15643ee537d819a11c23eec5cd0bd5126e1c187dd0935446e0e9911aa5c7128c9b2850d23964b8a9bdc41d0f4118be1cf862f074149ce035927323dd4de6226935924260e0a9a2d34500c14dde05093758f7a21129b9c22d045e0a7a9b8c45126854dbe0aa8157053d49ce1999272a6db10fc23751cd8a1a47329b5c09126d311942215367850a05729b2c13126c712940755277885a01aa8adc41924ed05460a8915aa6c30cc437282cea6bf119c221535586f24d529acc44d26b14d76024829ea6b70224050535981aa02828ebc05d23ad4d5e19682388b0f10942c353558ba64aea9a9c7b70f891e763ce80a4a66f1a7499b535188c64d1a9a7c4630afa2d5a9a6c14908564afa9a5c46325d64cfc9a35349885a010c94f92bea3d310b48f45347883215f41ca5345a4e20e129a1c5d726831754341533f903220fa99ec79f0b4d4cee2318396a673448c34185d707e1159602d842d0c86174c2b58564a5ff106497f5337856a1b222b2c56526654cd625a8682a667101c3058cb78e2e1c148918cb70d054cc61968860a65f04b4979531987f64c62996c42d25794cae42484e4a653109c8f75327889a0e0a992c3ad26354c8e0a38143223d4c863858682a63f101c98ec7110c154c6e2ab8384a633113c1c153178f361e6436c874ca62b0cc4372874ca4bf15a492f53138a861642988c3d507c6183a987c06b00820a7a986c5d30c8e183a985c6510ae94c2640787b901494c1e2a7860ea60b10ac27f40ed894603b28e6c4a10985038607091cca60711a406852eb89424baa97fc557075a4bfa980c81510114bfe1c2857d101220541cc481b89ca213440d52fd816a09e297dc6a10e454bc697892f2a5c300c4970443b8876026297cc73909f14bde14f92f5818e032c01352f3811203aa2f0c4010dde17c22efc44f006210042f085df098e203496352f199c24b1a977c80909461e82976c5550b454bae28384c2a3af10a48eb52e9807e009a973c4010dde17b2009c01310512096412883ea5cb034c05052e39076130a970c5eb24024b1a96ec3eb0c7515960c98564a5b30d940c552d788920e0a966c191004d4b2e0148060911712cc44552c7889e0e22962c00f03454ae639c8796a56f036c88f461f90ea187a008d1cb09460044075528389421e82008c0110f4149fe251808901d949de2be8398a3e721d440e51e9845647ba8d4c4a5111d469e212839e8acb15942c1854c8f3b06643ce5167884e011403845878b0e0e8288fc1d103be0a7a65dc427008a01aa42dc85b108e1be2511c375257118be01c91e888bf18bc22f48a180a64a0a447c02924ed22360f88cba80df10b4037488b88524ada444c42925b9220e02b927e90f71aa48f944f38d6e13ca0fec05903f921de24b8a228e631ac48d345818d6216022bfc6b10afd0e0e1ba8382870f0dd41c3438986ea0e221c0c37507010e161ba83848d831ab436046af8d5e1cc2399c6af0e651cbe357872e81db015c076439586ee0e521ccc377073103ae02b80ea84d70974135426f84ba09ba1cbc377072d21ce18a91a880c3014c030486184c64b5a42ad11f10a7103c8b3480788524b1a3fbc8070fed0a0644182808ffb220c42940138ffa004a3fdc7fd0ff51f663fe87d88f971ff43e547bd8ffa1ef240fc88b103d1f4644587d0909f21dc42a4847911e22323f9c88f0fe520e642788a08ff3213c3fc483790e620e2413c87b10c1209643d8836903321ec40c47a191121e823cec8890f39208e444884687a720941e9482190460f4a40fc82107a51fbe41383d28f43207c1e942818fde0a02009c7a100251e763ce8012a587017402d815aa2c30ff48b0528f8d6a4a3a931c6b924c543be35c90eea42f10fc90b42378d6e08da92cc2bf24b1489635c9224a4571ae49154a338ef228ca8f5c6b723d51b1635a86c4906b1ad441a4a278d6a289a8f6c6b923d928be35c8a2e81f3017407c43a586f20e92034c05b00d146f602d91bc80e3016c03851ab86f246aa3a2c6b70e890b5613182d485a7098c169474d8d6e1d323a3c6b70e8d110e1bd84428d971ad436546c78d6a1b1a3a5c6b70e950266133809884f3098413c45938d72164a8dac6b92369165e35c85968b1f1ae42c751af8d2a46ba8d9c6b92365164635c85908b2b1ae42ca43a386f20e8a1cfc379073d15361be854c832b09940ca51b18d7646c2035c05b00d5018e02c8062a35b1aec8d6446b8d7611aa239c6bb08e511b635d846c88e31aec2384043885a010a929c77d24a5) (q (ReplayFast.packedGroup 6 0x53f61058062a9f720540058396a9f34bcc22687c523fe51baa7bc44d272d53d61998232a9e70b0436454f18afa288a7f2c3fb1fc953be22584c2a9db1f1c9b254eb8752477a30fc41d0c3d4bae22492eaa9d3128426254e787e24b561bd92d48413082430954e58d364a02a71c3770942105c3d053a1a7420e12a70c43908d54dee250937aa6630ec48ad42f985f24cc2918d4d124623fd2a39c509282e20eca3952cd86f20124966533b882e4ceaa6fc6d50df1537634785e50daa0b8c37b54db8c2e1cbaa60c32129814f2e0b593caa9b303340b154d7865a08c230ac69b0c295356349826c900b0aac34382dd0daa0d2440286f6a9a7170c8fd51d5857e4752a68c68d04d5533e3518276a99b1e0415d91d4a997019c71d54c983c240aa437d01f10de365aa63c4a3111d531602e94ba858f1b54163526d866a1d2a4b6c7550da21aba4aac32d0c7d24d644a872e9223255449a82e712d91f4e3e981a68fdb27fc4c6926d12221fb44954a038dae1aba4fdca0313f550ce3239432a9870ac435381b504f5530636b84df0d5d52fe34e82b50d9552f615a869d04ed52ee196920ca9731c743084405880a0182410d1ff1041234e26d84df11a552de1bc837b28a54a6e15d8775253552d619980510196337c06f81c1053d52ce065911aa9631a6c51554af8e7a052c27f54ad853208caa55c2bd053d52a6181836ca94f0efc0284765867e1bcc3b254a5827a4cb238dc71b0d05528e25784f8840b081403154a187d21902a4fc427008a32ec1cf949d825a1184272549b856609d2a4cc0851fdd525e0ca8026a9030114419948110ea0f4430e481f87ea207aa4ac03722b5524e74884c4a9230fa4013548f83ea018200bc0170af20e82a46c03f0741522e06985050315522601c81df03a24a7c0345487856209d22c3c0450b0d521604680d9016d520e2b685670d0552062138833105621d441184e709c604b42308071074a08642bd8622a8ff05ec65d547d86c20d7432e5147882610448a353b987b24ee2a3dc2a704dd51e620983f328ef4c6494e93bca8eb0c143925473894251c6200806ca8df0ffca36c02d07050f061e583c103f217aaa35cfe5107620fc8e591ff01d600141c15469870620342605467864e08caa32c0cd08d9518e2b5860ca8c312cc23280970885517e41f91ff07015176389860ca8b73bfc2098f06a6bb011c9ae54599d5606e295dc3792575515e0228427073d515615c836aa8a70314237540588365012a28c71d0e3615baa27c4cf0d421c7a750c4f1066e1d2a731cea11cb2398c2a98e649d433a842ab85591d953a8675085551d3d4e9e23793a708d9513635682ad01760a02a25c46d10ed50ce0ff93c6a8330ff41f98dea980f0ffc1fc8cc694d307bc90e908694c341146dc4a5f951e10cc53e4a55a83236ba2f8c5f114e2297c16c8a688be317c453082e114ad17c616e82e714a902ce0599432844306f411045e98bd20f142f84bc1980e2f0403e8bde980f01d40418c0697a32efc5e854498ab215546e747c78f8e20c2a23c269035151161fe8553076e0e12a21c645278d3286938806097f733840754bd199422fec03b8bd0977f2efc03a808318092efe5ee807d177d51066e4807d1a3d50fe1c2943da3b606a2a1dc563224550e668980891a2150de0648026a86b162c1d254338d5209eaa18cd1100fa34faa17d0d91b7234ac03e8deaa1b3436487c80771d15436604180751d6d40c60fd81f92061411682290d903ea40fa822c1ef03d64112a16c1e91b1d50ae0638026a85336342ac8e02a84f01f46db542581063a22a11d4231bd20fcc6e7542387fe0fe489b542180ea3a62a0fc4110a1e10d2a0ec03127dd506e0f981ed03e236029c3c3eb07b219143054ff58d1a4e1a5cbc7a511252e1620a8e8096fb1ae435b863a96f302247fa47df90161f7a512c5530aaa315a43bca2510ee2de4240847b17092de65be848b172d21de2488877090e2de2a0cc4631b69505e2e684130f41505625180ea903f1284208881ea82700dc1cc40cb8196030402842d18dbe0b42a08c0510382473aa07d1e10991503639684e6a817208c404540986ba096aa03c463280b00dc1cb527fa4fe0294a01c2e1098d500637a84c6a7ff128c97953fd88964baa9fdc42d257d4fe640684c68ff71fec42253f78f9621129fac7a900c14fce1c1880d09854fc609d911ea7df0fcc1c1538188164e029f6c42d1c854fae01c91e8a7d31d2c3a282850cd21b2230ac5c7144d183630683db0c294f9e31681cd0b214f9601392ad038e0a7a36dc6db0dba0fc29f1c3230e5d4f862cd8730a5a308bc0a392d0a7bf0ef401f8586a7bb1e643cb8697144d4f6e36c876d0e3d4f6636b82c6a7af061c17f836aa653011499453d58da21cba348c69105520b9c93553d38ed60cd43188236a7a30c6c1a453cf8cd219b4276846d052a1d229e6c62b0e954f2e18c8348a793199c33a845a940f0c3450342d181e20b42937c411086a49bc27153c78ba618429e2c6d90e914b3e25092cea787129c21483f0a72b0ddc9ca53c18a1210d240ec57d0b461e7c40e53bf866e1d329dec521086912f625e85e6a7771e8443285eca44f0f8c91384f9066e1d1a9dcc3eb0c1d4ede29692f8a76b118497cc42925f14ece8f084c0a683185430786db268121be0fc90988293) (ReplayFast.packedGroup 6 0x4e2e224938a893700c4226849aaaff0214843516f8826103c8b7557d8812018c090820eaadb10ac0ab804110b5456e019931a946306b40d8802710db0f5c031485b83b2073c14f47e188c654ea31ac0c1053d174640a915a8b9f15f45b5458181b20234068418f8072003402d83790716109c31a93bb1c864ab49c783bd031e421c1c584271c8600e41bc805b255a4e3c1de9585031f063c7df83f3210a14a42c091df1022203c8ff850123c220bc21a83c90796479c0f3806308123f9484045818a52154c1f985811022203c8ff850123c220bc21a83c90b9e0f2c43645cf80c610247f290388b030fcca8983811dd6112408e9038831f08641f980851f9a154c7d491df006607b4518881123fe457c8e985010fc21f5c3cf882f0796173c2e885cd031e17a412381a90b4e10d42c0875f05ce1a3428d885aaa674a748ef550b8b9a457aa35d51323be34ca518c033144518d621383f3007200349dd92bd1c8604b4ab68a311fbe18d478b811d2a6644047c28449094651aa31ac529025a109c1f9805b0062544c22680d526b247fc24d8f85105e11840a9953f074a441c8868635271a542c8804a31884e0de4ab292bd2722560421392bd1c8655b4ac59533023a0de4ab2956b077a4e44abe853702ba0a2406c811b06ce55fcabd8a3102de2cd2a99c3792aca016ca99558b884e4af4096958b27063efc77c93591ec9563ea0f958da53a544aac5c3f31df2544cac4d1ff105e507c841558789463f92ab6d56d2b0b02147e75583a53a507aab6c42706f2559495e93912ada56060e78154aadb109c95e83792aca016cab680852afe54ce04792cd2a6555fe2139391257a0de4ab2956b077a0fcc01c805b02ba033406383a5004e06b42bd9485088a3f342a9886390c60e02abec3792aca109c01c86590c5a010c1d29533019a0572abdc517255555b61f980852ada47fc417941f1f9555b6a898edaa7530ef40f193a907414eee9dd8d94aaab104428b8434a22f0cb4119415582aa445aa99c1d902a14eee0428d64a2cf08bc8b34c43884e5552006c00d0d721aec1d380390746310c1d58cdc98871aec35c83a700720e8c1d48c43010a327a3e7c1f10f9d4dfe90b8026993b336c1d68cf29883128c261400d801a310402d8039255a0de41d58cda98830ea49418c9d010a3102941c03900b60de4956462f8b9a4eea2c3c00f014900361da85870c5e0e9c1d5800c834710ac01c9532801b0dd48748dd722aa55ac1fe81dd081a10ac216904f22a2455c0f6937f0b9a068c432800d29ea4a0cab65579a82e20aa3ecc09301f1068e019855926fe1f640d15577a9ea20aa7b5c5cd06ea4dfc43290b129ea3daaabac5010bdd54ee09884a509c9473622791cc8b0f161c31754f580ae54ea2c4c55903da17aa2c3c427074e01141d085890b0e3fe665d94f5265118be31784271ff255ce85d83ad215d55b67c7810b229d3fe61db8ff9010a240a317c62f2ad955c61dc8de8aadb0e9cab6956b2adf37a41d68dd6aadb0e9c1db83a91bba55ae01c92bd296a390a317c3a70c5d55a60428db6aa171024a85528390aa4a0c8a85567889a3bc2ab2c05b00724ab2ab1c32904b555867e390b91dfe4e3485b555f84c209940dc555d83ea4092a93c12b2a4e049aaacc3ff005a55649ced1e300c10106020939caab7415c9c69058aab3128c262555787b20fac30855558d721aec02283a4aaa710e422a55518826553e2938434aa9b1134aa5c06124e20e0aaa2d545205d5526113814700d1551e98c8ce127fd342628485211a1145761db83a922b955160fa909aaa874c64938928e9ffb104c2078ffca02f14242909016aa831ae41d2542b83be07849948227044632ec213837927d600e402d92ad2a360e9435c857928553fe61db83a91ff152e610094b8a673101c99c550d87aa5432a9fc413086954f6208953b894a1e82a9cc4a309423e529cfc42b00724e7aa9bc5230a2e430a8c9c5170a56464aa9ac42b2a67054c03553359046138a25bc4b7266954c601c8e2eaa5f0f64a96c3eb0c2554ae35f849caa5311bc2815527811e03e2a92c3d507c6184aa91c6a704ed548618880ff05a9547e33486770ae95476a8d83a4a61f4a7c987551b8d76033414f551981e20c42a8bc713278947c620e91f0a85700e402d942b223d545634f8574aa271134a0e55118182038a9d0c0332741511e0179446a5e300c4978537980624de2970c40125c1004602b8010900b1d7c402541787ee505aa7bc41327794bfe01992fe8bbf0f442ef54af87fa53da918c3fb25d50a9e1539230a80f14c4a5753d78836501a534c2d714d140c60f99030a43b07cc90e5325855e4f5a981c0332649011e0239302a6ff0ff49bf52c780624b1aa7ec40b29f9534615394d092db0c6c4b654138836504a501c321140551ee346947aa86b1094a1a541987fe50629cbc3fd272d4f6619093d8a5a310b4968528f88064b2a445c1411115457e1fe915f07090ace3bf928e81670acc0594a078d46281aa87c0c51c2d485e35d9216a4b31a6492c550d87c61842a5cc4072971542e25692baaa134a741c25507864e08e2a82c4a109c951be22483ab28dd540e353856ea49b493431d45438a8616ac8d9537f83da4dfaa80c3f308264c94a7fd29d08694adea7f92b700a153fe01d911e981f33f45f78077181d)))) (q (q (ReplayFast.packedGroup 6 0x32ec0e79565028e4c3aaccc1c103c9563621a9581a2ca17a2a7dc32706d13b9ea7d880897c34d345f18d431bb62f846fd803126923b9c6ff5579801a4d341f98dfd2af2363c01995811bea1124ac193eeab1720bca0f5581801a0fccac0882d1016544c0898d46ab034d34a0f8dfcaaff4b449a48289223555e6006934d1bfa2fa45f583f32aee507cac68d46aaef00e406e81cf03b2569c94f8cba8bdf0ff41c292010bdd55b60468026aac3173420c87a0aa7b11349ad549783e21bd4317547386561d2aa07c7fb05d94ed624f93b4a777118c24d52e388c2126a8e1d319089e4056a07880e958f12942734a358b1a0e92102c057040928c62e685ec848f0f44405883d0702177426041558e7e1ba206fc0572a7900360068c7d001a31c40428c3c817f1c9c3c9400d817e41fc05f800d01be40540aa8a3103ba05547e38247146342fcad59024848f091c0aa86590072016c51a8ac723860f541ef80631bbe468c0d990bb064e02a451851c3a95a470a563ceff158e0f549dd92bc958f00c403181e7217645842e690be946b390c1ea803900c601a432c81d90366567c85d8553158d28c62a98a3502de2cf23efc379077d091e2158e4302ae377c0aac24702aa10b49c88043265a00e402d811d03ba56bc1eb92af22360a2406395b7292d0556123815503ba51ca123cfc702aa4cb42169561048e040cacc4247823a4fb410c932d07fa00e402d81032aee031c5189485088a046c84881f1067a4b8c2a983810fbe091a971d17d22ea4b8c7cb5561a77651ceabe9560a777558485d810b0aa6562c060956c82ab3f1c9c1842d2722010c99693bb023a04b41fe8c7b02aa40947b690b703da4e84251800f01d633848ef53bba7063bfc1fe8ffd1ed9126e06a849aa02b02fc6ce4ffd81124de27a7c0012b013b9e2be855307fa288a0c7c0052396505206fd0bd017f00340c793bb2afe02fc06f8fbe840b128ca0b40df817e0fcc1ba820501be3ff4a3980d31dce3d3c7d88fb71f7a5694ad884630a1e507c2e6810b01b220b429b8fb508e226f440f4f4f87e6477cace91ff0b9a20bca0f90149dcf034c1f9837508564e0c95e812d1dce04747a7959d0b9a3f427a7cfbd1e9e3ed402b851b09463d56abc84349dcf56e48ef959d10120f442e691cb1eaa4bcc77355b99e9e3b640189513089a022490a55b187e63ec47db81c71db156967db8fbd2b4a3d3aad5c5cd2b3956962e69585a9ea20aca0f5473807201441df81e30b8e074c06f8205017e55f4a398233295a4e440ab847107aa14dc031820f023655ae22b8876a8e700e402d8e4300d20f541ef812d00c64ab410781510236561206fc205017e10b49968043272204b4a3980d3018230ec14f80df2b0a054cad85473aafa4cb4096842d272255ac021803900b601442e381e328e614dcad295ab018e56dc0ca802707ae56baadbc67d0cd61154a42811b04ed56ae081815cab4b55f4996812d2b0a115c0a6847110ed51ceabe93832b4a561413382610d0219bc3e0c455016d081605f83f300720dd4ad395ab2b6e56e43e094ad01c604748e183d5040a51caa56c295295956e60ab8ddeab6f0fcc01c83751c8601a41ea842b01820814adb80e3023a51ce0818fcb1fa23d447e08fc90942015ca3955b781a6037cad8c3f31f963f1476d81c78a1e071aad5c1dd2ad556a640885010bd155ae21683bf187655aaad3c0512b4707741df53a18ab24e82ac2d57d2b09567e194830306cd3ee62ac85531f715656a7f91de958f2b1c1218b3cab0b3f247a895471db555de21691c38206562a0e3c463093502feacf808507e602fc0e3959b03ba569c8e195772b0a5654416880b23be040cad455778812042c03181e72aed56561f995ab2b09470e99680c102ba040c8e147c1850e1f028e1c3f301c60a140ae810b2b0a20b44058c96838f0214acf80bf0072016c215938302ae010495e8e43025a0774ad895a3046656540e395b703ce018c1eb91c2ab6f4074019855922bd56d617382a6ab671564a8555b18072010cad180df053e4abcad7c0630236083aad1c3f30a52568c20784352b5720b440591df2a263baaad1cf7b26b23c3264bd5131df102fe01c83bf192e02fc2b99411207a4fb432c8b66817f0af401c805b2b460f541ef8063234602a405f80e2ab4700e49c892bd019605740818cde992f0af401c842b0082390c0719411023a325aacfc085007201441df803900a216fc0e9923d03ba016cad195a52b36569c88d95ab265a567aad6c093004d56aeacd83f3029a56a48ef855923fe28d44178171086956a6acd903b206a3d5c28b955508c620ac411953aab4f4e441ea842d00c6079cabb8109041d569621581570082446aad1d2ad18a256862ac89eaab3f08cc034559d806615640f6915eaaef0fcc1ba957723be00cc2ac91ff22be20bc2e69555221155de81d90411eae55542e69576ab37103c20890eca07b15642a9903cab33390cac581c12b2f0a240f255958b9a4222ac2c4352aaa148c87e556d8072102403181b3021604840ec805b27224af4ac58367018e468c45b816f12f932ae2a989ea992f00e402d956d2b0a19bc33d867f255a32ac6528c970ade1c9c2a986f513dd564e2078411216156460d882b1061209d2ac5d39102ba4af2ac2c0392ada4abc102557faafe3f3aac0c8152675) (ReplayFast.packedGroup 6 0x3ad2a85c6b50d6e1e62a0bc1e103aa505ca8581f900ee4092a85c02d07fe01dcae69344a82f0754a0b802d07fe176c0ea81e11cc64d12a0bc1f91ca512f62e6953f097a505a9d8c40f076a0ffc28d94ff28dd463e25b80f8a07b0ed41d58ea6994300b41ff8ca128dd3b9e022839e992f00b426b84452a952a5e2248ee29513456c50bd29d2a7d003600693b1210d0036aee934d001a4ec4ab383b507fe562450b956727620ed464b4a17a7620034ad29561001a4ec4ab395a52bbe0ed41ff802d007238bc50b83bd207a4d1250bc00d2762559cad295df01ba00e4717934d07fe00b402f83bf0b7e078c2e38ee7085a55dc95f85590422050c50b8a9708e2121c5444ee7a69a566c1da918f2082442487891df2742118c773518fa69a0ed42e6950b0ab240ec07d918f1ead578e0408faaabbf02047df55a5ab4a5776ab3800d01025772ad2c0dd2b4957769d88fbeaacf41fc9d8d567276242f2ae8c5812aff11ac3368439290a044413b53f5ab7e4fd2ab3c00d03e657449a6803927620ffcab3957f085a4afc096813d2bba0e9c1d583b91c5e577c9ef95e19e6e3e5c8d4917cabbf0ffc79595c523524542aeec00d2ace07ccaedc3ff2b8300b49a2557fab8207cc01c83ff2afe0e9c1d58e2f2b86413c8ab8f2b0fba4804a5755c183e60ffc016934507560ee4aed557f83e60ffc0168385102214043ee90beaacf57449a68039276200341ff83750aa61564ab383a70756576c82795d920b2109c9948cbb0742417c10c813d0af6173430f8f5aaacf156400695d127625774ae68c5f18c255fc2ac81f307fe00b4ae095672a9557069a6905903e60ffc016837501f657049fa55dd801a07ccae893b107fe00b4ad280dd2a9a3bfaad5c03903b24d341bc8c432aca56aaaedd34d00720764ad281dd01b633d467995ab22a5576682d93df209d1f8628987e0aba34ec4ae88fc6a9d31434a7455d783b24d228f3c5cd23cd57562a983ff005a0eb4a785401889e1284a0054f5882e53d2ae9cf2b075a3cdaae4d5c9230d570682f95c11eb5574603f800cab9f098405b55cd8ab2154c82d55cb98be318488d55c9875a455aae3c1cd0b2956ee34f8576aaef314c6289348aac307e480e53b1810600320e3c1eb20590036ab083a700b600e4abb9561038e00347b5c3ab21d100360e39561001a56ec9d88f6aab8b0eac7c74f6bab8a4d3407e95c707563daaae3c1dd2ae557161d38cf7271e0eac8aa53b1801a56ec9d89560a5e3128c978461f80ae129430f55c3808a109c1d095afa65207347fc4f6b87fa21548ab8f6b209d5586ab081c7001a56ec07e8f6caac30034add95c51976570c1fe811700ae071c1ba81152122571cad790f321f643a422484a30dea558441d84c6ab5f571c0e3800d2b76045484895c51976570c1fe811706ea42dc25186f52b5d571eadd932d2b8b04b40e3800d2b76045c85b9547021e3bfaae1c1c7217957062e695bf883a53d2993c031264d56f629784a7111156ee0e38d9cab5f424402b817503e218bc85f55938b9a4c6490087ce838f0ed40e3557786f24ab49c754a5986e4fde9fb93fea7630e9c01c932d02ee01428c7c41107e60dd4ac24f5d8a123b5e98c880d186d32060968cba986f128c610c44f0985071e00681c7184230dc07e8c81269a0fcc1ba82470a363dc4868820508264ec2640c0fd022e463c1f983751902507c416882b1016477ca898ed700ae1294a0b90c89daf3d7461a95771dad463e08b934d218530de08b8c36a18f00cc21a8f05a53a4fba61bd34d07e6431c8678c8d191611245f0882d1016544c9f78f05006655dc8164c219842421c08b8c37048e420261bd34d210530866108c369e5f54cca0f4c83a2ca10d2610cc21048e045c63f8c21022e3204208804325a20fcc07095a50a1e10d4416880b23be409a610d32d028630841e5959d269a00e4ac98c83188656ac0ec902898434b449a6932d028630846428c832235308601c934d022e4cb40a190c3025a52941f98c831ee2551c61083bf188656ac0ec851b086a20b440591df205130869a6803900864b4471780511842038261bc117265a52940968143186e463c1f995af0a12104496884351056208ca8284631e5e4f7c674911a9e5f0fccad78411231e142421a882d1016544c41588232a0a118c01c934d1e5e310cad581d9205a00cc22493ee9e5f00e479783bf1c5d56e60f183beab5f4d34867518fa69a010c9688d03231e038414f95a520ce078cad79194ab6f43fc875857d220556c60f886f50bd130de61b8d012a8e043c61255af87e6456c8ff90c7105e2f820e3c3b5038d55e665d946b828e4f060a1911a838f071c6ca42478892146c1f98375283e20b4405824727de000c40f4be188224f025e1c76f046d071e006934d2af22f0c0e383f31b42367c6be941f0a1e1124ace82471059071e00695a501ba071a5e2d4ff26312f0e00681132af200349a683f3038e51ac521d1ff105e507c6d041c783ba00349a695a501a6071cabc8a430d0219bc33f956517862f9422d856f089a154c4d741c787e6310c5ed8bc5038e2f8a521c00d2b4a036c01c81d92af24d349a486592b5611c41df8be116b2073c42d929f00d2290c19a84e116e556ae02d8379084e4ca465d8147253e4f940e695a7a42e0e92ad2c03903b2569c1bc84271886)) (q (ReplayFast.packedGroup 6 0x50f2339cbcf179a0a7a206c0892a261134134930882a750ac0a9938103c20efc20644e786fa0f5c1f486112a2a183a206c03900d6173cb0143c3a53a456a0a9c15303ce4e042e7803927d61034213842b2ada55c40f083c303aa36446c38d631b1619cc1f995550ca6093c419882b00d221d4411812d09cd0f0eab681e103a2077c01c805b07be4ab49c095710856109c206815303ce173c9f581970ce6194c1278069025a0f0c01988711bda37a46eb8ac78aae53c2438c12d191a20b4415880b1046456c6ba8be71c0a37ec703851702a21cb45638c888ce707440ef803900b60f7c9568673044e558c034461d9bae35346f344e79b1a36146b18d8b1b2615f428b872d09cd0f0e1e183c507e6508c6b78ded1bae379c6f7857d0e5a1464438861c89cf18741e884e682a7054c01c806b270250ac2e781e1077e580e065934f9c86089c5e78bcd223d054e9c081532ae24d3c01c805b0446089c9ddc3df255a07540ef81e10492093c339534f83c200e4034942b2702173c9f583bf0196369c215847127d628bc0ea83bf0b9e580c9dd8d8d1b0a4d3c6c55603877e0fcca118de7269e375a9ddc5cf27d64eec8e98da2abdf47fc1c4415382a64e04ab8c5cf03c20ed4ab847d58f721f52ab7d56f07520edc6ee556d82a64e042e784271b3a493e1d48d9aa037148ca804fb187e60fec6f2415383aa4e042e78fb102a535362ab8031089a118cb15838682a735349c085cf00724fac9278d631b2234cc6c3901b00d6054c6c585172bde54fa80dd3810b9e34cc6b184270856361480d8d8aa49f35349c085cf0072493c035815303c255b2ad5d15b23fe20bcaaa556da87a47fc4178d651b3a53e6aaa8da0a87b00cc1c1915b089a35129ddc00b1b46369c97f8d9a9ff73fec6b7524f8856109c9c085cf1aca367469a8da11b36406e28b93ba9ff734fc6eb8de71f7b144c9dd4d4da702173c6a68fb187e636726abc413082237fa6a6c5cf270230b2646c435191a55542958e00991b35ecaf68d72991300cc6ab8d5d1a9a35846ad8d59190b145ca804c4f9ac6353c7fe8d32985b35446b28ffd1a6930568ad855728792d96a8c81229647050cad54ab78cda493a2e7c5cf285629f2339c3df2622543434f85750ce61514ab6829e8e37129c20383ff0a5a1c6a54bc44d152d29f60f083be94833eec2ab901b29e23fea2e7d5f719c600e40ea81e10b9e552452081d114fa093c02880391c5e4d3402d8ab701c2266c9564ab783ce199c3398575156e01ac9888c8c956f04b409e8ab694fb57dc0f085cf285600e4717934d03aa4fac034812d027a2c8c53e9489156f30b460a94f9190929f66488c4d07fe00b42ab94f118f129060f085cf2bee2904127824914f92906a1593eb145e07440ef80392a924d340ea95f700d2050c910874d16462904a44866f0cfe15d455b4a418cce19cc2ba8a41189d2c8e6438c8929112ade6268a418aae2adc5b28b690c36580a2e7c1e103aa57dc9f5962d285628bc12785cf01024facafb81d503c258b4113942b145e093c2e79631049a077c63d8fb120be3184827939f223e15f482c8b2308c605ac5ab80cd14813ec6afb83ff27d6456c85f8c7d215e20249cf881526a242e22e7cfcd2c523ef42e78fb0ac63020485d562f81b20142b16c1e103aa57dc01c93eb23de4ca4034842b2c5a28bc0408fcd2c52032c7d88fb71f7a11c49a7562da7d657dc0f0803923de10ac0349329217628bc0658471215e42fc9a790b8ac57202440a9346ac530ffc01685571fa253c47e2471b8e22325a384c7090e35464e2919192ac4f14948b952218ce24882b12d50d00d5588e9388c1e85730ae407155f783c257dab10c0f90251587e18480b6ac3b11342248f3eaa571474a95561b806e4bfaa45d319101e47843dc844f2a8e022461b812d291602829f2d55d21210026004933a83974f940e5829eac333bec0fa8ee8ac2f39ac0fa8e52ac17585c671960aac2f338c73c4a918922122c54856158db21a5c391561387fe00b49ced39d2c231bcc967560f84025172b06c6f30991582e03b90bcac1312bc2815607a3c248c2aefc3bd073d55ceaef81e12ae5581638e84070c2519d633a8454a81b10842528135281928c651891652aa157d604095f4abfb0cac31f55f580ee38faa0bc225282d573e13395ceabab149ca7f5345a68a01cc0408e70a82f08a414f53459c7601dc7e3507184563f42671d41703c257dc8384c9d993a0edc1d48ce2a0e30754a0b95d527d6078401683ff2bfa41c49a255d583c2505c9f581f92bea50acaea40bf8cce19c435b80beac07324c648929ea62f4c5c9ee8a270cd21d32b00c5cd22c157fe25c83f0abfb173401695fbab12457aa7cc4a529f157e62a990baabab408caea902aabef50acab34a318de228c2afac1f9205d2e263968b888bdf15642f755f3876a0eac8a855f1aaa257be94e9326abdb145421a527187fe4a3c93892c6a4c31f9493050718ab2154c83855eb8ab24b82af4c41f0f41455e1d59156abcf203c3dc80a6874700fc1d155a9ab520e12977d2ef263157969ae84690749577e0f08e76abbb17342f355a58de217a2ac4c5590aa640aa2f5c5eb079610d2abbc3d10981553601683ff2a9955862ac95a923bd505ea0b81e12ac20ee4ab9c0772175559e1da9572aac30784a0b83b9076a) (q (ReplayFast.packedGroup 6 0x42aa020c00318ea0102113c4190e5a144423184e88083000ca158041213d054e1fb83f5228501064f380412856000c01c93eb044e47bc1ea806303ce21c40f090a68083279c0a98041285600e4aa4911f03be4c8cae84041885601049cf8285223d285e015948e90e316642be83b3077e21c2113d42b0072089c0f0911f077e58ba4f3ca1713ce000c9918cbb213d285e4f381e107160efc01c9549256d279e0f08153285600e41df8cdf296a3532428c6bf17491f2ea9d87cb10a10046008883a90e328bc5b5825514f520661d8881910970ecc9a848199032562a413d02103f236623e9d4ed283d173e06284708b4742340fa9020834f09a40d3415382a6000c8504223844634ec0178d82844700ac0148eee82a7000c6cc800301023f0a05fc2690fa60182001c1d5017e4fac111810f2bee000c81780bf0446043cafb800327d6324464980bf0446043cafb800302a64fac0ef939f21aa0ff48ef91ff105e3fec85f40038006088c2e781e102a615cc41390248007088c2e781e102a615cc41383fd017e0474a15803927d6104c0ef8a2f0b4610ac0209535189e00040018c4d24e630ac6338c5d18ca128c9ca45a38b9a0ff41ba85a320563ea481490230aa655542be882d13ce207a2d1c3fd20ca3ed482890630aa615f42d148279e5e212c63e8826909700cc01c92af00c6079cb008c86904f477c40485590b9a0ff405f811d28560dd49f581df145e4e7c85b90b926f642ec857857d13cd173e0a9902d02a642f402d803902a602fca1581e10ae64fac517884b0066088c08e85cf104e3434674901b1a05212e6858ce7255a155c2be89e8904f077ca158153273e32122e7c3f314824062111d3eb0b9e369c11180bf285600e453e422382a65064ab8942b0b9e07841118d871bd637a4ae68dd7006653c2111c1e103be054ca0c95712856173c111884b17962f246c28d631b1a4e7c2be85531b16168e2d19555104e20ba425c5cf109610ac020934e909755c40a994190b9e21c2111c1e103be054ca0c95710b9e363c5f48beb273e30b2004c463026254ec252884910961f0c40c800901d502fe0ea93eb017e285c111902e942f0754a1581e10c3b187482d83ad209d18761d483b720a5088e0ea80bf1dd2054c05f861d269a309c08b80fd0446409450b90288447417477a906d1ec2088c8334c2783aa187405f85cf1a66361c9a685cf1b16054c6c78a1787fa563a30ec0bf02a6187450b81d520ba3ecc77883fd184e3ff47ad4c27a706042caad4a17817e078461381d51dd200e450b953518723ea2627ce430072077c124806320564abcac49273144615f462e4c3980620fcc61c944523fe20bc294953e98733ff47af4a178826285a613c0bf03aa054c8164a1787e6544c8ff882f086a507c2948fb68c3b173c6ce85cf1a6a00e42e780bf02a6506430e953503aa313a30ec4132a2647fc4178a16817f054c9f5861d191a4d3408b811501fa57dc05f8c2723be203c8f083fd1e0e426c864940121a1309e8c58f4b2336467c7d2822387e63d7205fc61d191a03f408a934d06ea02fc1fe91df10122f9c2e681f7212a56fc7b340bf82a642f40f08c8d0c3a0fcc613942b0446045408b80392a924d34019815303be093c126824900c60f54957930f0d6a34346748d03017e3424a804c278c3a323407e811700725524019815300b647bc034817907be050c95681df03a252246128d03291630e2612cc27184a0a7a646d3eb191a3dcca1581e12b920ea41db916a9ee732349f590bf1ee6477c8ff882f07fa323401c93eb2166390c8388f071ff654d47fe8f74a1673dcc8ef91ff105e0ff464693eb08563fee7e8955521a13dce646815327d64352646d5f719193d1e7a39185075a45527a3c3a9076e45a2646c61d0066078464691df1012472c7978f47257a04b477f90bb2c02079c0fb80632122102408490b727fe3db27a3c61d00660f5403181e72c0242ea797d1df23fe20bc40483fd06ea104c5f3843503ce07dc03184090a523f047e48109040a3d426fec42b008132160198fcf2166434c64290ce991b078430e815319be35340968c8d07e60fec79c900722ee4d640858f98991b07840a990bd0c3a054c2098dfd191a4e0c085951323fe20bc21a957b1f9d32366468dfd9e8e3b94544c5291511353601c806b07aa09240314cdf80724ca403483bf19bd32367b98ffd1f9d18760a994192ae21874646934d0b9e367452191de991b078430e934d02a6173c6f58dfd1c063226ac1915a985b35dc6fe95ab1c052f9e01995b290e3477c8ff882f29f2359230ec5cf007255c430e953518591876ab885cf0c3a36742e788708c3b173c5f38d6f1bce34fc7fd85130c392f9e0a985cf17ce350c7978d4697cf173c5219512942f507c21a85291ae5187621383bd25c63b9a0a9c5cf0072016c9c081532a92187450b81d517962f240ef81d117cd285e2e7861d191a285c1f98c88991b4e049f581d51b2132269c081d51b0d285e646861d02a64d349c085cf191207546998d8b1b0e544c2878a16991b18749c085cf03ae35f230ec03902a61874a158a7d94fa38ba5f3d48927764c3a30ed3810b9e4fac6d3815303c250ac9a693810b9e2f9cab783f32846187469f4be783c250ac2e7938102a64d34ab78be699134e042e7942b2add2f9e6ce88719486) (ReplayFast.packedGroup 6 0x8caa7ac5d907e153c61fc8029075253be22793f2a9db49349e254e787fe0e12a6fc3fb25d11b1694086c50d2e182aa55c42d0072010c0288caf018652aaa52d091294a36f400180771d1d52966718d96a91f35a403d8d1ca91306c437d5481837e009a370c6e10e89481e2ac9206a8db070411c51dda7be3a320d4c05b085a47720d0c4d3060e1c92003c1a9000e0682a2fc5590aaa4502a21d3d72602477a004c417001128fe51f8067155d50f6a1e8b3902d6292aa1ec17302da28faa1dd43b1fd915162a28194a0332bf416c8b388cef19f433b84b89f733ee4a1d9018a5930fec224945f099117be1fe91df0bde203c1e892c88bdf00cc2f7542b8cd250aa527cacd00ce293a2a5c025032a19f433b854b2bfd19ae33e866b08a950eea1d8fbb0aae3fbaa1dc5530aaa3ebaa15c6770aed15262d89262873b485c013839d019e11c20e4c1c90a9206522f9c7050be61c5ca735429827a4afaa0cc0dd007e0ef4028540baa6256e49a453ff826a13a29d0c3ab27ad481e0fc8a7aa37b0b9c471509b845e46f2836c115041d1bf61fe93a08df70ac4a674661838241b21a7c6fb0cc21bf21a5c1b1297909fe1a7827f06952b463b89168939f0a8c94893d0937f0bac1718ad091c70d1c9208ff491a7234c4f189bf09c2235a469c8d3139e13744714ad985b60ba41728ad8a0e3426c9039071169136ae84c941b206236aa9a0c3fb294929a65349340a6470fcc991509b8e56426a832c75920c929ee1ff8a7a98bb0b8462e4c6787e6319a65ac1eb196917461d685d08833100c20c4cb9876a32e29f5c37729e930de1fd8c368fbb0fdc3ee4ed787f63b5a5f0c3f517c14eee0bc959ea02f148c80b4805862a20129c7d283271d4bc61fd92f08327159c0c94ee785763b9a0a9c3f302a54dae257936aa7530fe4627539f8ca6583a9cac14b2b79160601d8580a6db0ed4a8952c787f64b1a064c0c926d9311661d8c4499ef2b4c67b479d805e1e721f2d35d07c94dfe20e9480a6f704bc0c7c51f08920fec2518fe527e6063c41d501b882e406a9acc12f26b14d461fa851b29dd4d3e09a84a50a1e206a97cc4dd21294b762bd84610e724be421492dca69700fc9d45341a43a4262954c03925524d222b4d2031a19158e3e193fe8a9b158c2b441938326162c2a6532b87c6182a991c3a928d94c3e37786f521394ba6018948a838f07cc0e352e384c20ac494f51e5a3ca4a3a95cc1ef19414ade0e0930f046149ce24b85a6a39b128c28381351035467e1228b1ea3370ecc9a5516b889a11248b58f10a3173de487081351cfd45ae86a807506e145a631883350e8d4116a248d82a06340c48224c65995e08ca33ac67518ca216a888d0d51b96112c69d50d5889a11246a050d1849e377a867c3270666062a84dd20720e2426a859c333047141c63ac9070a1371d445a350718ebe2eea836c3332a3541963a8875716712cfe148868108d92bfe12682b729f529ee0168a7a95c32b8459f82e515fd2b8617482eb15c1414e829942894f729ec030506383f207cc819505ba0a642a42aa8d82a0a7154c2ab8d8ea05b093cacc502987f6473280dc4630a0e51bca0595049ff74eac9eb4fb7aa3e182a7d8c03f0a860e827d2c53125713dce38994429ec307242a485929ebf000cab9481b883e118c40d94049ebb55fc2384ee78f1616d43634d0f85761a643c686c89a031d7cada4cdf99be07bc0f5904299bf435c0fa90328ceb199c33a4cbfa1ae36f403a8e8e997b1134225911099730fccac74cb583ea41e2061c0c1018601aa2a6c5d50a9910ee06380ef015a10ea657d1ef066601aa634c2b110b646fcad64c35880e1c44a214c2f887e032404c4c298d361b22612cc3b198d0f6e1ed83d906560c943744bf395a6338c7734ad395a601dc5f98bf697ff0f7c8f74bf380062b4c0418c6e95f3011421383a095a7337c63a8c3b17e601f408b810f0cf619bc147828d05061a04148826304c211745ff8c25195e34040ea844f18d2045465f872704d22be456986f305ba343c1b28ada97ff4e046374bf39876043c02c8c750cde1a041308c8b240604547a5845d192603f46098bf317fe2fdc6268cb518fd2fce1308bf3185230bc61a8cb5807209a4227893f25592ffe01883f318760a3c146828305222ffc65c8cb5269a113c25183a9197a14249f94f4b822e30ea797cbd71dcf01dc6004deb88524b6a6c6c5d3080e4f0a6a6c0dd2b9d3436001800c9a171c4c106404b8096009a684ccdf03de31ca66fc28f051a0a0c14886729877337c0428c3a9a07098c1308ce9929a0b644b34ce785ce0b7456b4cdf99be2fdc03d8c3a99bf000c6374c9380b209920d3c02f034d32361da83af19853216203935498cf0ed47fe422b845610b42e986470c7909961bc826504ce4ba2632c66f0d02115262ec69329bd313e20183ff226530e620393410e2e18322b4c569267130b6022842706f2016c773801726fd30ae2a38590984f45ec286918297d7146c21a45d1ac02479c00085d110c92fa62b4943a97971bcc2624b6b87fe3ec240fc3f5103e20b45f04035806a0e5a3dac8150f6929f6af3838294f757bc3d64a4187ea53da4f3c3fb216d21c637a84c88007075400140418b320efa001c041000631da3e5c7cb26c913a6252932b25e5106694791e327f9010602093eb0006))))) (q (q (q (ReplayFast.packedGroup 6 0x2fde19992f68c6b0ccc31a4bf38d260b9c1354be58d3653ca5ebc4b109f12f36186922c856b03c4166427b8d3a0ad413d40cf819e50da426c2fb27451866370924b0c210f161e883c50a0e1124260439588c60f441e283cb075e143c5e6884d09c61864a0f93ab07292f361d783c51062507a5e4cbc90076446a5e4c05103a603825c5c415082634b2518c3651f4928965698cc69053133c22a46818b9a1084414467f98ea056433f8c3b18f519fe6378ce3179a31bc0ea810f022e19bc340845d0cfe176c2bb8c1318fe3134227804d0ab22e2a33dc3a92a0119ce5ee8c9319b515c60c0806a809b2fdc2b88c6f0ce601340f98c8a8ce70a3c1468283052219ec67b8a250ce601340f88c7b18e6045461d4a258ae231ba33dc67b0bb62b4c5128bdc8cf72fdc6458571009a07b4637457197ee07540268a31179231ec02f866f0cfe15c467b867b0d0230ec08a811718162f5c087845d0e4e2f940fb8c7297cb31546088c630dea113c5c64bc983aa31340268cf703f22f32518cc7b0caa33dc02681e7187628c41fb8c3b0caa192c0ea804d17ca2f5c5e4810f17e6045c0fb8c6318d631b4608964928f12f265e481f717a928c61ae8a3097e730ec08a810f1982427460c96492be12f5e62b8bd703ee59325f2c1f919c6315a51fcad319b528c633d866f04c6098418881190e3d013651f8003009a31ea512d20318bd0136512804d15a6173451f8bf31462338c5e481d717c92fce512804d1e5e2b4c1da8be694632fcc5eb4a25987628fc56983f7009a324c08a81d5144a19546468c0117ce31b45188c5498032b4c1fb964d14623362512cc931876045c56985cd021e28948158cff199e308c60192e0944b2b4c51287dd10ca21a440a91ff180230346618c9d23be316a606c037266101360268c909807289463c4c01980217446014ac38ea21d4c5614a3f947e31ea5fac5ff0ea2262a51fc04d15a6176c32c85c518362b4c6068bf517a2176c51f964497eb026c56985cd03ba176c61d866f0d02016408b8c9308ba31445fa800d0072332c9568c8d08962642628cc51193257ac6524bf5992607746468bf498372b4c2ed8c3b18362f440878c1298370034a988c1a981b33546588ad30bb630325facad32c962f9c03e8bf4ac9701f4600564999263232b23c08317a93036006807d181956360cb820e992b01fc5ee4c8797ba01fc6224c798ab2333a605d589144a333a026cbf7009a2efe67b8a3f177e2f446058bdd19c6331a605c28f051a0a0c1488bf30ce52f965f28bd7076e458401981d517912efe0019644947f2efcb238083147d2fde2ed815995a631ea026cbf7051e0a0c026938124060792026ccf702b22fdc0264c09875a4ba25f8c59f13d9013663c8c7b00fa01346868c74809b045c64980590cfe19bc3408c03181630241d8856f021e30045f8845d0aa6113c4d78b4d009a4ab263ccc3b188a01e46028a3f9a1a331a0accbf70cf619bc146828305225924b25800319ee31e42048121022e042c031872106d630ec6228159049633ec602909106821bc451f4c7999ee31fc0ea8c93080231ec6438c95189a31e420783b10dde14842aa958cac9b309408a8cb2ac9759245fb865eac93193463756459a1a32625fbc6430c9659145fb8d0d00724cb4612817724792fde6378bf700fa31eab22c6430c9631ecb248bd11a1a5912b24cbd12c8f34345eb5645810632623a4c4f7066e03343a4867908e557be31e8746988f311caf75643a0f607cc6cc564180f6346ab1fc0032c620dbab1ec6e925a94c2e9858576ac770f5c30885769ca33aec69780811ca10c76193825106dd0b1618e82c4ac7304b4adf56379b3e42040f59026ac6b41fc1da907aac670cac3a4421f837a087ab07c32b0eea0dba623d60f187e020c6234a0b941607b46be563186520c9cadf562f810644e2b16c00d285d58ae7ee90f7010236dab14cd7f1caa01cc7d5560f80fe0204651549187de5242b01c07b1a2d57feab39137075e44b2afbd56f1b9d071e0e38a0aabeb04d49a055ef978e2f4c0428bdeabcf35c46f2807b1a4957461ee83ef0c25573e1eb83e90c255736040808300ee38f2a96d5252b3e54b427f55c98b364532a50c3df294156fe01c8068ab7b06d4a9155b9815e0492725d5b91c9601e403e90049c973ad40428e4a9c7f424483c80851c7d56e67ee8e8900f643da7edd0031fb601f472455b58816182a955c50f255556ce7ec900100fa391a71fd079212201f471f55aba9023792acfc3d507b213faaccd09d212a14548485277846249dc1194a358092109451a558f9ebe381a2bfc6250afd562e20481fcab07000c7af8d28aaff3f346d180731ced55ee848948fabea523a2bcc3a3073e10942bc55718d6a1adc3c84867aada219c84c556d8de61bc48a1556383f642a22c8d2cd0b21556e2fb856eaa9301ec68f51b9815e46e29a2d3451b3a54ee6b2807b1a31526e057949a8bdf07dc37a85eeaa6b559c66483bb19a1545619282cea90336cc03e8d24a8835204a10d44101065082a40cdad21ba01dc73f47db873611ba0e1c1c32901087e18e8241043e0b143f987da9eab0eac918933f26752d5e1fb8f548b9f0e2c2be8463076616542e78b56a9e3128428494f0aa2715cc53c550589025012a80d31923fe53e64178be0a71310049c454f78c62) (ReplayFast.packedGroup 6 0x9b42448b6901362d5423f86a50e522d7214cc0c916ea2c9c0658b630ec6012c54081650532281c0578b770f2a530c1748b69213a1794179880516250a660648b7501962d8c24b8a20819703245ba804b150201bc593816501962da40c2817b1442291414c82d705ca0b6c1748af116262ddc15886a304f203ec17a429986320aac1a288030fce46bc578827709222d54354863284ef02d415040cb964e03245ba82ab00962a0403780cb04ee200c3f3829915e21a34136809b030a28849358b550d4a18ce2689436853303245ba8b2700962a04065806f04ee200c3f382990562548c267c11129850f962098b568533065c0da94d115e109de155816504fe0d143a7875f062e2dcc5bb8ab90b7217dc127865e81970ba40658b76819303245b9878929a50326025806f02ca57a406441bf81e20cbc42640cb85ae0b9457881b50df503265b182bf15022c9c5bb876105d209fc40188010fce211c9df82e90ec246bca6e85e515e22c4c1a7869d097e2d5417992fc80972dcc037867f164e059412a827716c6032c5ba82ab0ec6422c3ca830b15e2032440187e711025924244847f16aa2d743508439092e288412a804b032e51ec04d845a81930b44a7793a280970af44d189a103ca0a6414d8293037e012c1f280c908fe2d72065c27716c60954037867f164e059435a82bf24a6170c5bb876121164eacad48af105ce09fc40187e717e6065c0f282990526032c515920907ca19b45aa945308ea2d7213bcb2704ee0a8c1558af10c662dd213bc4cf15e20ac40d8863316ea09dcaf58b5484ef1aa418482768c671e2492844cf899e1a4c346892a899f09540378b2702ca133c5bb82e70c661d3c3c4853304fe2dd440187e704da026caf58f6188ae2d52319d08b0ebe534c5ba44cf8f0617fc18784d30e490a862488b5480df2c9c5b982431572091454082a100de3d845b1874f0c66170c5ba875f099e2dda185c30b2911133e2ff95eb16aa133c8fb944eabd712440c28a208c672c9c5b982431572091454082a100de1d3c11e94d316ea1d7c5bb85ff0cbd0a86150964480df01bc40188810fce2c9c1218ab9038209145408b73047a18cc51095eb05120a1415f8b75092e12445b18b55090e2d7421c846f28fe08c2af5d649038207940cb81b115e257ac5f98b1305f22ddab24c5990b8616e45ba8b690d121b02319c243157207041228a8116e608f415e863316265924af58af101ba5352af5c2d92bd5592615e81c105ae0c2457895eba9e62dd492985c316ee07940cb8bf2a9e73fd4a688599032e0792319c2bd03820cb411982310c66030c910942905a901be5938243157207041228a8116e608f40b294f3057a5914a778b13065a57ac119806f0461591615182ab15e22dd40d885c3205957ae12282f7150153ce5938243157207041228a8116e608f40b28a21055253bc589832d046608c417b806fa41a0b3c09e80fd0dce084c300806ea9df0c541a482d705b20b74578948916ed1a4617b82b485a3090c18b834c81972d8c51094ef05a2433c0e086b5057e1a440c58b73009a032c14f46918f162dca168cb630e9e05945108ab929e605e459382a904860c5c1a688030fce0b44578849716ea1a44af4d25316e51a465938b770f2e1a442e1920916a90b465938243056257a418694cf03aa0b42af4c7950f2e56a62e194be85a30c34a4482d120f22a0416d8b12a9e72d8c510818b16e61e2ca77c49716e9538e01c8050a9ab06c4a4354b5856e094c1b452d383064b4aa32c2b704a60d9aa1bc48708b210e45ae53bfa41e2da29d9c317068d0bf615782fd06cd4eae15194bf15e14e8e58982f915713b9e34c8ee6a6631a6c6015143854a535246ac8d511be121c45245b78b6e0efa7b0c7610ec624ae5bb925316e9246e31d81cd0c7d245ea8f93be915322a448b891b090e48244954da59ec2164c1be80268cc7174c321863a8ac3450ca2f90488abb157433185609543087485541c79416071c6d24a0b838e282a539c61b2215294e529824314e529be5378aa0a60f15340d44635838218d21c4c3b918b60e2297bc553077256a25d7cba5174e1d7c59a4bad86c23e9259dc3ab264d17a62aa85e895472eb45d7875f16752a7e32393c694e30a14144817b01e20572537ca9f14e21d445374a9f8eb21d5454f4aa1954629cc3af8aa08a9b12a41f683e10a994b861dd851b2a7d4b6e8b08610a50f458410595cea4ff1a8422a51718dfe1c2c96a51618e0e1c6496a4f2f901e478440885010dea131c2f3c3d10bcd33fe351827899b70224251844f2632202440791cb0f72478493f44f589ea5192398c1bd0c361cc266cc3b722c133562278375098620ec41f87a123fe172c98392c6893b035424e4ccf849647ba665d4e31075330e392930f171933060f6907899634a1c71e4c1998323592652c23d1fde32940068e4c994b01f48034c9d80fa393264cc43f0749324615b831c991b020c7e34c8b87724c9a63fc6bf16dd1636657815c809301242c683a098f3146c639c3f522e210d2636c40f08c6143c2724c6b8a9e4c7a631d3b310d5317e37a956098b74cf44084c5787f653ba628d4b500d531360418fbe98470034ae64c1b805a128c9f94c199f9e07e47d44c138ba614dc29f8c118852191496d4c0b80aa57a2601c2bb0d8d300615d878d1851)) (q (ReplayFast.packedGroup 6 0x24142cf88fea29344dc6e780772b0545164fa875f12fd42b64b9899d0ebe267a794c23d0cfe3ca283bca0113fa1d7c4c1506ba0d6276283ac3e7004605dcb10506b94021d744fe4fd38db23e9e502875913f93e8e4a2875b12a51496292897a9f2328143aa8a0088fb3e44249847d13953e464ce847f13252ae61f38ab89f1b0f9c1ef94b70a0539460e28596999f00641ef8cce9af73e347288003211602140418d7a9f1b01dc03d8d7a89cf139c8604f7787ae018c9c094a89ec7083c0314f6184d250fa7a6c6a904f93d2649d82e112ad174626880b108ad139e2e8908b09ce3f4c03d80031cf90b8e17182db05ba241a171c8ef05c6262a798cef711de0b7c49d4ef785b60b644744ed191560b6c4534eaf87d20f7c733c6b9052e0a6c35b82310c8138de1eb830300c52fb603e8e3a8ba3139c0428fd2833f003c0cf44e7a15a2fb484583e907ae0df41ef837921823d8c1f98ef709ce017c08b810f00c604540fe938103ce03f484e8f4900063cc4931824904aa38dc31e80370ba24bfc7d38f4c8ba341d42e8907689cf36a477b90c11ec62fb48458379005a139c001958f03aa01dc1f98ed11d5e2b1c73344e79dee2fb4845801923d2582c1ef83e90c8e0df41bc81d524c6139a7a1c2490c793ca61f483d704024b6a77bcbed03c2422a273c63d0492139a5f6c16506f241ac5f68def227a456408b810f22f63cf431981151f3a4274683c3ab19b52fb68358f631e62103c5f68dd5022e043c07e91451e523e34682c4a30a36112c6394bed97da341408b810f1e86146c683807d269a388a683c4490a6a115c4d54d0597da41ac7b18f311dee0dec00c83791a96037491e8d051c0211ac23189c89a0b41ac9a6807d1a5d2fb68358d0517da2fbc77b801907be01f47d18d2e9a0b3bdc00c83df022e3d846828d0700fa3b149c893c100d53d8607e8f63022a427466d8f769e630de46f19131022e03f408791631f2204547b08f30a0d7020c67d8cfd1dee00641ef80751d763e8e0358caf27813d8e1bc83b5075e44c2784c0751d753bde8ce801907be0de477b913d226245346ea83b100fa045c07e810f1d4a45147c68f2900d60524044812d22924d8c3e3c7c717c13bde1bc8f491ec60fcc1db807d1b5208f41eb811701fa043c031811503ce427471b800d0ad23bdc0198c1504d23c227a4c3792312381c8b683f3022e03f408783a923323e8c08a91c31e913d8e6f79159022e03f408783ad22f63e7408a8f611e793bde1eb8d93022e03f40878063041641ac7b18ef72387325c84e519d8106430271bce231d8a336c71b4fa79f4e336c8ce51178b9a57ea7fdc9ab092e26da7b0d09d19b70fec64bc03119b5125e1bd8379092e11fc45794531349317634f856e96ef112460d4b7587fe325a5b6c07521152da6215805b096253d206cc0d9008d2d8e144927c96bb00fcaef4b579bca35c4af38085000636ca5aacffb283d2c9e81581f903ee370a589c05d095a3212578c4a326a12ae601182f701f12a06290960c8013144c004426784ce025ca4147d982761f62522c4112bd928861fd946893430fec8e1492b923648ac31d489387f64fe49634891895e520a426c4b1290520162268f328fef439c5508ea28fb742740f7908a8f133d7c744472995362a743ab8a8e8a8f164c2ca85470e8610a431f46f9816e587ca5e46d58aea07fc2b746d3818a1f6a31ad293107a0fdc29086ef2aee4b9a319d00b01fa37ba2a8c5ff0efa1c92296c2bd0c69111e36c86970ed21c821a7c4d525f50c06194817906cd0bd615b8259251509461808785055e0944a7d42a1847e0a8c8d7922927650a6636f872684ef3f6428d8fd684bb24c43af892c8197017401d95ac815f4a4413f408b864e09341b7406f82da019c722404b8196012c5bb830f05e9012e02580af15e209dc5ba8b2705561d7c7fa888710f201bc58982f7056a4f2c522406f8ebe3fd443e87f10531012e5ba80af15e209dc065806f164e0c3c5bb875f05ee2c4c36a83150b321a3412e850505561ab402587e30fca1e943f8880111260b1ca778c5d0dee128c20085db05422da42a88665088e022c261883b239605ac07542a1836615ca025c2f716260c3c5bb82a1164e1a34155826d01363d843468b27055609b404d804a85432c9c3af868d055612ec08f84d118ba2d5444887e7009749ac5108479009501be2cc8b75015e2bc434682770196141459382ab16e60a845bb875f213a18cc11e806f09761344296853316aa425484887290f4a224c37c834f08f21b4c1fb926e8e5309ac136926b032e026c51082bd2a2240b4adf8e3e80df2c9c319806f04862ae2037cb2705422ddc3af8633047a166434682ab038201bc5b4859b16da4894316911716260c5436a8729058e03941198235066651fc21392bd024d1ca63fa87f70fce224c13585550ded01be11e81b300de504401c8e3e8543134c150463384aa41e2057c309015e2dd213bcb75164e032c13b8b7705ae0bd62698b7305431e0c922427785ae0b9c57880af815e288413b94d4815f02bca6a4299862a4862025c04b16b9032e5ba8b63019612245aa40cb96ea2d8c23f8b5d092e2884058804b857a031402580e281931354905404b80de2c9c0b2804b150203245ba80cb16c60a8414c8af085431d8c155868d05ca09fc40187e7235e) (q (ReplayFast.packedGroup 6 0x17dc7d389c50d8a176c1bd86b70db2289492f4bf5a4de1b145fa9291130e0dec1bc89830b8a25cc24c88ab28a64a6a5fad26f138a2a862ff898290531a8441449c58fee49bc36284e725b62a8483b86430b8a42b44e2898717ea262c936875d12f613b494dc48312ed271627386c515424b6c4e28c7519af28343aa8a08938b168c3fb86c509ce49bc55090770c86271265fc37921b60cfc8874bf5930e263c5fa898298eb1d7c3ac8a110bfe28123fbd26f0d8a139c3fb8c75122632fc55091c8997f139c65f89330d6e45840268928997f1d6449485c3125931d63fb926f0d8a168c2738cbf2536335c35a8c7499af0df41bc93511306263c026864321de45844bf861b19ad4a6e2ed86b725354d469d5875913fa01342ff916126a224129d5ca05009a17fc8b0890b26a308fc64d4237866e08da65fd26f0d8a168c273801907be4b9c550886100e232fc6748a090ec61d644f08ea1142133a6273927d0ebe1d547508a0c997f139c4c589870ea21d744c78ea112f51fde93786c50b46139c3fb92e7154247245ff886095430fa41eb85c30b7a182a430ce6d154241ea3fbc4e70b461b149379351197e0df400c83df06f233a49b0886124220cbc03880fd1c7e4bec4c18913131e190c87787f70c3625fa674d35109ce168c362926f197e0f5c03186fb0b4617fc9d58ce913054eae86b93a39306090c4944cdf80ce39fa65fc01907be083466f929125b623bc48286fb0ec61d6447d890b26c2471447580711e6232fa9a8c1dd0d894bfe97d90d706863f8a97dc33f06823f52937c6c50b460fa41f383d706f60adc93792fb06d20db414b828d06560c94374925f0c16171497ec0190306014297dc6c524de0c0c96d52e787d20f5c1ef86430c7a16ac30552db87d20f5c30885b92b9d49be15b86c50b4649bc1b485db18ee4a6e5129160a5230fa41eb85c30b7a183a937c1dd051a0a5c8b085a306560db4193801906520f7c038929124de0df41bc83e907ae007c65b829506f6083408794cd08de49ec0c1956aa4df0fa41eb860f0ad649bc480529186fa0de432185ff21de4a4447f890b11ce186c3fb529183ba49be1eb926e98eb31d48b05287856e260a93ec75f0ec22772932c8bd0ebe22aa5ffc01917fd271619a8dde936301aca2046c5a14e022e2cc808b13621b141be837924c627d2362c6c5138a17dc2ff804d011616642d183e907ae0df4012801f07be0de493286b70db232dc8b0922d037249f4315858ea4fb0f5c93788fea4cb17dc2ff804d09ce49a43ac926524fa4a1ca50865ca50f0adc0128251037240b293ec37d06f21ae42c9916123fb0a1c8fe526986fa0de493189f8a4cb0df41bc926312fd27164d886c5011616642d184e7138a27d48a289f70ea21d7415b89f913aa061c9454ad186fa0de493189e8938b0df41bc9262936316641be83791362164c14386cc9363166491185990116139c4fb89b113f21d5441a897e9363022c4fb86b50d8a01342cc85a300320f7c4d8897f25363b9c60192870cd22b4493249b189ce0dec1bc876113aa18a4a7288b9136211ec4e2922589da11aa362c599244a022e045859907d20f5c362808b13fa1afc273522b8d6e1b6496a408b811616641bc94d3077e08ba5f8cbf1127a2fce1518bf2a4532bfc51994a097e327bc2ce899e863b0fa41ef82f5056e0c74320422f845e2fc44cb422f8b3a48aa045c22f245249642fb85fb0b4600641ef920324ca0134318808b03b236b464d90dd288202049a48fd48117139c00c83df011628244828a0d284209143a9806b130e27740c08c908117139c00c83df03b249a44838a11284209143ab806b131627840c0808aa4d3139c00c83df0ea21d7c3ae89e5131e50842b8808aa2c7458c478422f8b4648a492c85f70bf615ec27383e907ae0f7c11792690c822bfc537926f80c6337e66f8dbd1b5a07a46c1526987ae00641ef863100c64992117c59906fa15d4353951f0b4648a42fb85fb0af608bc31885a300320f7ca7e9265a3de5102117c59907d200641ef864124d20704816822f056e0c4416a951924ed49464ce899f0ea2268a914c5990b4619728e4c25d1225470e1bc90e70afa436a794c6990ae9168e8e1825503c23ca41bc837d2392163c8539229270223fc6cc81d50b4548a69c091c9245148ae2cd899ca453000c8ce51c3847a078433f83e907ae470c3059229214e27ac2cd922313f948a60f091c906fa0de42c789f2a3870fa41eb84e703c24724914861124a23ca48e1922aa4a30de41be858f198a334466b857d13e548ae92c84e703c247241bc837d0b1e27f44f98a050eb2260c915824d125148ae30d90aaa4530df436a86050d32094c83b51c983c248a48e490a6a4530fa432383d70d8947261ef8647245215ec79483e90c764d848e4863d16fa0f5c4fe89670b3627ac124925b153e24044c191c305b632ca914c1e10c8e48961be837924c627ca90cc3bf1335470e1f483d706fa007c1ef8cb70db248fa794c1e109ce0fa41ef8f2919a2470c66b864716f9470e1bc8cc50d6e1ad435c857d13ea27e43a8875913ee0c1c4bf4f298402078427383e907ae0df400c83df06f23ca4026864722c2163c30981d50aea1a64127825900c647bc8a29265233b0de46cc919d0afa44a403b8e96a33b44ec8b6c0771d4545168a289f6a2c7) (ReplayFast.packedGroup 6 0x22c89790a903b6139c37885e511de48944c387510eba263c4bd80e90026022c12a8199024208420ccc25501d2004c04590d7042e4bec08b8e8f00f23f8a074d12f033203a416b81db12fa022c854826f12761a541c894d3130d09be18683091316179447740e983b606644be808b09ce09bc4c5868f225e42a437885e511de03a44c381b1072325f40cb837d06f224eca6890ef0fd225fc427859b071b15042af40e984de44bc00983e707ae03a426b83738d364a32074c4e703b609bc4c5808b21521bc4009802309a225d407487a70c5224ec45580b70ab509be00981db09a613544bd89751306076c0ced2530912261a0ccc01303b6022c273837d03320674269869f0e4225ec2b786d9131e1d5c4c185b5130d06760ed84e7033a496483b419d83b6022c27385b9131642a4378837d222615bc34c86bf130d06660d98013021a076c04588ef033206d44c584e7062249644c387510d8a263a0ccc12106fa51440eb93508027076c045802504de004c4c58725061a0c3c0cc81b9245e260a0ccc1db0026262c0458725061e4efc477401383b6022c2739247002615cc4be85610dde42a2009c1db002603a62e1898281cf23144bb401389ce022c923912b1fa6219c37581db11460df41b98379130e41dc3a890a9131e1bbc87785c50b7225fc4b9897d071e0e341c885e50bba178c4bb88ef0e920c2417b8ab9119a24ec4ab8f8b033a066407380e90025491e91281dd09ce022c37581db20ee075432f5225a9a644be0ed8982891f49640dc426f891e09ba895d04b0dde41227e9c379225e1bbc89548c586f60de49124539a782491c480448f89ce022c85486ef214509be04584e7004a123c1378725061a0c3c29c81b90d3e48bc7e9871e8a73022c392830f09ce00641ef8539104e24143b1875911f6242c48091c527b64f4c46280710d42239c4798491114e06145fa453981161c94187886c84df123c0ed84e70a723a840cb8a09055641dc1be8379036206cc877825512a227bc8a2868d0b3615042af88570f4a09ac137833f0136437c22b844b13713a862738a090eb228440ed9077120e337c12e823f03aa41ea66fc3350c62434229cc08b07ae14e42f9d3ab120d14e62738a090eb228442f989e103b641dc00c83df04aa14e419a863103823a8403582388a73139c0ed907704aa28243ac8a110be6278400c83df04ba14e40bd91ef11c2090c66f4539a5f62fd447084f10a714bee00c83df00d647bc3188ea097ff41dc184949b117e535412a8217021e05bc97d8fe2891f2ffc2474f21813a0e3c79053cb8d3611529e0c37d2781123e15f8c2923f226e44cf93cb091e22fa9e5c6290b8628029e0c6990aed2ffe0458725061a0c3c012869717fe06e49df925312014efe1eb93ab80c6209a5ffc37d0b7a15ba5fac16b29952bfe0268709088d076e57f81db17fd27164fe8a050ea228024d8c9d913fa12244da445b8d420dec22d41db83b60d74181886d00320f7c0bc89b083b72bfc4e2808b03b62fd4129890103ae38dc4134bf595fe022c1eb8bf504a6076a413c827215149be1f483df18eb0c9cafe41dba9522bfc1f4801907be076c1b7832706560ca431f807110c224a20edc36d15fe271404581db1c6e071c4804aff95fe095c57f825929522bfc937808b18ea09641b684e726a2241418389070ea2242c318865aa4df00641ef91ef04b2510212bc3d71c6e018c12b836c98eb170c4e24aff938a170c04590a909ce49bc4368c7515fd4d46b2190a895ff2bfc12c926f10da5102937c08b04ae0c0c937872524fb045c109526f8606139c0c38a33118131d61ae8303060e061cb218905120e1d7447d49c5938a0964045865f138b31d418383e924fa20d404584e706fa00641ef8379140227f493789c50ea215bc0358a050cd2498c92d832b2bdd2716273883520d649f4045837d140227f493787510ade281433489c4a52313c4507526fa4de240293ec30318e949be500924793d617948544c75811631d45ff4fa786da139c08b927b0e4a230263ac37d06f2498c91482590cad2ffe5ff825301160f5c5fac06317ea24025ffc36d18ea510457fcaff17fd32feb178dd098eb022c27383d700c6045ca3a886714012fd66cc9563211927e648089eb0bca28024e2c4f12c65230646089c513ca1d444f049c58eae1d7450848c1941228343a989dc8ae300641ef857090f71a8422e47fd875e436a3fbc7f714221d6c4f047f78ec21d544f246c58662491a2f9c7610ec628222d1d27d14121d8c4f0455d88f22702045c9c523aa022a2adc09d1e35022e5fa89c50fee139c1bd808b27a60cd49e289fd0ec6276427689c908f202e641489b48117139c2ed808b0d8a2fd47d38c75138a17fc1be87f706f2190c8da855b0b8a26744fa85a3009a17cc8b08cbf071e272c48289ed06f602e43e687fd0fce15748d7846f032e253c14494ce8be70de435d8cc5071e272a05cc4e70bb6022c3628bf51f4e31d44e285ff06fa1fdc1bc8643236a156c506875b13ba17144ce831b038227d402685a307ce0f5c1bd801f07be17cc8b0853f0a6a32fc0b284d9071e272c23784ef01720a5446f82390273019409c455b86f61d644f8890b13f2171434485411346156c42b87a5235e12644a988c1091a21ec4dd4c7587d20f5c3078c7513f93e9e5fa89c509ce)))) (q (q (ReplayFast.packedGroup 6 0x4c603884e70e56156c46089c5091a1d444c385e3030e09640988325056e0dba098c4e70ea204c4648892c8263139c3a8896b04b2253c17083210da20f9c1be802306f2486c3f98899056e0dbc19488df01f243bc18e89f50c363f4439981311ee9178e2ad807109ce12343a889870e56271446082ff04b249ea2dbd1ef2689168e00c805089330fa41f38297064a58f2246c55b1412139c39589c5091a26e42d185c5093249422d1c4e70ab61cac1bc848d1372282400c87df24a21a54028448d89ce156c39589c500260de424689ef06fe1acc4cf448d8ab62824273872b138a0de42db848d24a1156e27385a30bc60a042ad80131a1e0b1a2f1ca010ea627622d1c55b0b8620d22adc72b00e2004c27385e30502260c4ba9259033225f41bf897280e301c4273855b0676168c4f785f3215a41dc372c3790d6717141df45f39412004c1bf89b909330de424c8695117d168e19d855b00e2168c50484e7215a0de42f9848d13721a56a878483139917ce50484e7215a126445f45a38ab6139c19d907706f216da2add25900e2004c27389ef0b46156c14089b906fe17ca2d1c0710b4617ce8fc899e8b4727bc009837f06e626e2163c5e5058d0b564d189f106fe26ea038c07109ce0b54a69855a85ab01c4a698071050226d416a925913d50b56009837f058f47e44cd428186f613449e5425d92460dfc48c416791b60dfc468413986fa0de4877899880e3139c3af833b00320f7c83b825d058e237c09c896b0dca45a4038833b2392097419886e526c20b5407f8bf482730b1c273833b0ebe04e493284e70502059a18cc06b04690a06273825d0676337c83b41678b46061446f833b00320f7c8e4807117e904e612f833b09ce1d7c2d1825d02ce0b1c46f831920ee0aa405d8139050206ec3158631228a06f48e441bb8376139c83b837d06f2165c8a281bd23920cd4868416789ce41dc1be83790d621acc8a289cb0c56165c27682930e9504e6273875f058e237c05d816705520b7418c825d067641dc3e68803068a08f42f9863124da08d426c81388be70cec12191c8858f139c12e85a3067641dc3af8379066e05ec674929109e21d249e6863112d6272c8a28b9b23922aac12f82dd037a17cc45e82a9017a0a043fa82c701ca4bec0ad45f389ce0cec83b85a304ba13c419b80c125f605822f2c9eb06fe26d22f1c7f7131e262c3a9897a8b6b178c4c1455b94021d844ec438d8d2a2102162c0771b59097666b875f0eb228420edc9d90d6e1b6402692d4823f1a841bd845481d352dc4bb408b809a260a009c1db0116139c1be802506f6004c074811f0b6a156c12e82c509a61a5435b86d9071a2774451804d0e1248cc0dc81d7120d0e3627381db002603a408f85b50ab6097416284d309aa1d8c4ec89ab0b8a12344ca42c5832e168c26890770b320df41bc85b90b8a43bc8569145058a215c3d2838d129e2fcc504438d8ebe12344dc42c5858a1d7c4dc89ef0a821a2c2af42c593da2824347838c84bb156c2da811f032e03a400981db0116139c1be85e50ade19a434f9077215217cc4a78a0919ae1bc43768bf322d21f8c12e87f1058a25ac9b08331021a0b522f9c08b09ce16d42f2837d0ade1a7c074811f0ebe06cc75045e58ab616d408f80e90026076c04584e7004a06e42f985e50ec60df41bc926309a60c3c13789d913aa09542cd87e9222517ce2ad811f004a06e42da80e90026022c27385f309a60c3c4ee88a304aa241e93e92fe8be7047c2ad80250b6a06e40ed808b09ce179683b82550cbd15861be95028ab7022c27385b5002603a439090a9023e06d40d88ea10ebe27b42f28904891f0094247411f802615842ad94bd023e09ea2adc56101d2004c0ed808b09ce0f5c2ad875f0e422ffc2f9472189ce134c18689068ab7158407480130116139c390855b09a6241e35192390d291c860908309104e24122adc4e70116076c0748561002641dc8548a09290e156c08985e525fe0954482456181d2004c0ed808b09ce15842da872120ee42a44838a090bca24144a381211571241e2da85610a9e1c8400984e701d2168c26886ab03b641dc045837d06f61d7c3ac89511422487c4b782d9120e04841888ab984aa0842483d0430336251c48347218b6a03a400984e709a61c844d7c9d911471d8c4fe472189ce03a42da801309a61a5435b84d50ac2022c1be837b009a1c243908763129e228c0cd8905128f095410b811725fd228e34a904306820b647d7896b02022172390c9ab0e4227723f4c33f21c51c86248848d116a013c4ca46958d2a27943ac89dc8d2b1d8c3ad8a0c8b6b47542da45e3940a1d6c4ec45dd8eb625c22dac5b523f2267c074801309ce177426889b929a63e444628477139917761f383d709ae1a6c9468a008b6b03a427387610026534c7c889d9118a13448fc89c9136a11dc4cd456181d2004c0ed808b09ce0df40118379033a156c9e089ef128e1d843aa89eb13a627c487785c309a2066446289e90c5226bc4cb89c3116e02dc790455ba0ee0e444f7875f13d90e462dc8572833b0df4269819d2b7609be4e9876313d906761be837b0d6a4f044e9875b13d62bfc4f8419986f217041df40e983b6022c273837d01d206642bb857327821a7c2dc90768333004c0ed897d225e06644c584d309aa25ec0ce89748333) (q (ReplayFast.packedGroup 6 0x75404e825900e2194c1eb825500c6093c1ef801923de02bc8a4960b1b4501c603880bb1315092605d8131142102be1eb809d04aa018c12783df003247bc12c837d06f243bc3ef8051049202bc1c8865309ce004cab390ac815f09241f483d70c2608bc057914509cd09261f483d70e92184c057807104bd02be1bc80af132e23f4ab38826815f0de482d8e6300ee02bcab383b3225102be32681392c16467204ec09d06f20df4124859924c60fa41eb83df13e602bc4fe827b0c1627ac2a9855703aa000c82a960b0afa363c8398f4300c509ee1f483d706fa1d2434c81b30e8d02be1bc837d0492166493189f30b3e166c4cd89eb03aa02ba04ec37906fa09242cc926303aa27cc04e89fd0b3e166c4cd89eb015f013c2ba88bb0d4a12444da409d86f20df4124859924c627cc50081d500261d3c11e80230e9227ac2ce868f1336013c30a88bb136a14e412986f9130609ec0b782a9129a0b9c04e80ae8a730fa41eb860b0a7228023a3c6110add09260f08248868f221c16e8879068d158605d891305ce0b74486890f06961e8a124c3e907ae092430590d3049227ac2b090a68dab452c2b0c1d52b1109261f483d706fa0f7c1bc82490e9e01c405d813113162844129824d065618442b092630ade18f433487468ac30fa41ef81d70b5650acaf74249a41e27f40f08a01047a0df42b0825304921b544c189290d4e1fa22b0ca0107d20f5c30889010ae615840cb87e312991fa64a68317055646f23f1c2eb054d1f861be86850d1e1a1c2bb89ec8f9f232c17088c88f4b0b9c16e89368f474d843c94161a90a05823aed13300ee3a6a3a4c37d1e5102fe01780be8e670fac91346ed87563ef2247c291091d1b2619a94f689330cac24c46b38eee4bea24bc489092d036604680d88d5b0fd4970469d8c9a28c2104c40b041115e601f85788d370ba44df4695882e1f82314c04d1a050b8e1da82e2855b035415645f3805a539a0d0c787034113d621e84f48093109402445eb86562f0a05dc6eb0175179619a946c8bc7098463445c187f64bba2d7c3f70bd5162601493f48ab700c453e40bf83ea02fa2a4c033182914f61fd93f2891f0a24af2448d880250021b9c1dd2b950c862009592863f100c8f242f5880221c2171c3f32be10b061fe8588848f0ed412342af88021f3a156c0312a790a960f4944681cf0df41bc85488177039c05d84e7054a0ab483582f511810ab616082af055a00641bc923d077d0abe15788bb0583013c15642af855e04c450288c5090e272215dc48711750abe15289fc855b0ab44cd82af00260de40f09566855f039c0988a05065602ec038928706dd0ab615280e7017604c427383e706f60f7c1bc82b704b20bd45b1836f141a4944194952908e6120c4e842a5a3f20a9414080e70262004c1568d0f05a90ab605d80e70576583c00c805103c218a2152c0e7057602ec09894d3140a583c152869b03c2300a152d4d3054a266c92c85e500250a9605d80e7057604c4a698a052c1e08f433f832b0d6a0fa41f3837b07be0de4152883528a61b242d786692c661d1c27d863d0182505a152c0e7057630a4a6989d9044326d424588ba81cf01c4073822101ce01c415291f912e50a96038828112ea004c1bf925912f9039e27380710176261c3ae897b01ce14f20ddc1351ea1039e03884e7130e1d744bd8131131e13b44bb80e700e204c44c784e7130e1d744bd84ed12ee174423c8974817b06d42ba40bb80e202ec05e81bb044325ec4c1822104bf49644be801305822f944ba837f12e617043664221930622ac1b9848b12e906ee0988071017a263c05d88c512ee0a044ba818508f622aa05ec187017604c41f3837b07be0de405e8295051a0cac194832509320d444f2897111ca13fc34e847312a6274417092f8817b02f405d82bb06d2046418180bb017a21b492c95cf03060bfc088848f038e23ec45380d7091623ca06bc37b0d36117205ec0bd04a621b205ec253017a02ec99b848e817b0fa41eb82590c220d7405d82bb02620f9c01194bd017a4d840c1817901f230a41f383d7004602dc26b8128817b242c4a982eb10dd02ee05d84e7017a061c83540bd81ae096405dc4e7017a1d74038897b02f601c405e84e70eba25ec15788ab054a255c12f82ad0262263c06b823d0d5a233405d831f044206ec18f825f20ee51343fa8255049e0b8c90d91c8844341dc30b86310c5647248a2806704410a960988071131e283c27682a4855f139c05e875d00e206144bd40e7890e22aa06bc07101ae139c05e875d12f6061445584e70eba01c44bd813101ce263a152c48712ed039e24380e681af139c05e875d00320f7c0c388c120d605e446c806b247624840338e69048223ec1818a32817b04c40388987141a0cac05e82af01ae0bfc1b440d780e2261c06b84e6817b01c44c384e7017a035e0c3825920d502f6038898702622834273818720d602f416b8a32817b139c0388987026228344a7818720d61a4c05e80d7117a0a948a1926b04d6026c4db819714660fa41eb837b1c6e0c0c08c890508ba071c352861281af01c40c18986817b01c44c380bd030622f205ec131141a0de406b80bb017a237c3a489ca81af1fac3d18071130e04c4506894f030e277419582a502ca0de406b809b013a12044db89cb08ae385c08c828906d1) (ReplayFast.packedGroup 6 0xdf41bc90ef003204e44b982ef00a214b416842ef8e560fa41ef8641122a090c53942d18e560dec00c83df00d63e3446791ad132613848be910500fa3b1a154c04d009601bc04e801907be0aa409c82d10c2e186c48a85a30a5a0c62168c01900a201bc12f809d06fa0de4877804b055225cc18d80bb0e9e4f5444c87e50e560fa400c83df057a0b4417791ef0c82245474690fb00ce01ec46781771fc10bbe15e889d10f222643f280bb0e9e0134816852d032e233c5f9816b127a09fc0d882e911e10b4609c8245048623c448a902d032e06cc0d88bf085530ecc1bc956706f20eec894425f8166006404e8051009a0f7c12f83270476496c035817d188e14b212fc0b300320274025806f0e5601441be837921de0fa41ef91ef0c82196415491cf24065104ab385db01761e2c368874f009a04e44ce89150d0e06f430d81311132226c42386250dee4f8416b899704be15b424c42a9813a012c037872b06fa0de487783df07d2190432c801923de02cc02880bb0f1e1e2c1f383d70526073c11d944104be0d84725822f0aea17ec352916309ae559cb1b8995097e2642117c22f15a226642d089f484bf027400c92d300a108ee71b92d28263186c9f1406f8176012c1bc806f0f161e3c3bc8a0d13ca0efc24989a280df04c4025837900de49a41df809d00320de44d18051296e559c4e8838f21b63a5c03e912880df012c1bc83bf047602ec3bb877100960df41bc90ef013a0064028825f00de27d424989d480df01bc4c3849312f501be1bc806f13ba24b421982432ace4372037c3790b3e240c1218921296e01bc48e425f86f226744ca84891322543c23e41318096013404e801907be47bc0e080b30d920f7c00c806b23de0de44d180512a6a14b2059c04b0fbd01c6038816f02e225ea038c8ab02e622d2037c59f08660e3c8a9404b809602cc05d87790f1e1924327806f064a171415b85b906fa0de4877809d00e251b412f82ef026108e60ee821682630c9497e836680e302cc05d864f013a01c2059c04b0b8a170c4cf8a0901661e3c098406f8b8a012c2e180b30f1e01bc4cf8a090263124c4f0406f8b8a012c05992fd00961e3c32782390b8a0adc04e801907be04c41b38329064e32bc71f820f03621f3c15482e1127a24340378944855325644af890f00df10cc037413180960c0c11c40b38b8a012c15b804d013a02ec0988a110d6e02cc94542398096027496d807124b616e42e2837d06f243bc11c865b0f1e1de412fc3d700c65104a1781dd141623c447e88ff1216239c47d85590c3610cc82f42398096496c2e2837d06f243bc026809d07d20f7c3248eaf0c820c74059c32b179101c600c83df23de32bc6ef8649001a004a025c5b90b86166404e83d700320f7c038874f0c9e19240ee804b00c6071c47e890511de1a2415586c1110e21e405981c101d3319411a40b387ae018c00c83df23de239ca20942f0ab2097a025c0710c92027400c83df009647bc6578dde8097012c2af81dd00e219242e1809d06f60de412180e905a20a8c15582a9129e24b445e80b3038208ec11c83471f1a26dc14a847308ee272a168c04b0abe090c03886490b8602742ce804b0abe090c03886490e9e16e42cc809d05a227bc4988689038208ec11c832d068e1b04508831312de238443e83910dae22544e684e10d5d0b4604e855f0096090c07480710c920b443478347090624721a3c1c121650b462cc80710e9e07742e1864f0fc21b0443e8895013a157c025824301d21924168834704761ddc2498920868f08d449942d18096157c12180710c9202744b68235118e13841c8891c81d301c432485c5046a2452025c0e90abe077403886490c9e1d3c2dc85c30b8a166404e83470272267c4ce89970d621f8415585410d8221f4443887905a205cc0b5816f132a233c45687770ba21cc4347804b132201ec4c986d1086e2fe43324731a1ba156487c42d185561e8c168831328da24521a3c09d06f20d1c86d83b521d10d1e2af81dd00e21924327874f0b8616641be837921de02741a389f713ea1f8415586c1110e21e4398823512491cc64fa82ab13ee01c43a793b305a20b5c173816f1292526c45c4347813a1be41c780710e9e16e42e18599068e0c5c39880670d1e237c3a487a385560d3440188810d821a1c34489ee8e9305ac0b794b711491cc618b874f139627344e1868705561b0443e888710b221e4398834d13a205cc3bb89c0868f01c4324874f0b86166404e83911396273448e86870556070411c832d0d820c4c1a3895c8e8f49041a646f99cfe0ea4741468f86f60de46b6455f8b8a14e64b985c3130e4a6c1c8c019296e48f2074c1dd00e2193c2e2837d06f243bc026809d003214e41c8897f12e6157c91e868f071e03a2347ce5b00fa413a29cc01907be00340358caf18b252ca1c8c39103ba01c4324864f0e9e170c2e2809d0a7226742af82430b3b08d4496455f86f240dc81a83a9206514e62e187e10b320aac360888710f222144278d010b7217141be837921de006412f8235121a249449189150a82157c1bf8919016601421c8c1dd00e21924327874f0b72170c2cc837d06f243bc04e89f7141227bc2a082ab0d121b044428887109e21e42af800d04be08d4498425f84860b4481b807b1ca902be63291ee813b027412c80710caa))) (q (ReplayFast.packedGroup 6 0x4264241806f0176012c15f82b10f264d84249449991de0b9c474448582fe02cc0e0809d041e1212249c7a51e9112161eb848180c61202241c17f00de02ec05981c1009602741f483d706fa0dec00c83df056e0c9c0f2848319ee12040318e3704764eec1b3805100d6045c08781870b8e16fca83845729aa1e445be87351fed120e05981c1013a0adc0f2832700960fa41eb80190c1618442df805104760c0c106447da13240c4a168a6082ff02cc0e0804b013a0fa41eb817f0366018c308847d056e1206241942e88fb0f5c02583e902fe06cc308806300de02ec05981c1013a125ca1781d908f905fe025806f0176120424b83e907ae182c0cb80b3038202741ef8493090a06c40bf80e7057e493423e823082ff02ec1be83790f2646dc0bf44978d6a1adc3c9449386fa0de48da8197038212140d8823508fa0afc0bf448587ae009403181b9285e0ac423e448187d2012c1eb860b0166070404e82b70902541c241c00d19a611f2240c2b707d2012c1eb860b0166070404e83df16fa496c23eccf700320f7c035800d253e4394a4c9138886f01aca17443383820fa400c83df24ee377c5be852c8647065c4fc81b102fd0aee4fe82bb139109ee0e289fc849327b445b8487138507164f9859b13d505fe4f9898313fa27ac0bf894c837b18ec11941898e6204c60ee90368167012c500804b0166281402580b307be0fa431f8391031204dc0e293a307ae182c124874f013a1b4449489f313d606f430d81310a82439c886889b0aa615fa0e2c3e904920f7c31f878d140a24a41ef801923de02744f989d90c3610da0c4c0b30492012c1ef83e90c7e0e443c98189140228143a789290da227cc0de861b0262226c31289fd27c227aa0c4c04b140202cc02587910e9e0f7c1f4863f013a0624146829309320c943538929140a0e444f986d1056e04c444c889b0fca22044fe8967129a0b84a7941898e9e24a41ef83e90c7e0e444f989fd140a06f434386d10c360c8c0988c8f1132226c42381c50312060445d944d11b9071615b83df003247bc1b382d71c6e1bdc2ed81c50482225c48041c59d1a3f840398dba826f16f413d40b381660cac19b83df003247bc025809d274624a494b88dc8167012c1f4837d07be0de403780bb01661dec09b863d038a164c97381c506fa0de42c985b3068e16ac1ef801923de24a44f5847d038a0df41bc85930b660d1c35b8c7b086511f674c8eb70ab2077472e443380ce52cc46e434793b210cc4cd4137809601bc05d80b30ef604dc98a83471252012c1ef801923de02744ec847d090201ec03388dd02f23efa240c50f1d0d11f605d83df003247bc0428241010601f471d890106c211f21a3c04b01760f7c00c91ef013a0d1c4ec846f086d11de03c80751add04de025806f017602cc3bd87750e6e04dc49444319b6201cc7eb41378722012c15b80bb07be00648f7809d13fa276421b8477026e01f403d806700ee23742188e3706c2359a218c09d060104de02589d9013a27cc23b8433133606f41ef801923de0fa41eb8379026e3a0473f857d1d1216fc30589eb1d16156410dc1dd1ca904de26c80bb07be00648f780850482020c10d8e3b12020d8423e8431028204da23ec3df003247bc4b38d191cd60b840879591129904de46e8e3b01ca03f409b8183177a1f34a2688ba88ef0f7c00c91ef08df39c410e907e886f11bc87d8eb900f2019c21b900888df10cc2378e8d1d4602140418e3b1a5a0d8408b80fd021e3a547618e3519b63882237c07d00f6019c7f0843782f223721c8c37d06f23942059c04b0166260a1c7c6b70032008c1bc83bf01ae446c02784f109da0342059c04b274602cc04e83df003247bc1bc8fbf07220e3c37c807b075643721c8cfbf02de22ec027899a871f3a0403d90e8868f012c49440d780960de43cd85c7077d02ce03780bb0e560f7c00c91ef013a0dec1bc907f01ae14143b985310a66566c2358347071e51041d4839100ee36d452a9481094202ca1c8cd1b1d0e3a14a3784a108c64cd4404438f813a0f7c00c91ef009602ec83f87730a620d1c29983d700c603f4087817b022a1b14a6a90790ac21f3c033918b1c521be47428cdb1c210d1e1bc837b08d63a0487680771b5e03f40c2817b1ef604d446a40d7813a012c1ef801923de01bc05d907f0d6e0fa41bc879b01ce18f41a38e8121b601dc6d7811701fa043c08a90eb0d8a035c7869079089e256c16e8974868f012c05d879b01ce27cc04e83e907ae0d1c13d860b071e15f48e18cab22190e3e1bc8e8900ee36dc08b810f2b6e035c4da84bf13b10d1e63785c7179102ce48e8067103501be500804b816601bc025899f068e2734242848308ee22fc50494b113710d1e00c94b700a10bbe4bd892117ea2362168cffb05a2124424589dc85a322d424b88bc82730b444588139115d0b461688139090226aa168c9c109162692154c3e706f60f7c1bc846b08de033427f429b8382519a12fc37b06f20334239422f941a136c4ee417f8b36340209cc47b08ea22d2037c04b06f20efc12f806f0e5602ec025837d06f243bc04e83d7003204e4145829b0d6a07943ca805102fe08bc0d98063030a311a0bfc379195a339467a8cd107520214168817f189104e6025806f04be027415482ef02710c6662891ee85df0de4aff4139809a) (q (ReplayFast.packedGroup 6 0x94e3c289b4826f04dc025814906f626d4128c6a109aa1152126c9b5140a1b641a7413780961e142738187060e052409b86a10d2e26ac4db8757146626ea09bc04b0f0a139c0268187029248ac09b81c5135626ec105c757299a26da0e2c37b09aa117209bc04d009648ac3c283df003205e40358183030e0c1c0a4837b0046044c92287c107ce0f7c27f80b504a226ac46889bb11e6246426f8259048204da0bec04b0f0e0c1c0c384d303423ddc095406f86fa0de4037858e82930fa41be83df06f2082c3a7814902fa0714126863d03c2498a0e2d26f056e012c183836882fb012c2f5839104a60a6c494831d088a1d3c14182530d7a05f471b927b136105f61ef8019043247bc1c8804b02fa240418282130c0a071410681dd22163b3403e918684a70e4402585eb07ae094c1268063120224a418e830706110bc636f832505e20b3a18eca050c3627ca184c1d505ef55146d34283809653344fe417d848242220a4c04b24a609641be837921de0134105874f088a0dec00c828324560bdc914831d29420d440e0925b24ee05242b8814302fa512a17bc04b04160a0c12c874f088a0c2418382f6861316e42fb865685ef0134025922b24a6096415b874f004a0da4184829505ee06e48dc927b05a10bf6490824111f50bde191804a8507012c92982590e9e0094333869f0d460a0c17b82fd061206e4191c5ff1f4e084a184c2590e9e0adc00c91fd06da07940c1923c85fb096402680130096009471b830522c206e432b81c70b8a23f41bf88f085ef09641be837921de013415b83df24520c74a508351256d0a0e0258307146509265df87028417012c27387850f0e1e044ec848913f905fe0bf81bd97822ff45e98077194505fe00c83df1bbe47ba09bc0671d0d039e0428bec81c727f423c89c881af58b487240c3801a3a3205dc00d1b5902ce8198f5720723b5c775409d925a261c5fa88de80df0fa400f801907be008c1bc891b1b4a18ea025c09d07d20f7c02580b3038201bc05d820b01c6065c06b8327018606cc0bf813701ce1dd40de417f8032253417089670d2249da09bc0bb0e9e0df41bc894d13fa0a9c2cc92630389030e05980d7064e038c0cb820b02fe176c03780bb0e9e0704025809d07d20df41ef837913f204dc1248283129a27f415385990ade481449586670cde26d442d95070922030c45d424993f2065c05d877b04920a0e48082eb1299092605d874f0492253415389fc8493176c1be8599240a26c206bc0e3032e082c0bf806f01761d3c059804b06fa0de406b89f9026e1e4c8db8901130625344fe89f305d20a9c11dc5990b3e486206bc0e302fe01bc05981c1009602741f483df036608ec07380e90c76012c059806f02fe038c11d80bb0ee60cd424b85db038202740748231001a035c1a38cc72955035e03780d7017503a600c83df01d108ee05d837d06f21e4c8db832281c708ec071820b02fe176c03780b30382012c04e83e906fa00641ef8249042e27e4b1d81370ae616fc33381e300a214b40358283064e03841b3428386fa0fa42ed821713f258ec33380bb0f260a0c15dc33501c10a0e2ed82172af61264a0d81f72c510926071817f0bb602741eb8f628477038c105817f0bb601bc05981c1009602741be8263050619bc0f2857713f2085c11d849318aa5684659423b8cde0a34141837b00320d9c11d8117030e043c02884590b8e26c2071c17f0bb6038c71b8bbf01c602cc0e0809d056e0794193804b003209242df843300a10926071817f00960c0c4fc40e382fe176c03780bb01660704025809d07d20f9c1be837b00320f7c24b8249057e04dc0f289f90b8e1b0c17b805101c61a0c29686e90e6a01ac2f240e385fa31bc1488c251876038c0068c05023601d45ee424982fe176c03780bb01660704025809d06fa0de43c9879b236e0cd415d8291050619bc0f285770b92013c46282fd184a30ec1b9855904910bf608a8bbe85770aec14482fd04160c44059804b00de02ec3c983350f3605fc2ed81c1013a00641ef823100d613c425f42fd851202cc025806f01761e4c19a849702fe176c17b89f9223615ca15dc0b3009601bc05d8793066a125c0e0829f00de02ec02580b30f260cd40e0809d0462012c00c83df00d6030c15d420b809605fc17e830904150bf61f4837d13f206d4353963a841709840bf85db0166027400c81b129aa0d2c10b810f023a040cadc805104160c9c17e420b80de02ec059804b0f261e6c19a838f0a6d05fe0bf809d00de012c1f483d7086e182c09b8483041602cc05d8793066a070400c927708660aee34782ba841709841318ad3092642420bfc0b3009601bc05d848307d20f5c21b860b026e1e4c19a879b0c22125c0bf81c1013a006493b8ddf0e6a13c4105837b02f612040f2925f18de31145698c94890305ec144815d021a14da21bc48302fe01bc05d80b30382012c04e83d7003212142408289050a0afc3c9879b24ee13c425f8063086d12fe04e8211021204540ae4437809601bc05d848309020afc3c9879b0562121404e801907be0c4421b84f114e1120605981c1013a0f5c24080b3038202740bf81e5090a33dc241804b00320844090811b022a12fc2e3805125420a5421944bf809601bc05d84970166070404e80190f261e6c19a823124ee4dbc29b4485890a) (ReplayFast.packedGroup 6 0x19541a6856f1006274c4408250829f0a8c11e837d05ca0d1440187e7235e09ac4e981970d3e4c2a05ac1371306022c0a7823d0cfe0684273813703360dec025837d2a161c0c7a986df016a259a0b0c2a9023e257423a895a816b022c0a7823d0cfe0684273813706f6012c1be950b0e0627640b980b5212209fc3ff8a05112a143c50140b58116053c11e867f0342139c09b804b13b21e6434b82d90169053e0a7837b011608f433f81a109ce012c1be81372a161c0c0cd86d9241605840c580dd26c241d20b0c04b047a19fc91586a307ce04aca9394850662447a0a7c04b011608f433f922b0d460dec0d084e706fa04dca85870303361b649058019066e053c3a691e9047a19fc011816102ee02dc9f8812882c30584095414f866e012c045823d0cfe48ac351837b0342139c1be81372a161c0c0cd86d924160884093814f223d08860118177028218da0d0c137009616d40d0825e833704dc025950b22e1022e09b808b130604dc12484e70116542c025819b061e088414cd09120f2020c03e8bd51b7a34748b8800c844304dc12484e70116542c02582990c5245c205ac94d140e02d411042998096066c1878212833704dc12484e70116542c025837d06f60dac637870322e2066c3518299120241e416d89668337022c124836b06f604dc273950b00960df4637870320f22404172894c82ff253c172890481170924273808b00960df41bd8379009a1df43b5817f033643bc14d82fd068e253c48282e520f20444389870308b64d446538c17089e26da1a3c323023e0b42191c25904a50bf60b2813700960f9c1bd83df05fa06fc0c584ff04b246b412281c685fb0b0c1228243120a242c47588e71dee1b5c0e082ab069203a43ff861712690a6e0b2813700961a8c1868a070df602d40c581b5037e0b0c14d907905fa25ac4b08963063b0aac3a3825085fb0b6c768834712090b0e18d831512e10a6e122834b1209071e48288f308f223da0cdc19b009502d605a81c482ff012c0bf819b861e48d20bfc24909ce012c1be819b02fe17dc2dc856e82ff04dc477824909ce012c012817f061a1c4c0dc81c682ff013412484e700960a6c8b88645052e05fa14dc24909ce066c09b88ef0116012c01287270ce2071c53481b924ae281c489818b219e07049718230833704dc477804b004a1a7c351870f0e1625f449d81b908fa36ac818819b03e235fa124c137009600943a78249071a1b645e6825f01ca4f4c92a81b9050625f4477893b1226066c120901c8507012c09b838d04be4f4c026922b05361d8c4a78905048a0a0a14dc04b11f60bf44a28283838e0b9438c907884bf26bc4c142498e9e04dc02583e907ae1a5c92992590b6a1b6438f925d0e450396187924481170a0c045804b01ca04dc026922b03b7494c1c640e5826e012c072922b0b6903966378c3b188a33ac1a185248117022c09b804b06fa0dec27380e50e26076ca85824883b7012c026877d0536076a072c4e70116012c072804d0efa0a6c18e92351209082e12f89ca81cb022c27380e50586082c191830886d7091448043238586012c0b9831d12010c2609b8982858731bc61d8c86841704dc273950b009645c410940e5809627743be89d881170a0c09b804b0d7a022c2738309188a48ac3cc81db063a039491a88fa83b70df41bd8c3d0e050396141808b09ce0c2462281370d7a012c915879903b60df41bd831d0646039447586df188e1a0a072c90b0256049c072804b07ce0b0c36b952704161fcc9ec8ef7140e02d41a5c8a7068f124447943238506022c2738309188a04dc35e804b245648d43cc420b85562264244820b12e20c6c35784d909b6097c4ae420b90022264025831506920d3416c82a90646280c26d820b12810c8e4a980b51375076e02584e7026e076c18e923511dd0c7618e8c3f1ace41e48b881fb1fbd0c766468bc71ad245c40f88ca483b7012c1be837b0e0630fc6468bc681171af409b804b071a076c915876301150c26025813700e2096435e8252850704dc02586a10d2e0a0c0388253053704dc4c3817313b90a0e02586970d420a0c14d830585a2094e7fd94b704a50a6e09b84e7071a012c4c389dd11464f4c49682430a3a3f62141c04b0d461a5c35080230e1e04ac05b8ffb296e094c12bc9dd08ea272a129c4890ab9076e09b804b03b60e32128c6890b361b02126c6b50d6e0e32105c245061623dc26d890a83431a5c915417d809605261bd882881730dec05c413780960dec0118307026e094411e824d0cfe052426981a102fa3ddc141932528aa49fc05b414984a208f4126867f041604dc0258307029226ac26a87251eee0a0c14d424d8416012c0a4837b04990946105813700960c1c0a4837b06da09363c382511355082e09b804b060e05241058253049a0db2129c25304160524025824d8f0a0932129c04b026e095c11e867f04a60a0c183829b856e0daa141c30707d20f9c1eb837d003e0f7c14b8325065232dca9342538416012c1838149056e094c1aa832b0e4a13544dd4253841604dc025830702920dec1b5876f04a226ea105c04b06f60944025814904a6082c27342538292094c02542598162116a12bc04b06f6096408e927f04ad09361838a050ede093212bc1370096052412b4259826e0524025845b04af094c0a482571369)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c3c1894d0eda1ae4011874f07d20df41bd83df0e0645c4341869f13d646bc480813912ce0be431f8390813b008c00f804b0eda1e0c502831b0e9e1b3c39786170721022e025801f0f061db403785990046281418d86b905561d3c09b837d06f60de413086a30d061b3c380808b10fa221c44a88790e5e01c430b91b52745022e360868b23ee26d2038c34d02de281c45d402586160daa011c01f00961e0c184401f826e012c00f807109ce00943be8987026e007c03884e70096008c380870d12f60df41bd804d0d061aec23f897680e3007c09b804b004a0134038838d24561a84182898680e30584012c309003f007c1be83e9004604dc045824d07be0f5c025807106820cfc33f8cb703420b5c3a78013004a018c08b80c903fa092c667819d01d23ee408f864b071a08dc04e40c986820cfc7df4025803e0df41f48023026e022c12683df07ae012c038833f0cfe32dc0d082d70e9e0094064814f02c21c841c686d92466084c0dc409d813a1d8c1774161a4a6012a0a7c0c9003e0df41f48023026e022c12683df07ae012c038833f0cfe32dc16b874f06f6085c07482831e621a5c22386831f461b7c17288ea8193007c1be83e9004604dc045824d07be0f5c0258071067e19fc65b81a105ae1d3c06480e9023e0e3412a817f1e624d843b1895e823f007c1be83e9004604dc045824d07be0f5c025807106820cfc33f8cb703420b5c1bd8697088e1a0c7d186df05b217740ed40e9a97a1c82064c01f06fa0fa40118137011609341ef83d7009601c419f867f196e06843a7802504aa494c0a787210d3e06e2038c08b026e0934011804b07d20f5c1be802506f6007c1ef80c900e20d0c0b98a070cfe1c240d08cb720f203a412a814f11f61a7c0dc886e81d342643a7801300960f5c0fe819d0ab2407a064c08b0e9e004c09b824d0046012c1f483d706fa0dec00f83df01921c240d08cb7213203a483c811f19c635a40fe8fad0ab2067208fc04b24a642643a7801319c6008c0258117026e0e3436c923304de154c2ac8dc303ae3602074c08b026e012c1219253071a4f4c490876312590326011867f188a045c08c96472121022e011804b06fa0dec273870d0e02032434184d501150326011804b0e221c543148bbf1e964242045c4e701161ad435d825304ae3fea045c08b01921aec35a8876819304dc038804b00461c04386871506fa0dec341867f188a08f431481170531022e01184d50095008e02583d70046018c185813701160f5c011806300960c3c064898f01d21c943b5898281d304dc045804b07ae008c550806281931cac09b808b12f60aa44bb80c908fe261a064c13700960f5c0118063061e15444c1408b80960f5c0118063061e022c07484e702c227642a889dd023e0324182413985460b64439826b047a563208fc08b01d2139c025894513b21dac4f283d70046018c187855113ba1a3433486df12be0b6418281370096071412c809b00e2273a074c04b07ae008c031874f01ca2762045c04b07ae008c031830f01161d3c3ad876301ca2814b0a89fc8117012c1eb802300c60c3c273816101161b643b4876b019227f419182d08117012c04582a9023e04e205ac1c101d1022e2738161016a022a0b0c04b07ae008c031830f0bb617fc0cd8ad30c52424205ac04b0dbe0b0c05a894d12ce05cc15182d906921ffc44a8a0514060aa426d89c8816b05cc02583d70046018c187855102c20c8c05a894e82c3012c36f8160811705cc02583d70046018c187813700320f7c39386970116253c05a896b037e0be4035809d01fa484205ac2a3141a0b649e887ff112a280ca6084d9045e082c46f408b80961a5c1914023816a022c011814f809a012c915813706fa00641ef837904aa093c92990ef23de0e34a5084e70ca619542b781d5029e23f448288e711fe242c2cd861b0daa46820a7d4a1104e582c82989f113d2248c30d8da68047053c09b804b0d421a5c0118987091225d2011c04b0d461a5c350814f004624fc244894e8047071c151814f02e6012c35186970d3e02d4045823d04aa093c01184e70ec609bc482817f125a46bc18b92608047022c02586a30d42008c05b8667009a04dc387812b0252077c0e892750315071e02580b5011608840df82fb00961a8c34b869f0d4219a409b83e7004a0dec1ef837904aa06e49b082cf09fe0e3414a847309ce094c0e3865302fe21ba110c04b0d2e1a7c0a780b5011608844b0896b04aa093c3b188eb121e0b94150422185b20a8c3428315029e05cc045823d068a200c3f3826d0136012c34b869f0cce02d402683e706fa0dec0118255044203e4094870309ce1d8c13791af1209088602586970cce022c09b837d06f603040bb812b0e06447c27383370719053e05a808b00320f7c0a78165049e16da0a7c13712f602d4045804b049225140ed868504aa093c47d8921062e053a0edc13712f60a8c026823d00960df41bd922b13ca0c6c11086830dbe257c16c834510061f9c0ed85ff0bee23ec8d789d2849302d4026808b026e012c351922b0492194c32884e70f4e0e32124c0b5009a012c351922b026e25ec04581db8492076c2734249809a48ac4f2831b047a0df41bc874f0c9a19543be856f0b1e27744e9831d13a908864bd823d06fa1ae435a824d13aa277427382ab0ca6) (ReplayFast.packedGroup 6 0x128c036449d8a4e37e224cc3f307ea372a24bc3b12bed0dce2eb8372892700c46a1448988961272242cd1f269a3732241c0031a59120609e93fa88ff1914a2e447d8112029223cc0e10f7d11d60018e6088d7000c72f445f8402502222ed20f0f35116e0fa8e6a88b33a1c1598e8c88ab11247424447986a10de08c820c862b1ce418a44338dfe1e4a1f8d4e108d612a426b4147828e56fa1f4c5db15a6069a1f3c5d318210f7e445910687af0864adf43cda202480c81c439d812a216a1c8d32d21550e3ea7e8124871b000c706437da7023cfa1bdc1ed03d242621bcc3d907aa1d0c0a5850285df10a4177437389620a2a177c4b10bb20a2a136c6f50bce01b20d3c42d080e174c32181a703522df41368be905dd0dae2e9931c869b0034765415782ae10ac6ef8e4286974af47219391295a05721a4c28703950d1e253842b05150d16b1894648687004c14f43419cee000c84243319cb2000c81943239c4a34347ac431d80720c6218dd0a91a1a39e218bce651a1a412a0b5c02f03d205aa18ac57b0cc50c3e3fc82ec861700e4a0893ec861310a45be91d905150c16a0794e885db07a413486f305d90bf61db931a85f700b413042ef8e3a182a065d1e11501004e00980ca85ab004c5b442d180264bd2163c01317ed072e00981ca819f004c06741c38026070a0d4c01303510b0e009839c8583004c2f142b380263632155c0132ac90aa600993388543004c956429d80261b6a14dc01327850a6600991d6852f004c22f428f802646ea145c01307e10a0e00991a2804f004c01342818e821ba213fc7390a6d09ee80b901284c70254a41424d84c63134126826f80064d12136c0130c86101c0d4854d041a4ee2135c1f52b81098e1268d6484c3112478281da84bf0934129425dab9a359c03e8d1484b331346b34253989a3592126c24d1f8909461fb91c6849b09340848f510242046c7e18fc91db6146c124424d9f860934128840900c6079c0fe811d04a63f041d483f71f523b6c01985591ec1094612681d51f86094c1d48fc91f821bd41288fa884af4fe41c04253849a4e047e741d783ae38ea128c1f72ac1093e2508c72849b075c71d824b80fa3efa124c3a91dad075e00181d6833b004c085842d27224cb40218059240636340ae8289053a06740f2423f80264cb420580f3035108ee37382d2846f128428484c483af075c2ed800d1f8508be10c963883b70fd45f541d783ae3f14a7e92031f863ea47e083f3075200cc0ed811d02163b6c7a8808904d22cec226930883b7480c7d480331f92076c7a8822b8946082a110c033158d082e224851b0a79076e0d181031f963b6c250850918ad075e6868fee838f1104a4141c5907e1edc00241bf8942142429e419d8026174c20581a90c8610b402c8d8d033a15342c195b5263e53b433141a78ba61944216822b16fa160c0ce41a1894e4eda0cec0130ba610b402d8407260e4cca0cdc6f507ee17b41c98c8283331edc2c3417f87d631aa0bec43d087e4d542c8416f8d4a0f320b5c2690b0e069a0b3d0e1001a3a1a053c0a721be113478840a78892112c78540a3876a10d2002c0a7000a028a0b0c08300ee40740018e52829f0ac4ade4149a3fa541a09cc1390292020c03a8fe9001a39120a4c1391fae308c7ea413980e6020403f8e831a1a437209bcd6f1ad6359c03e8d0d1a29047e1bb84a1102d03a609a85111035038e0398e82819301dc74040bd80ee3a22012c2e7004902e60fb8cc0816b07dc5f3409d806634ca045c1c10c7901c61448ffe80df0a2c14b83688097149c28e9056804b1a4c5f98b970ded008e1d583b522a9007e11f9261235d00669cb92010581004e012801f0026012c0cc801905660142009c04b003e134c03780b9004a008c009804b011626dc03880b4811701bc05c808b0046004c2738759017a027416a40bd80de02e4012804d0046007c02586d9238a4f4c359922b279e495405e806f0046004c1bc81670192019c81e40c980de008c12e8012817b264423c899281731b9401240b5933a0dfc4f6409d804a012c038c69f0b7201c2045c025026e012c04586a112ea008c009869f12fa0dfc37289728117009404e85c50115027604581370a720092045c7df026e01c44be80230026007c025897306fe05244ba4071804a012c1be955a804b04dc4c1801f0046139c01289fd0eb2281403789b5118a038a037c17d003d00960118013003e0a0416392590047012c00f87830efe01bc04e86a3017a0094011808b05561d3c05a831b017201c205ec57b06fa166405e827a8173200c440802301160aac025801f0f061d3c360868b0171009604e80230096007c3c18024816b007c025876d0f06281204ec01f00961db43c18a050096007c3c1809d026e08f41ef83e90eda01bc2bd863b016a4e8a04ec09d0192008c18d808b055601bc00f804b0f061d3c1bc896701d20d34401888104763fd2074c16b037e2372064c01f00961e0c4a6409d80460c6c045806f0af6007c025877f0f061d3c4a682ab06fa0b6443988e31006166413d87e70d3e15d40cb94d08117007c025877f0f0627f2037c01f00961dfc3c189fd0046007c025876d0f061d3c1be837913e62814037831b0b32022c4a6868d1fea21f443f8887112a1f9443c809d0192098c14789670b2e1b5ca6d40c98096)) (q (ReplayFast.packedGroup 6 0x16f66f391cd01f635622d9c5fb15dd1676a208d9d01c616745b585ab1d6a3a0c72e83ad0aae168e0f595c08387070c0f2459d81c604642ce458f8d7e163a2ced4412122044c6ce802d07fe167475a8e831cba38641d681e90aae3d822cec3ff00ea168c81b90f70aae0eb4ae0458f88c62d6a2afc1e904d21522286c60d27724eba148cf65034f420466d907a82d70fd41d4948a81c707740f080e30c860e2c2e981a70522102c11f80fd0216040c14c80630212079c71f816b049a021473f86f91d0a3a1c9c68e1082d7174c205829901fa08fc02f8e5d1c8a3a647418eb30b1e3ac419e9029089e09a41fd816a8523069c02e82910c86174c2168b7d007232bc035814d08b300e42ce430580fe3232148c0e31cd20a4407180831a310a46a2083050716038c14881a71a4639747418eb103d640f4aa180fb1c310fa6227819f84d2067c05243058716038c1488101034f1164a7e845907d2038c1c58c47034e0a44216803900d604b4286830504be02140408d531b5a36cc69b83a92a8d0c16623907f060a3fa403f8dc88a1b10b401c8caf00d647bc021805b0c86174c1508319009e16cc0f185bf223618ec9b782c7011a545c0ca860d0cd6587a182c3051ea201fc6ac430596d610b401c806b025a32bc1828dfd0a1a2f7488d450d80fe160c80094c71dc10c165b5855f16ae35bc1828de70a1a4d022afc07f0b06400c8d48ee088b3190c2e9855f00b2102c22c842d033a4af4021803916fa0a840f1936f0b2111662af83e901c60e2c2de824d010a39fc7148e550df20fcc01984591d0a148c25184550a79116602c80e30c2e047422c85c98dda38422dec0e31ce1157e1f481a7024d0a4665885bd2239069e1f4855f00b610b40d3803905220a3403582b302b9157e071838b1962157c2dec0850499157e88c85bc87d3190c2e983e9022a157c2e494408abf17442ed8ad30c86174c2f385d107520fa408c811501c6157c7148d1b1d0a128c016820a8abf038c2e883e9022a046404195ab1a2e00cc1d4840f04c10fa62e880e307d2043c08b81251cda045c08783a91ce6157c7158e130a363b5a2afce270946336c706851b0abd16ee7148e850bc638421f4c5d101c6190c2e983e90b9251041d481130bca56ac68b85bb1a2517962e986430b925104041802d1c5208ac74243e98bb6174456986430ba60fa42f3944087d30fa42ed85d115a6038c32185d3075217942f3c42d257e2df4a3545e58bca020cad58d111a26336c68e45e59c523a1493385e399b641e21f4c5d101c60fa4a2083f3075217746888d17287234740188269089a4c2499345dd8106395493390790bb307d4aa645d181c6190c2e98e710b93016c2168039257e2df4150946a8b7b2f740d38d2281c707740f080e28b6f01dc69a40e381c60e2c03d824d0b6e03f403e907b00fa0e2c03d824d022a41e41d4838b00f60934087807d022e16f48408cdb1ec916f61d4807d1dd63b4c78885bb806608aa2dbc0e300ee16d603e8d948b430fcc1d492e904920d84290908a81c7038c2d081e129fa0c3a2d0c1e10b42038a2d5c07520fd16a608a8d9c8b4341fc08a839980ea3672071c0e327020e64218d07f083701e47e34399a142038c087811701fa424485b83ab0ae9038e0718d9d00ca0c562cc957281c7038c187c4770861038e032944101c62dac848803708361684214830f01f60eac2d495ab1b0e3564224803309460e0c29e88090a3a20546f7831507310c3e2d080652882038c5b590910b3e16ac44585a91b6256ac6c38def16760cfc18788108b57167c5b58065212200dc1bb85ab2b56341c6ac45ab8062015403a85a300c240dc8798f7d0f521eb4227927101121edc3ce45a181c601942d094408b5301d42d18ca121e5168603280370b4200dc03a90f31eaa43d22d0d5ab1eaa379a176c33f0de64b3c074c7fb05d9038e0328bd101d211dc6d880e31fad03a62d0811301d11686203806517a206f432185d308520a6c9ca852f041a2f2461a860f0b5216ec2b891fd24862db46f740e98202167c032944121220eac2d081e7186a168c0748de68b4701d40fa90368b431684aa68de68b4300c4aa68d871ab209a4044844d27421ed405240e99ab237bc25280e88b3f34fc03a8f0e8ac3147c2b0459d8542446a2cbc3ab0011164e1d5853c8b23190c2e9828b08821b74371860b0b5618ea0cec11700b200e4150819c8377476c1524133826606ea2b2ceb50d7e3aea071cca30b2240dc2b280e28b23017c0cb81a701c50e3e0a5888886130f6430542ef85de0c22092c23f071e0454205812503510c162e98e191a7e016c216840b051653f4092416b860a210c41f86eb0fae1edcada854f02d5163e70c823f1a7d161e7ad9059076647322c1c1eb204915d68508f6d19b63bfa2a5d51f0ae9110625c854b0882009a2bac677097219b42ba457f8122023c25c457780ba023c01345718c7a4934118456f806614f22b0c4490a79157e01983710a790496216805b00724fb495e822d01e604949a681430a96009c22080988abb07a481242d583520b5444845518816018a057c039015d153622993708a83081cb0245398892154c1c045258ba6191431d44ed85de1a0a273c20708fd0dae203864506d5136e6938be32bad13666978bef2bad12fe68c8bcf2bad125e1c5849680db) (q (ReplayFast.packedGroup 6 0x447c07080ff05de191c10081a706324f7c01e854485df10942e98b7d091e0514234858b0c72011c281801b07b2555c38c82ee8a8b4f7c8fd835d0a1b14d4088818b08ae536443b413b9b32126418c83b502760f2420884151a2e349c68e8d250892146c01994690dd61bcc267c69d1a5d11fe1b285310e724f7209dd3df027635f21c5ccb91a6504ee0198da31b3e0edc130409380ba191c0d384250ba62df401f81d1223e04ec049850d0a8a009a01ec6470402069c23f84cf00790c6601d90af0076366c01d80771cdd096e0fa908e81c707ac83e40c981924b7c87440c98192348403e8dae8193020c064403b8b42480c12d842d0076038c1c58003055600e462383188b4316841c5825b01c60efc1854319877e0c622d0c00304b700ec12d85a1086310c473845a180764e049a2435583ea16721a9d361231d096e01d838b049a021403d8e6900760e2c1268081270254ea114c73b06aa4f720d3c22906a6096a01dc03b034e16841558c7d2bad16860d38e710b4200ec0ea81a70b55168601d9203034e36720b5c53102d510a69018d9c834f00ec90185db15a6069c032842d00064d3495f95d7025a1ae435b85250852101c0d4849f0b42020c63845a1875e176c569840f09b62f645f7851507e610d4415882318d910a621685db15a6575c95f812d00ca4d3400192030852020c64d8ca92036329a2c7d29d1489069e0d3803b03aa178a25fc0771cd1111e03e8d188853176c56984be834f00ec90185db15a6069c03e84be834f00ec90181d51b2905ae21485d30c8a37ac39c8525039a433c11840eb889e00c429e403b8076069c08a816b085a038c1c58481269a4afc096854901d6111c81b8d871de2411c7ad90590b060ffc8d44447885a4afc096934d090241fc6ce81eb21420ffc31295e081d70e2c071803b02d6069c2a4934d090204540328485088e163c0418d3501d632e46c5458f86623bac7ab85a1023240e2242c3a90762125c04190e2888f0e2c071803b02d6069c2a4842d257e04b49a68481022a18a40418d35005e03ac1f9848505fa47fc6a88da1105e551c5228d9f088e36a2242d34d022a32e46fd40eb81c600ec0d38115071605ac2a480831a6a10b495f8143025a4d3424080651aaa12146e7808901d6101c22381a91baa12a423983bf23f6163a075cd55094a372c3e380ea8c530e2c071803b02d6069c2a4842d257e04b49a68481022a365477c908520f63d9484183f900560bf42dec089094a2fea0d3c03b034e045c0878124834f05ac07181a720fe3674848855d2176195481241a782d600ec071838b034e15261df9530834f069c0418d351afa020c6cb8083092e07a41348da31b320fcc2a441a7a0f2365480e81f5210a41ec1d4859c82d7000c01d403d86ba08049cf87132a3e548201dc0e30ba6069c323938102d600f4088803a8b0f55bc6e44547a7ca42847af859d204900ee11e867f07160efc717803b0a8e39c407d81130b0e0eccab391368b0f42442de85871ebd16f62de8de48b0f313c85b8587142e1ea440a93d7217100f60b581a701c6191c2e9803d00ee0ebc11e867f07160efc717803b03be151c7ae8b5908c639d201ec1a72702346407181a7270205ac32385d30079151e2148b7d03a2447c21482290a8d00f624b823d0cfe0e2c1df8e2f007a00ec0ef80fb022618a431e842916fa447ca0b85478a8e493231ecdcd1b164a9c6f88d5b089200cc251853c8c534d3c07d8d508b6f42dc20c90b8834b077c13a419984d2285c05f81990f5905ae0d380e32702191c2e9816b034a52e41ae8e712b060ec42db8d111a3e349424c92e901fe344a2dbc3f90c8e0d742e994b91cda03fc7398e0f25d2389a0d2c16b01c6069c9c085b72b06346472983b10349116e22d859c8b6f348c74c8eb51cba4f9431241bf9ca6069622d859d1cd905ae0d393810c8e174c0d294b906ba03fc07181bf00ee126424b8d3502d6353c6c192e91b1105ae6cc8d51005e05ac6cf41bf9dfe42ec2db93a9037e3d6c8238c0920ad16de6ac8dc91bca0eb45b592e8837f4ea4850802f075a3db4a4590b6834b069c2db80e3270218a403b8d9701c618a49c08077092e34d40d28d83037e04046c441bf87e600c42279319101e47845408d93111606fc6c541a5a702038c314863d00ee34d401782690ca236642ab93031022203c3eb87b9034a003c22680a48ca3040424c463d81c601dc6d14629a70218a432886631b0e411c9f2863c8cc74e0433193e51b39198e9c08d9d2702194432ac3b30b3a4282328cf5f1bd116de0d393810ca201dc6cb938100ee3544071938100ee125c2db8da30caa079c6be80890c8e09a46cc83f319b64c0c6cf8809080e472c9868a9f11061a7c6d0827d0caf252c159465581c601dc6d18d7d01c601dc24b802f04d236641f98c148ca3038c31490bb1b3a4f946ce90a10c7b0eb4aa646299e6e3bc47918d3f2c3218961d6859d8aae576a0d3c0e30b3a03f408a810f034d18160178269054a1f5405241a7822e069c73883af0c0916ee2dd8e7e8c0b39cc7078e271cd6336c73641a78716181403e9079034e0ec430dc2911df1069e78a8903034e3e0a302d091216e428485d83ad0ae917b61b085348bd70fd437994932779179e3228713175916762ce85e58bc616d62da8d188bc701dc2e8c0831cd1) (ReplayFast.packedGroup 6 0x168c1598b57076a55a41f9915b101e478404295871aa5168e2a3803d01c6094c0b293df0aeb00e4001842d008601ac657959702b9097e2a3803d010a097a2a3c03d0a8e4d346b2454781c64f7c129803d1b3215d42a385a31ae9151e62193df0bb62b4c01c8003085a016c95f91ef0286168c2a38df28b470fcc1db8a4322b515d69ef8033076a15d46fd8d5d094a082a2bac3f322b647fca7c8da08a8f3214254846d086f101c2e99435074a32dc9f38437278d097e0018dac81c700ec01e800301c6151c12f40e384a6176c569803d000600ec071857507e6168c04185a68b570e9ca9845a7885a4afc096934d000643b47bd8c9f2352502c78645a38076366a2bac0031b8e020c86d4253807a068c2d18253007a15d42d3808527be1204001962a8b4f00cc1f982fd23fe20bc0428081076e0fcc00195551b6915d6129857500791436042850c8b47094c01e8003010a02046d645758076151e04280030a1b02046d74253807a12040018252807b151c286803d270210c22b0cde90d7e37ba187c30f223a32c22a5c3b90ac10666015844b033106ee0dd92c685df0fec1774547807a14342a38e3b27020214734454780f600f42868525a702092a024c3a7009247420e4c1c90749143601e934481c7038c6cd445b8076032212dc25b20450f9e1dd95672259096e12d8d9a871701ec126403d807a102c08a810f022e03f49c080590ba6176c1c593df2576127c1f3845b21224284286902b20ae3bc42478f5a8a1b14348ba8f931e6643cc2ab8089089a1812286d0bb077215d2247c3b919b5116e22d902b20420edc24783cd00fa397a247c51b089203ac63984151c19116e220845b091e12e603e8e72891f00cc105c3b50415116e01983f320f2029c84583b50706203c3dc91e115023dfc5bc8f10888341ec03e8e6c87cf174c95d93df084a00fc22084af0a620f9c39c816b282214940bb86d309f9110632285d3257610942a5860b0dfe110425c843d14690e2e01d90af007a4e0401d907d00fa39ba18cc0751c310bbe963880d1841069e75892711c31069684590f32c2643d209ad1752312584c8be4093889e224a01ec03d02320c6401e809327be424409a81a52882069c177845b1cb90bbe848813b21ee01d475a41a79b0e37a46d88def0aae0ee435f85a710be1f4415281131a7d04d60498319007a2c4c9ef823d0cfe044c1c590a11b3a0ffc9f2818d026a3ad20c6c02d07fe01843d691ff191603b47784135a2fa3e5c09a95e081db0ee42ce403d81260c649ef80ed007a30146918e5d1d6a3a6424793a90772155c2d18e82807b03b4049831927be063401e81a70b562dac112cd871bd237946f785570772112435f8c5b0701069e18c809301da063401e93df084a174c11e864704020d7422f867f16fa069c11291fb223e038407f82ef0a1900f69ef85e7007a36749ef8547005a0ee403a90f321ea174622484a1037f141c29e418d81264282076c09306324f7c84880ed1a46397475a8e9902770ee41aa40ed8126424418c93df007e06fc07693a9031a04ec2a3c07521ed04ee09d845b80ea40da09dc55703ea04ea0c6c319007e4f7c04981bf288103b66c38de91b6237946e480330aae07a41dc844916d60e14a1f91d31012203c134800f031a472c8f08d3f0aee3564251940301d906fe6ce90a121764f949d481bf0276155c77883b92a9906fe71783a70a8d04ee1dc95c08127024c08c813a82c734a468b8d1f1a4e34bc019855707e60edca848a44827704ec18c93df02c606fca129441076e020c065859d1ca906fe0b1813b1ebe0eec0df41638276024c18c93df1a52345c68f83b70aae0fcc8ad88110f3e058c0d292c11a5d058e18c93df027634a468b8d1f07e60edc8ad91ff105e024c58985db15a60e2c0b18da9148a349a09dc09302320c64049813b034a4f7ca20807708b516d677581ef1dd9116e1da942707e6105403e8d7f211600ccaea82fc834b083461a413b8632176c569809307164f7c5898113082a01dc09d81a51b450e2e32384250ba60acc9ca801b0716036c0a2804687172df488f41a586324f7c1da809302262c4c0b181a504530e2c6c541a587e600cc17e91ff105e553c6d441638c8e0dac299871106ca058c3cd82890d321b2a0b1c64706d614cc388836504521e6c0b1869914564b6209dc0770c8e360c6de8d3b04d204ec6e681a50cad04ee6aa84150a1e04d46aa84a51b7a360c69d822304d202249b187c50f861edc42480a5013e11ec27240938bb62b4c09d809308b61744247c319084a174c323820108be2df4247445b80ee04ea135ca35053d024e09d8319012601dc2da826b0bba032c9ef9425005a0edc2ce862484d70fe47af845b076e397c749855704d5116e0168f5f076e116c312c22b1c4916d609d80771cd9032e65a8e5703de3952049c3190276032c03b93df012616d22eec0831d0916d6a1280fb076e1772049c0fb1ebe0edc0498e5f1d26176470d409381f6176c56983b70b6a079c04945b5aa86167470640cb82760c64a2083f901f616d403b8e9b1cb23a3c70a8ea5142e112c06587ae8b6b03ec2ed8ad31116024c0f380771d36385420c8e9c827704ec2da45e3882a1686251844918f1162e03e8d268a8b07a46ca413b8bb62b4c18c84250ba6191c5be813b0402117c247c1a7044a)))) (q (q (ReplayFast.packedGroup 6 0x46c411692a30c0a21dc22280ad08f60a0c46988d700ce136a15ac18b056a052c276d2a305b912c60c385350e8612c40568283131a13660ce90c0896302dc355936b003613b2243c7db1b510b3e13882ce804b250c01289de88f700b4aa5443796d63e748bd8c1b1bdd0676845807d010634ba06cc03d011e037407d85d308760b942f580a90c8a013490681d910b60da4a4291f701b2062c0a2863b0c5103660bd80d90a690556258815482a31094315819c811f05440474271954641945d58755166d023e054808f087609c4219ccbb061d0c2635d954084e300f4138803f051a0c3a167c2eb2139023e0478151887600fc21280b1995e0c3a047c5d3087600f4172803f01520134093805d011e15dc966843701620544141885b09fa47dc35082cf2a5e549a0a8c0a9009a00f42e9843b05ca049c02e808f259a0542172c4251886399a146c04d084a4ca4021862d2a3902a601e85d3007e168c2f385d3084a0c2419980dd08760a141b1818b007e03ec01e80a9051a426c32a862905ca47e429a833704760cb421986bf168910ce35f8b0105b22c6a196d08b218201f404184d885cb174c2128333213618a4926839b051a2df401e81930e7618fc19682e5144e185434b859d0866121c1708b31143e11ec599448794362b6c23d8adc88672c1450e847b160d0b9631484330122198c14182e5090d199657282df1619121e50c8a9b090e2a2a331c9650caf260416c894a8c5318a484846558ba610941848333087600fc84d8624886710cc99087928bcf10942e98309007e0ccc84d843b061d02a621285d3051a0ccc01f81931c5e014409380a900ba179c1418669277208fca93465183de368a323c3b52299190e1da91128c774a8c1a782dc861300fc01e85d30612168e0558574861300f421d85d30612168c2c0c42516fa17ac01f8e2f039e15c41cd858110b619d46a645a3807a10942e98b7d061217ac07d920d007e10ec0bc81d9039e08c42b891f50b4618ec141907f0c7b18f41228241155918f6528824314d9168e314863b050618f42d182df05b62b8a2d1c5a3161518f62d18a6c8c774a544c08243124d18a683c807d01063472312d0bb210a183e03e80831a5117ae94195d6861300f401f84250ba62df4093805d011e15dc13292cd086e17ac18442dd85ba406458c42dd85ba0b9c1708b0885bb2b5416e8ade8c0b2aa456282e1154d0c26093805d04ca023c21285d316fa064c8fb823f061117ae093805d04ca10942e98b7d007a023c966843b02a307640a8830f861e097612e95cd010a59022f3c33316fa463c165823e8613463ca9386a1061117760f78d9c85cb0b9457182df161513dea8d94d909ee246a2d3c91b046218fa2d1c2e514ba0b6453342e585ca0b6c56b454b8a96424209acde9026a44da2c8c5910b3b339c58182d9163916465a2859b1681152e2a590948b1b0ed48714575835a06c401383dd0c1d0d8e1ab94fb06564e4a19bc42506661d0c24f4333866e0ccc31f408b96fa52d41b192b12382022a2a5c79b213a14545d7452daae637a227ed55301a112661fc849889d71ce4298879889c72ea45d287591669127e212863b0736140a240c30b0be21a6c57382df161d0bae24082eb15fa0b9459c42eb85d60ba456f448194b62a4c1738a6a88b3292c51b82eb147510ee0ea803c886f3aaca42927886170cec56c85f084f7464c13d41bb8aae06ea15fc7190d05096684586bf21fd08fe9b08955059d08de293908a845b052c3a184fc83cb0fd411b41d7896e4d520cec4f70749063e0c78d52824b118427140e3894617aa01ec03b007a000c07181d7081608fc0ce81a9024a09649f6822d00064cb4087805f0ce600e402d90af188615d427a852d03ca0afc2759435032a009c21d887683af0c2c0eb807f01c608ac01e430b81c636720ebc0e3086e3f1c0eb803d00b60994185443781c600f400184371f6640dc6c39057269a100c82c8583208e00b4240443783ae038c01e822b086e2dac6ce8fc703d600cc9ef934d08b245d48be848180c2581c3d74459a16e07ac22c9531074e167222cc1eb0aae49c477f443781c64282115c00320fd075e071803b215d038e01e8039000610b4032805b0076176c56980e30456102c11f819d265a4fb412c81a9024a043c116859103ae021481a430b80b6310c9ef8039000610b421b422b81c600f401d822b010635f2115c5db15a6000c81a8d7f27be40ac1859033076e08acaf1800327be314c01c842d00b610de95f843723dd08ae0019033005a3d5c11590388617000c24095e281c7176c569803d0072000c216805b01c6102c11f819d265a4fb40d48125025a08b424f810f04b20c2c1d384590a9616342c8cc432b2e13d429681e5057e094ca1a84eb032a009c05688768b1b019404281d68a97000c2a58fdd21fe063c7c1454b8066000c7df854b21011166001819d024a043c7e1825f810a151a12cd3ed045a000c0ce842d272208fc205803900b6174c3218b7d08b237f42c840e384be020412f808301c5094e2c6806a81c7168c12f803d01c6094c001825918864f7c2ed8ad30072000c216805b257e47bc21b85a70bba179a21bcc8509ea10da2f3c0032101177601584a30415169e0018f648b47097c01e80830a8f000c83d425f81c64f7c129803d0006016c2a3816504be) (q (ReplayFast.packedGroup 6 0xa761dd864685330bcc0aa415186661d0c2814015884a119425784fb257613e400a8150852f310c16a4281895e213213fc5f907b210942e9891b2b3e18fc982890884f709ec613900a84f31464285900084d714ac80b85152019099e21b913c847f1424700422d8e6a1ceca41935d004e025421f826a824f4a8c5d740ad97522e9c3aa8b34802700f4901801281173dc48618f0319b64292009c08b015a00f401f81d9084a0c242b6854f032600ec2e981cf035e049c094805d011e004c25b828f0c060a7c13380f50501075e1729090838f109401f830904ca009c0e39354824f176c569867f0ce628946758d092c4502de212803f0612469c0d780cf10b502b601e808b036a02dc212803f061200f4045843b0326174c09386450bf617dc773836d01ba17ac0ec8e2f24b606bc519836924f6190419291b1045a4a8c43b80ad064e009c1bc860504824a52093c4250ba631d407981d906021602079c1d906cd02de01e808b036a00f4045856d0876064c0d980f30bf217dc047812701ba075c00d80b723ee0b4c09f41d7807a4d5411d813e81e700f4045842501e6049c06e81d70c0608fc91f829d23ee006c05b423f807a109401f83090ba6022c0e780f3024e17ac21d81d70ae215ec3018e2f074e483c06e854f09d61bfc11f801b0afe4d5211fc0b7088a1894a208b6b10c5075e2e9803d011606cc07984250876069409fc481064d03ce01f81af0aed03c6276854a81a303dc18740c58f3609fc3c9408f884a00fc184805d04ca023a055c46701a102a684e959901562e9404bc7511751023e02e81d6811710ec212803d0ba6023c045803f06120c9c04b812b025217ac0ec805d018a115c36680f119fe09e4309866d035a009c00982c101ea03bc15c80a9030649ecacf944a8153115ca20812b02ca04a421283390c5a52341d380a9090e03cc35f813f014e07bc86a413f965e0ba45c940f38ca2499c87f90f700621bcc1e38260815329bc05440f1811600f4047812b03b21b3422b843b0252031402e8097064e174c0dc80f10bfa4d5414c84b501e614d4146818b06d20a54a2540f1807a06e4010803f03b2013421283090326174c309952f0d5608fc07c80f106d20f6ca8a40f181e204fc0c282eb2b3e4a8a09fc04d084a00fc184818b0a6a0ad402386830596216a07cc0f90fb204fc42d428d809e46b42bc40f7884a01ac657828c818b025c2ff8601009a109401f8309007a022c047819300ba0a5c9aa84b708ae534c3554097884a00fc184803d0116023c21d85d3025604a42f581d900ba025c30693b9018a0b6a04bc08b007a023c0ec86cd087606c401e812b08ae109401f83090bd62f44094805d03b2064c2e981cf03560a0c2588571002603dc07a80970d5647041408682815306740544327884a00fc184909120f218a404180850bd635a215cc4250c561d0cad34297836200f211fc04d084a00fc184819306160d4a063c03f084a18ac14b83a4818b174c1998141027a4f1448d89090c7d022e21d8425007a174c3228b7d011600fc0e7804f234e4e3c06280c7047e2f44958423f8116109421d808f0c8a00f415e804f007e469c06380c5291a174c15c870b0dfe28ac275823f242e11b459f843d23820cccb1042b98c8a174c305860d1f4a0f7490b8282818f4e3c187407180e20ae2045c4250ba619145be808f087600f4045870b0dfe00fc02881cf08ae031c2f585710736076467f803f084a174c5be8193025201742588265277206e434180210885031e2e98645084a022c01e81d916fa10ec063876f064e0d9a063c30f039e076401f842500d64ca465782ab26de216c3308537235618e49ee408b884a174c3228b7d011e10ec01e93870c1618341ee803f00a207640e78265050606ac0d880c70bd615c416384db03160d5c04580130251136e2e9864509b604a407a862909ff167427ecb0b15c60b845a344db8ef6496c31f42c7866647d2063c03d035600fc1418265039e076432284250ba60b1c26d80c728ca1dd4193c3270c7d031e2e9864516fa00f43cb873b061e216c063806a89b71e6c3c8873b28c90b1e21285d30c8a2df46098537058e1ce424f42db99fe06e401082da896301742e9860909620a0a06cc0d91b6112c607b92ba869f30bc013432d8a4214546f880771d790b6e21292cd01f24d8411f863f059608c20d2d36112aa483206cc1a521b902aeacc8ba6815318cc89e917b2a863cf2047c08f01ba02a432280d90f4e00f4047804d0876064c21285d3015617fc2fe922d0db20a7436e86df00b6005471781cf23ee0b6c43b834f23624a8c320890909fd0b6e02d81870c52189419688ed0d7e25a416d89848157036401e80ab08b300fc0d681b12ba2009a1a7c9a913b61244459430b807e109431591eb07490b961dd8642856b109423284af074a18ac28140d9811e02a4322803d01ba03642ff945923ee0d3a06cc0a90c8a47ec01f808f1c5e036401e80dd01f6174c21d82e50bd612c4a2c861323ee0b4c18590cf0c520ad451981792a5a4a8c22c860500ce0de41208e6886f32a4c52d82e114c90c2e0c3853506f20e6c3148625061617c457086650d36166c5a144b1807e023c71783a7015219148fd80d9007a03742e9843b05ca17ac0268193084a079c30094410c522dac25890cf056a28cc0bc83250c82) (ReplayFast.packedGroup 6 0x4e01e8193084a174c0098207007e0c2400a84e72abe007c010853f008e0adc0ea836f06560ca463a80252a5a0ad415f4047807a139c29f82072abe109401f83090326011c3a18025011a1a0c23294a2811b081c139871906220cbca964047a9fa00f40ec81d5040e557c0e78425007e0c2414f8dfd061d008600f803d0026005427385d300420adc023963f03aa0c3a023c3070411008601e8013003e109401f802103aa53f40584021812200f4009801509ce007c05b853b040e557c212803f0612064c2e981d503b2216ca7e8021073e0e9c02780470e321c1ca8b8683012a02ac961808d2576110c2fe844508ae138c0828d7b04cd023625a93b901ee056a023c0d10c1900860668432803f00f40098207002a557c2738425007e0c240c98111003e115c8fd81d9011a008421287430296009434184652c1100962e9870705920552010c2072abe073c212803f0612064c2e980e1053e05140238021012a06e434187070531007e009801f05fe007c01e8425007e0c242f5801524b6004c103811103b2557c1a884e7106a216c08a82d7060e00f40dc8021084a073caaf8457007e0c24355802502f211e2012c03f084a0c2401e81cf2abe03840288457254614d42f581d50326174c30b839b08ce19043418a0f0d9e5104012916b162a2aec10f8b80803f00f4009801509ce14d400f408d84e61c64355401f807a004c00a80ff0222139c9518091007a109401f8013040e005400f81ad011a009c617839f009e55aa046c30d2ba1007e01e8013002a139c103808d03aa0244212803f061217ac0b2955f039e064c2e981b9003a115c07a804f01c20a34a4691a7062605f400f85fd018e2d8200fc03d09ce081c16b860d0c5a031c00f40f5807e10940c58051121221dc1cd91eb0c81031e14e90c0811b024401e8013002a139c103808d018e013c0c5830d01e9031e0d6803f084a174ca4691a7185e009c2ba862b125d0236048803d084a00fc18485eb03aa004c103811502ca0054aaf81cf05ae064c0dc801d0246013c070948d234e0a3418980c708c205f42fe84e3066a007ca20863d076a0232091c03d002a004c10381b9003a008404881d9084a00fc18485eb2abe139c0c9818b08ae03d438c87070d06048c2fe9355087a21da091c5d327720ccc27b844281eb18341858270818f18343158270812300f4009801509ce47ea047caaf0ea62ac200fcb5f15d62c8455a82a3003e29da046ce8321ea3df4787841f27fd009650a8a911505005601e808d002a00940ea803d084a00fc18485d3011e0a5c14080912575009600a803d011a004c1038f73004a07540ec836f0652459c901830e816f09ec13582792c4e400a048c059061d023e64982ab17a1005601e81930ada02340478013040e3dcc01d85db03b21b1c048801506a202dc5698673144a301c6758c3319e633ec1dc851d16ed02de212803f0612174c0c8828110b64aec0a2801b008d005601e81d50bb600540ac81cf084a00fc18485eb0ba60a0495d801b016e1c1c2fb948308ca054423c84f10b4d02de2e98425007e0c2414092bb003606d410393c7062206140bd8047056a09fa00ac03d040e064c2b68425007e0c242e981b5039e02dc02685f7002a0a041889483071e487c5eb8469244102de01e8425007e0c2410381af039e17ac0ea8f730ba6184438381c707da490c1c7908b046218f2048c03d0026081c0468f730ada076436380250a6a00f421281d5007e0c242f583510122081c7b992a3016e18c406388f9252a090448f40b7807a109401f830906a207542f58091009a06442e9925b022219040288457073621da048c2070ba61844a8b85a6804b00f40098207011a3dcc29a8091007a004c103808d1ee64a8c2b681d90d8e065c2ed85f7036a06bc1888a0f04e202dc4bc89df13c61b4401240b7a6aa1b9c0e34091807a004c103808d1ee64a8c2e986110e0e06bc4eb81c6811b00f42b68425007e0c2400985d307ba0f642fc8603255e03d40468091182614fc39c891b02461b2c0628c7506be02dc24f936f1211048e07a808d007a004c1ee83d90bf2180c01f92af012214fc1ad920f018902462b68425007e0c2410381930ba6024463a81910302014424f828f10b61cfc1314091884a00fc18481b5051e0c440c2817b00a2127c19b839d243d023607a86030bf200f42b68013084a174c11682b90d96023463a843b254a0dba046c03d007e4abc301840b07ba15b42128309040e064c0da828f0622048c048808d04ff520c164885a82470c4422b8b650246567ca30921e845b00fc95783d9084a0c240ea838f04fe1cfca41846509f6051442d40f5802603d411685ed0a6d08b601e856d05721b2c2e984250bf203d463a803f255e180c1ee8309058210ec1b78791035e08b2160c03d0ada0ae436585d3084a17e407a8c75007e4abc1ee830903220a3c42d9217011a55aa0c8c1cf01c1025e5d28097174d03d601e803f255e180c2fc83d907ba15b4212830900260ae436580f50a6a14dc3c98111045a1cd439d845700420644a41935f053d03d601e856d0572004c365803f255e180c2fc840b07ba109418482070ba61e6c16081d5036a073c147831101ea283c091863f011a4dcca6b42c1807a0ae42fc83dd007e10942e9828f242e0e7c1d2804f058e062a15cc1d90079))) (q (ReplayFast.packedGroup 6 0xcb4037846f159a2b0c567408f846a0cb4037846f159a1d84047401f802608041ae860d2a3e1d1492c90708037480c0ea84d90036044c07c401b803603e40ea80a909a6004c92580ab24921c74178840713f6007c39485f50356040426684d503060a2c217803f004e30bc43b401f8c5204a400f85270bb902a600d80f90156004c92580a882532c5c16f8afa8153134c05440f9803602ac0ea8013046a492c0ec92a30a6a013c1838ab706d20a54194846d17522b045248b9500ce138473a40d980ee3a12055c1dd244502a627180a90ec61d6c5dc40a989c62d243ab8b4480df45e42859180809f4a8c29a84e28037077400d403da7522dac24c8dc88037006c08b804f0036101c01e81d500de03e405593310026036426c9473077e5104ab380a881f3101c1f584ab0952520c30540d9807a013c0ea8013003603648fe8407007e06cc0d581910c16524461595a681b347f400984072a1a1834aab86110ace4c4c2eb80ab027e00fc1d240ab830e135a027c1d509b2006c203801323f641c437086190366182a00dd203007a013c0ea862909b2006c8fe80132a0e0adc1b483291ce242dc3798a4e8037004c01e804f03aa006c05584d9019251cc24283bf015102ae8fe80132a0e165419d88550d7a300c2b6860d03ce0324a20862916d6136405580d9026a03c4237857d159103c66f680751d7102ae242832d01e2183c05540f1886a20cc3cf88390b4a1d9c2be86f32b6e01f476140a996de2dcc3a88b70809f480c00d803d009e47ec0ff801303ce10bc31484d920e227fc3a593150dc21d1414986e30b2a0a2c30381b1288202a401280aba20a43fcb098db681531644055404f807a004c30681d5009e4c54314814f0901013e0ea91fb20e2422c00982350c79006e901803d0026006ca398835009e07fc11a81d9254614d41b480a9064a06c43028097033a11bc8c6404f807e004c01e801b2a1a1834aab83090ada3ec40ec81d50a86053c0278369074a0c9490b955301f218da00dc01b0d6a1adc8388c0e803700f400d803f23f606a40c881ab036207640e7853501e20694197818b01ba013c094948d073e017416141a98366006a0d2c3432419064e3a58745050a19a4363419187aa4caa00dc03d0026543430685670ada00fc8d99281029e0e94279801a807b00f408a81d5037900f60c98351007a0d648df8191294d064e10381d50c1a15b40099281036a073c188938520e24d5c0c9403d807a081ca86803f0611064e31e908a807b004c01e82070c1a15b49a183ef0ace543401f91b319320a3a01ec2070c220f7430685672a1a004c01f91b32b4e0a3a009c03d03ba004a0c0ccb50b6905f61fd8c2082df0fd49de416b880214e20afc51f091102be00180ae82b70ebc5aa4159876a0bea051c3f3014505561da8260819f015c067415187fe11ea0a5c1f50a8901b6200806c828b0fcc17e413f8d7605ba091c07d08ed041615595d681ef0fec66a40f58c2e173a079c4011e5d03461fe92f6819f0dd42e040c78e9e219a062c3f72a9d02de02a86808163100c60d408d9f7250ea01dc4191e55004e2ed803b002628fc04640ab97662cf43af8bb0813309347f9409586be0312048c03900d6016c0d582d0811b00f4901843b002600ec046809117b6327c0418cdc804300848474091877e52aa046c43b0026116a012c33f09f9008683e81ef1b3500761f395672251005621f8014803714d495182ce802b033c2394013a7be176c0ac8013002a0acc01e801d084a1c1438b801b094e00fc18481930d0613549b4401d80260054159805b080e00f4a198059061e004c203803d28660054159805b03b200740b58177100d00769ca852f0232101c01e94330566016402d91fb06d2057c26c40158bb6056421d8425007e0c2401e8013080e064c2e9801500421c5c388871d196e0db400e81d906d20d8c2fb85ff0372044c91b4021802a10ec0098425007a174c01080250c8a30d463a820701e50096212803f061200f400984070326174c1b68541024215b489181a9061d008601e801300420dac0d98c34804300f42128013002a10ec20385d30042321408c81d906d253ec195864124f600fc0ec836906520caca7d9295084a0c242f5811709ae060c222805128820e9c1cd88d3115209045ba858b1bcd008601e8013162600540c98425007e0c2489184ab0952520c41a843b0ba615040ec8369052a12a408984cb0132116435540158876008402d8059061e004c012803d0042007400a808d0bee17fc0dc82b1022633fa046c013004a00f400a80211626484438881d923f6134c089924319fe198c84e40258042016402d843b061e004c012864506d614cc22e40478a1e4382012c02100b2016c00a843b007a004c20385d3004a184c0d884d9007a47ec02c843b131a1fb49b0832712224a54121893905c22622012c03d0ada008400a8013162610942e99281004a06dc2fd81a513fe427432b8910804b00f42b6928100b210ec0098b13036a04fc02c805b10ba0b4c16694c5241a263433c82952116121c0ce846d14a6230c8c184e111e9008600984070ba6109401f8309007a064c65b92bb095612a4a41861306d6448c0ec86cd0362004c26586aa803f144429390f4802b10ec212803f061200f400984070326174c2a081210ada448c0d48119061d) (q (ReplayFast.packedGroup 6 0x64e041801f004a05f60019082829311d481d412580064382071c013009f000c8844025809e0494047804f01c600941ff90a081c704040924025824a013c012808f822e3672012c08f06ea04940718149009e1074396801f005a05f4009874f080e42440f781a9067e017c029823d041a3db425280610f521e842e581930e964c54a39924b050a00943f7860a832708f45a481d9034905f608c8125809e04944f390a0824b0524027812501c61cb485b90910a161d9444f883d2c210496092804f0b5104960718149009e007c047817d212207bc092417d81fe058485b872d0e9e004c2858147175204440c38eff169209140934161aa7212947c94149803e013c1154125ac2642da047d0a1009f007c3a78013028e023c0a483f3009e038c396801f0026049408b8083249e2dcc52283bf106620ac43a811902c210741ca93eb0c420864adf813d1aa10586041823d0e9e36fc19f8b4903c60692092c23d0a2a1074022842723de08640928435074e570a092c427008a145420e872d106620ac9bf8875104615ec8f883a507a204920a4c01f0e9e004c0a3808f009e08f407185150e5a007c3a78ba9022e020c08c8dbd067e51fc5a48dc7034a118c1448471173d013e071801f0e9e004c027808f0292051c3968117023241e40cb820d02962a72027c01f009e000c80e404f82c2038c396801f0e9e004c90180031b5a051c027816385c6044c69b404f8a2a013a0b0c0e30a2a1074396801f0e9e004c0b08163011e000c83c817d03ce064a0bec4070c3205f40c38ba88353186454e4193805a0fe403087ab105a028a0bec4070c322ea454e8b4905d2134c5dd404f8e9e013a0b1c547003d051e3a5926d028d058608c808f81c61454396874f002614d40478ba90676492c9f48bae824f4a3c8f1817c81c7038c00990be81c7049c00f801302c6038c8558161022e020c0d441618026064c0878cb91e0d038e0b0808301c606b408b8d90835b480c0d4ccb9022635220d2d63106d1038e041902f082214549018dc51bee32e46a49531074e038c07d8d6082c34134901816083271044041803302aa37da0b1c013024e058c08a8083197204446a44163822a05860418dd2824f049c00f415b802642220a7c3a70752570c87841498006007a093c01300064222037c00321cd007e03790b900de007c0a7815b024e1cb4237874f00260454848833f02c249b40a48b4882c32b3ca398aac82b7053c037801f0e9e004c67c913b21f6006c82f8117002645e41fd811521220bb40878f3a829f01bc738806f0732049e00f907f00df01bc73a807d003e420c037c06f022e01bc3a785db15a6006c093807d022a043c0a783f31cd6394c73982ed1c1d053e74d8e591d1e38541fa82ec824f007c734851500de007c087907b2102049cafa8ef8824f03f47b2406f803e01bc093858b003e01bc0418127824e3a1a037c06f01f3020c223408f975251cc59a406f81f2004c00f808f00de36b468d83f3006602ac6db83f305c6056c9339419019101be07c8013003e01bc04783f900ee39fc08c9079076a04feaa8882d0f56285a09dc0771b7501be00f806f02763a1c0418d26827701f4093c0771b6901be037801f082203e401981270276020c0aa8d248277104468d81591d09049e03e80f900de00cc00f841100ee05546d940f9803e1d3c2ed8ad3003603e472a80831a2d03e600f874f0bb62b4c00d807d00ee35fa047c08f1d1a020c696408f80ee01f46dd406fa882007e9c0801e809f14d45d4401f80de36740378013003e1d3c11e867f0036023c0f0804e815b0b8c688404f809e00cc1f9874f02c602b46ff813f1bf502b601983f30a2a02ac70283b5148a0b8c4158d45104650340838d5c809f07846e68dd30e5a101c3a78dcf01f2013a047c06f003e1d3c11e867f0036360c089822880df0c5400f806f015a049c2968119011d049e009874f047a19fc00d801f080e03e4037905f20b240ac396804e815b4284037c3150026007c3a7823d0cfe006c03780ad024e04ec0a780771d8d053e01683f9027f0edc0a291ff105e554209dc0771d91049e03b8e60815b00b41fc80ad02c101be03780771d3901be3a7840701f245b4396807700dd03e6370874524963eda037ce9f0e9e013e35f91fb1771007e0378d9d03c201bc3a7823d0cfe006c0279059226a45f400f808f8276424200fc0130e9e08f433f835d003e117a027c06f0e9e08f433f801b011e013c84890b72aba584a047c06f007a1d3c11e867f003644cc823804f011e4242037c74f047a19fc00d801300de355c07c8dcd1b1604d46f840f980de00f43a7823d0cfe006c09380f91b1200cc055812983c237ca07cc04f024e004c3a7823d0cfe006c01e806f01f21cb428a8d57025204d6019815482531d3c6c086f30a6a2e9c9258ba8824f01bc6cc40f99ba6364401980ab03c23812037c01300ee01bc74e8ec91d7a00b4054c41302a901be03b803d0e9e08f433f801b009e01bc01680a91cbe02b6ab980ab876e163c0a240a9805a025e208815480df01dc01e806f0eba3a3c047c02b03ea4e72027c74f047a19fc009835d08be078400fd26d003e013a037c33100ee360a00fd223022a006c009801f011e02a4a3985350026025c11a806e815314d4093408f8036007c41a80130326023c29a80ac80df) (ReplayFast.packedGroup 6 0x6e66d681b921ba41e41fb90df09421424a3888450f66285c0ee9032837343746d69079243a06e401c83f70822437c25086f50a1251c418f91e11e1620c471783a7086906e603b8e851d12128437a8509063e06e493383a7076238bc01f80c8806b00341878035001606a413381f284f3044c933427380620224a228ce11105099e00681131972499a0f9c00b20fd00d6006830f001a002c0d4907f006a365483c921d00ee3a1471486f50a1255620f2c07723ba1e2201ad07f001a41e41da8034817b02f46db4035806a06e674280918dea079201ac0772b5608c407d9266801700d40058091197e44e408b9498826f020c6e84091801600d40dc81f3026e102408b808500fa042c1268e41084e02441a5413783e606e40058035035202140419441026e020c1148dc7075e2f640828dd30b9a0ddc1fb8411020256146aa4261988633120f9c0352afa06e40058035035207cc0428083026e37542998119042e143c547420980fa39020f9c1ed03e6360a0dcc00b214106ce2aa8266801706e4005800d006a06cc10241b98372002c1048035001a021408b8e3a8413002c006825d006a0464104422da53a028a104c00b001a00d40d4819d0a66143c10441b980fa002a0c9c50f0325002e006800b1d6e098400580350367045cb16400b8016003421840198b9a0062005c035001a06a413981dd022e002c6918d87045a032401f93df077a37b471785cd0366167a005c117036201d472e800b007e4f7c1de8eb91c5e17340d98e18801701d40648417037240f48ef8809102a0e5c00586fc84e700d408b800d04e6348c75a81f30aa60ee4aed4273806a09ae08b839884cf15cc10b8a94840b021464e4035840a00d403e831a84c301e48034205806a42f2069c507089200fc2509091040a46141de80511c5e034c79c923104d20712102c449006600de1dc853c806b09848518261006e00d40dec0851f8500d601a81bd022a00dc03e81a904c239b407e822903ba1284284801d17c220b49498205079e0ddc157910e803b0ebc00e4205a13e31dc7b483af020a015c1f290aa837b06a401b8261040a06f4042807d049a057472041bd8a1215cc042808d0379081601b807d04c206a401a82671cda057484f80fd09420ddc1d78be11056208c7b48c6d040a04b41c8426789421424208857304ce00fc736842719764e3c09683a717c220cc415879f1046139423083a50af6408497690a684cf427c1d79021214e15541df8b6684c3098400684b9006d098ea9980a284c300dc12381a8846312344069318806f00dc85041bd8a6e2e8201bc037216d06ce2268018806f00dc006841b1ce100de0068035035200dc11881dd022a42441308eb50892154c0d981bc84c357e41304231801a39c401f8055083e098c1de93df1c5e047c25083fd06ea525c1184263ab12098208fc115212100de0d484a1001a00d408a90910dea00dc08f8ea6806f045484886f507fa00dc8574261822a4244120c6f509420ff41ba95b110ca21ac60591e1078908c6250905f1e76156428382ee845b0eaca21422b88924e5c40681bc83674accad8411fa07a112428381bd14423d3c41d4037806e015420b83ab2742047c99f83c4806b00d40d98211810636620d9c03503520034041822c806b3674850800d042206a4064813900ea3ac41158075082e20540dc903d006a06ca115c80928dd08460d4822b01060844006822d848e5202108c083010a04dc20894411b9614241148d8303da08b41de85732892084454a422d884e50a46aa8cbb025a1284a4f95311092158c69d422b835200fc11581b1045a00341878d9d034f01d472e8559034e38bc1d395da845b2efc01f8dc922663324a2090470272109c65d802b285232bc09681431f1210143d887a926961f5c8e59137282a1554962422b807e08ac006830f1b3a06ce0f980751d6206cc22485071c5e03ec1d380b11c6108ae6e49441027208a65918cba843f01142138ff92b5e569c9664213892e0eec6ee4209911a084c54741e597c23a440f2420388e20a247ae403b9bae00ec8a7420188c628b45ce849116f507fe8ba84191e6d078e40e884a838f311c18e41bd8942100428386f5098106e62318ea6836f106479e41b58b6e3bfa0d9ce1908323ac20d8c1ed03e6361a0d4c1a9210503ce22780f3263106be05c8c5e835342e403e81a91ce906b6224851b202a4db20d4c00d214906966e6800d1a4d064e1da8b6082bb0ef49c74091885a4cb40319391021602440ae417d841a1832092c125010201dc0018e4e824b35e403d848281d302040428db481c701f472740259a3e01ec6b5401f804a42e400f80250326045c6d0404f8a4e028a00fc0252172013c012801f01fa368200fc01f004a013c07480e300060492071c083027a038c65d800321da0ea4a3c80fb1e25049604190fc81d303f46e680830249013e01290b9004a007c00981a9009e430c84a817d214a0fcc074823d0a4206940878f0301163dc412483a72b8642c20d2d0950de6148420983f31ab6128c26291e1034a20c46a185ab086903a619f8dff23223e8408792030a421bcc2518f4520de03a4262404f804a430c009801f004a05f4852804f082614847b8805709463684205810f1e06420c10180f682fb020c0be41a9804a04540c98da0834b09249a08c811bb5))))) (q (q (q (ReplayFast.packedGroup 6 0x5540198d92808f0ed4888845719722d3c6a083bf02aa08a404e403b800e111c00a4029997250c200acd9d000f002c00985db00a6001c56983f9007600e409e816110aa00a40d9908b00d6011c87090e721b60e541bb8463012e437c388810102263de478584e9002a162204bc377103d01ae2ed8ad302c206cc03585330e2204640bf8cb503ce518c80e406b8bb62b4c0b081b307f201ac87e90ed0a361124a3780b1101e3e048f0942901f63c4caa181f3099101ae01685db15a60584035809721d501ae01685db15a605840d983f900d6029c0d593ef072a2024409819127d61ecc0ee90391efe285c07f907880d7143c2ed8ad302c206cc01c83f92a6207742df8181072a0644653806a83230dd402984a1104251ba0c0d103089203ec0588f8680d751ac0354161988655e209ec03b000e0fe40058013027a00a484581b9022604040b0804721c643848738f0b1ef254fc40c84a5105a436c3e1932f1975058608c85330026044c8449083005a06e41fc850f2a7e064c65c882d077e1eac114818100c104f601d80070016004c041908b0372099c05380f7008e437c8a3824f21c103de05381b9005a4fbc8ff882f01ee442487e86ad220903de01680a703724fbc8ff882f07f2507a01dc007097e00a60418007800e41fa00ac1e7025a5892003c00b002a00ec08980f7227a14cc388811902023e240ee8f23011242440f780291992176c5128407208e05f4134854f17d2135c22280a50f761f5c00340f78016044c86081dd0a66101c3889571023205f4848854f03de29ec222844d09ae307c5f4403b802a06a4005803d0076460c6778cf1226a45cc07b8f3508ae04f42138cbb03ba50a409690591f2a54e40f5888e827b1124af991512a864ae4122909106c22cb207bd53103ba16fca3581908077428400a81a90016004c09e918d254645ec20e844901ee10dc1d39531007503de250805301f650a479e81b707aa079c07b413d827a07fc01dc1dd02c200e40df83a7075600ec62184271976515c6578143167e446a0dfc1bf1e66415c22681eb02a106fe01681be83ff00e402d9531054207741de85bf032204b4a358ced203633720c8c03900d701ac9888d0b032104f607d81dd027a32ec01d90b72572063607f9090807700ec0f5904e802b06a40058013002a460c89a917d07720a0c89a917d077245cc13384491e6a115caa18b4f03d60efc1149058802b002c0d482810072004c00a818d227a14cc3888119022604048488f231f1212940ff8217197608a4096904702fa4bcc2a787c90fae0a9210bd137083a0efc894857d08c6085c9be8b5883ff44dc1d383b322524ca41148218831b002c009806905064302034c3a72b86559a00ac00b03520a04009803d002a44dc89e913304ce141c79184570896466c5c1947f2251005601e800b03520a04016806923124a8c8bd8015077211242139429086d01a6009806904ce063411483bf2ace073ca71828903de09148488361164906360c681eb2056415c7ad83b9051d06360c681fe851f112428380b084cf00e402d953105420efc6218427265232ec65781c102864ac4a3f931680d304f407d942919760f541f183bf00d2538c0e7828903ce07bc1338610851307fc07a803a80d300e409e941100d10a06009918d230244ec8c383b9050245e4141c533023242440f7817e850344ec01685d0837f11240df42678e26424210ccaf923da05f20d5c1ab2205085e03482192b8e2e8c52684df09ba188c8f9934683573c64a789108803735246ff95011bed005667d8cfd230644f48ac8013231a46241d6857d0442418400d805b0072051c0ec8a2f039e288c5da929f0a9e2934035931109c20a0c0d58015173105fe388840716ea05fcaed41f38dd6079ca8641a9a0fe00d603a8e708017002c01a90868267118c7bd403583e600d400581a9042e099c14083f7026601ec14490df1cfe04740ae810b051b3c2c0dc87d31ef10a2603d800d1d0a042c08e82859c52319c70841339faa3f640068e3d023a3b74085936d1ea204cc2de42819fae4374879811d02163c3c7be827fa6ca4d4c156426784ce1044126850f04fe003486d90df08c60474785810b0f963de213fc24d04f609341fb807b1d0a3a0408e85c884cf3f5c86e90e921e60ff4376811d1e1d085e00582390352002c0f9907f042e099a13dc07b1cfd099e1238fd48473003483d421780f6091c73f41f38352002c01a907f022e4204123907a83730eec2c641b3876a1ff2082c90307620edc86d4037877205aa01ac00b006e00d408280bb04b9041609c8035835200dc01a800b020a36b412381191b65041608c83f7020a04440d9800d197608a409e8f0b025a418c8d48f78836701dc02983f708225104742926706ea1284284844f024e130c2ef83d2820b0444082800d21be3c2c9a88418820b01dca2080c91d0a53c49334037801600dc09c8db0806f002c6d880350352046486e90f30942141c224803721ee07749039036806f43748798449005a00da01ac00b211606a401a81f3037214cc86e8dad288248740828229042e297c1de81b2820b51046d6921d037214cc86e8105008e08e45474105a1b60ddc64d83f70cfe438c0d9810503b2439c08081cf0b9a15f47bc929f07ae187a0d9d0e31b5a48740d99032837306e40f9c1391b59) (ReplayFast.packedGroup 6 0x7941de8e2f08ae09120f2d5891ce6178437788692ac247fc0b5902a81af40f406b83cb081e567472d40d781ae396c09a8ea881af035c72f8527026d035e2908435105a112431a40d18dde1bc474940ad83e207b408a8e56809f02b406b80ad0076013c0f281dd00021d3c0dc90e30d7e034416282291cfd0796027803b000202b468681e51a3610541da80c510661e7c0ee83b5000236dc2a992c082df1bbcac0816e83cb343401d81dd000201dc1da802d1d12154c35f8c5b2889013e056804f20f50696113822f23e1013e01d8001015a34340278d1b1afe0ed4293841504c5013e686803b000202b4027859900ee39540fc83b50a4e2f9c09b81e50191013e0dc95890be620448ff8501105e01dc72a83c1009d04de1fb840f075253fca7540ad815a00ec09b80ad2c5903461df91fb16dd02b61008d99007600046868201040600fc06883bd27be01f471780ad1a59034601d8d0d04020fdc000874f076a01f469485270d7e154c06881d90d9a189c5d2824f034a14bca4086ef08922edc5c7866b18b9093ea0f933d1065034669486bf0e9e15cc06842038002493c127807d0192103c062882d101653ac101424fa49e1d3c1df807d23f631fc694420383ba345a100c083007741fc85e90a1000200ec08b820108ae06dc08a874f21221c943788b90836f06dc4024201821e00ee1cc803b214103468fd86268077343473840018002034401d934d1cf90346068803b8406043c08a80fd022e080401d424980fa41ea100c07d0355034610181170002043c298803b269a115c0688e9b04023852068c45701a239ca122c371169d085e40a8216843338d47108c971d29085ea0992dd2809080e1018d95007600049a684bf040700049a680f9007503461b880d08403112c068c51b170500ee83f803b000203449018115021e004c08b934d216e006e22b9091046a06dc77f9487217e11bc00d8aa4802f0e7c00b834e83ff3e247ad81bb1f2d0346860803b022a03420f9d5891f3246140f98f3881a3000401d8117216e043c29881ff192600fc211830901fa03441de8bc9291a1cf41ab85b10f3103460db90912142025e1fd8097006208040f886f501a2128c66d8089098e0e9c41f80510f6e4b92068c0d11f2d08067cc848f2309025e1fd8f391daa3cdc37a84a3012d07fe08781b7022e115c0ff90a101fa424410086eb040645547c78f2b0946024c2ac81dd209d080e1fd853101fa4d3477f83ab192e4c647cc8e311012203c190881523c23e6ca0293b5098d08061fd90910a6208048aa8f8f1e561bd42518cdb011200c45c384c7092a4dda100c3fb212214c49a6820104060eac64b8f990642060c7d28f9a84070fec84883ab192e4c647cc8e3110121bd440a8b872a0a28a2100cf390dea2e420ffc3bf2142559c5a741f387724ba20e0c7970f362174a5f84fe837f125405041b788961124791403ba0fe00ec6ce409788920ee42a98256807700049a680348017112481e81508003002c009800101fa480c0878117022a00ec04b813d08ae064c0d5d0791df258d414841a983823fe20c9c0df030f146c2258b83030e51fc596823504862af206fd45b01bd06468418819210906067898f191e2a2064786417fa0f206cc30d417d8a12093a04bc00b0026215401d8001022a045c087920301fa025c02b813d9e02428c65c90c280af015c84a8509211e3d9c77d82492119015e06f8057213e02c6018815480af0fd40588f69214a015c57883951995037e77e81351dd102c61d4867b0115025e05890c91e0e025c85a40b1a12a445489391210cf63c7a04bd0ab075219ec66d8fa08077002c000840b00c6079c08a8117021e480c84890b71dfe428485c80312462210c41f87d70f6e0fa4812401b84d2409200ad0b72a72006c00a90ae803744d47ca8f352be6336a00ac507002a112c85080310b2500567918ef108920eac2b740079a9238146fb850f0776112c1274001800e365401d80070016004c2ed801515a60004203801b1baa373429987110a1e51040b08dc708c60fc45ca401b9b420fcc1ba81131b4e0ed465c941f1a9620ac2998101032634c41de80df072a34f2000c0070016004c00a85db15a600ec0008dd31b9a372c00d8457222226cca2081611b8e00a61d78395012d006e6e6944102c254c40ee8dc7074e080c2318395138e025a000c0070016004c00a8d57007600046f88155006607746c5400186ea001c0058013002a176c569803b0002115c0148161249e444400d8cb91366350469e8395103d00a600980290003355c2ed8ad301ba111c0b0953103ba493c10185c70a1e028c415881501620004019933b1b0902c628780a3105a202c0aa93ef1bb21114100406b80660554a404047a12207a41348a8729aa2bda01dc0070016004c01d8db11b5a36ec6da81b907e6143ca9f8cb9105a34dc41e811325d636ca01dc0070016004c00a803b1baa37346e7850f0776510402385330e2204645b083bf197608a40bc817d122e1e5a023cdcf077637342878d571b96099c888824e80770054003800b002600ec0238da1076a0fcc0358e091c0e507c40c882d1bc6202c114915b1b2501ae1da83f30a66044c65c941f0326351441683bf101608a48ad8d32808f355c0238e011be2099c029c49302a9011e6ab80472a62099c1df8df90452)) (q (ReplayFast.packedGroup 6 0x12401f80fd012d012608a90912ace0efc0ec80cb01fa0122065c1f10dea29d45a98cff0f0a2ba458f82d904862c4417c8ab28127043c005404987f63d1c79c8c971f31011e00581150016043c0db8457204a15cc107804706f645dca2f8a84808f0fec08785730002196400d9091041e011c2ae80630a621ce4445959f150a05e40f94047a122000432c8047007e0124049404780ea15ccab383bf008e2d34ac4917e8127424403a80931cba417482c95890481024e8488c5f01a645fa03ac1e903e24172023c4a1008e4174778861d0461011e02381bb230a562437a8092808f3ce4ae98c5e80174284000800b0e9e006c0238d9d017a4d34026816103ba160c03a91732be6550c79a40bd8072037491e4075a16e160c28584a1024e3bfa00dc65f00261972005d0a10002013405e800b001a4d340b0864f254645648bd8def07564ae4224818d086d002e6ce80bd03ba000405e800b0036193c784401b803650bc07880750b9a567472e401b803601d481e40bd807a011c0068039269a004c03480bd1bca37a46f38ded0a0e107425080cb1b0e00cc2ab915b003e288c4048dd70af6208c2138cbb293a0e92065d34d1bce37a401c8229077e375c02881cf01e902f60348001001a004c05e81ef212251f42c1822902220efc22b81b7233d02f69a680bd036901a6006801300d102f600680132a620efc033c1a92651011e01a8d9c807706fc61b401b807e006a00fc3ad0441006ea178d0d0362069a005c6491e11000600d803b0002007c9a6800b022e0464297907f008e1d3c0ee91fb0a4e214405e40479b2a083403b852701962a3a005c00b0076000400f934d003600fc009874f008e03f4a7e810f046a029c22b907f046e2af45c1818502f6014452383a700ce16ea023c01b1b2a000401d801f269a510400d80010076007c023934d00d7004c06c806182b2104c09d4047a0fe006e01d8001003e4d3400d8047022e03e2023c0010036002c01d801f269a004c0239203021e08d422b807d00c2218470a8e9b08962af2030c45700fa01840c982e31c35018676181871c41011e000801b0076007c9a684470106006e005803f0076000400f842306124d34009874f0036011c08b8407023214bc253823508de249c1b9828b0e6611940308265290604040898c39185e4692030d091041a157452840478002006c01d801f269a004c023810f214208d42378457036e2af2023c001003600ec00f934d00261d3c023846f00d601d40ee91fb0aca0182035c03b0002007c9a6801b008e11bc009874f03ba15848fd8060808f0004005803b003e4d3401f806b077a0e6474c8eb11a46397428e844903d638bc22b8e19024e011c25180ff1c6101ae01e874f01ae01d474c8eb51d6239742b2802d0aae01aa06bc03d044a3722035c4490711006e01d8001003e006c01d8013240601aa00dc03b0026000400f934d01ae045ca7e810f003645e206bc01300d74d34078400b801600ec000801f269a01ac90180d71cd201dc6ca406b8076000400f934d0016004c06b806b022e510409d82e304f101ae06b803b0002007c9a6800b00261d3c11b81b300d603f4a7e810f0b7641ec05380b3082a0fcc863406b836651040648499081e04ecaa8882d101601ac03b8455264501ae0358d7e827704ec74640d7801641fa030c2351595002e01d8001003e4d34005811701f200ec00581170002007c08c934d2122510406480d71a460ffc0f7802d00c21eb48ff811316760c6206bc26b001700ec000801f269a004c005808300fa035c901803d28820324a408d2d076a066c2908a41286220b407d883d1a2604442518bcb0c51035e005807d0076000400f934d0026035c0878e7b1ce639bc7078e6d03370ea4a3c40d7801601f404180010076007c9a6801328822e2c0358d16801700ec000801f00164d34738400b801601d4214803a801700ec000801f269a035ca20934d0732348c72e8eb103d6002a06bc03b0002007c9a680130e9e04540879091214208d473890b71dfe1bcc22790bf043a2b3455e8ab710f5034604195aa815b0fdc0cd839307a2524c21a406d882a1044693403b815a00ec843404f83ba06e201dc0ad20f600ec00080ad009e045c0a9874f1a1a034408a90790e4a1bc40ee81d903721b345db825925321d3c11b8415086a20b441e880b022a41e403693191eca03ec77c40d19a1a00ec00080ad009e045c0688e551d0a00cc29086ef08aa0ed40aa83c91441034601d8415007602b4000874f009e045c11b8153076a10d4416880b23be40e42d093191eae03ec77540ad815a42a4056803b0002013c08b874f1a1a034408a90990e4a0cfc03e8ec1076a149c22486f317222e9c5b881e5168e30041de8bb70d7e0d32068cd0d015a00ec000804f022e054c03e83171d820ed4019844902aa0e0c207841310223ab4767879f27be0d3473192c0815b00ec000804f022e1d3c05681150e4a0344063807d01ae4d340ee81d91d3e1b3435f8bb681af1d3c951853501ad0346027811700021d3c05681150e4a00ec686807d01a207740ec86cd176e07b435f8ebe83db000408b811500fa03442248b91021e115a0f2d03d2b462dc2056c03b0002013c03e80ad022e1d3c736934d254614d408a80d78e9e031c3928ba6815b045c0a98d0d00fa02b406b803f076a) (q (ReplayFast.packedGroup 6 0xed41d38007003241e46d883ff005a3dac01f81dd1c5e40dc7878cb5089a4b2c3d887ad0fae1edc0cf4027800e0064000802700a6015c6dc8093012f07746bf40578002436483c921d00ee086c03b956117ce1bc402b8e8c812741e405c956117ce1bc46dd80578c920672029c3b5004f001c83c80191b6243e490e802700a6422c37895610261014e016800721f2000432490fb0b9a06248af4027800e000400c90f9243a009c32d93df1ed5009e1d3800721f2000432490fb0b9a3dac01f81dd1c5e40dc787873111410066003907b0032001c0298027000e015c07e94fd021e06aa02bc00b000e00640138013171636cc02b80070032002c6d9802700262e2c6db83b700d303ec2d08d52804f009c08c802700160064003811500d101d620a813480d3346c6d984150222015e0588d36804f0064003802700a7045c6ca4027800e41e400086590016006c1da80271d16440420a80531e2e113c66d817d07be3e12029c00b000e009c745841522020ed407d85a11f09009e0039081000e002c83c8027076a42142a980f3000e043c77c404384d20efc01ad48715d9009e0038d950033002c00384be801741fc003c007022e002c6cc80832142002e00381170002009c021934d001a004c01a800b017a193c00c400b800e010c00684070026002c1148001009a006c2998711039e0efc0299531015e0f8426b818302ee4f249048795057656fa021c035004e02a40034035812e009e041800700ae0034009800b000200d405e856b004e081c38e81cf2a4a02ba013c229212207bc0134035800e002c02b800d080e004c000801b0a661c4408c81cf212202bc0f783e100d22dd2005c007022e002c6cc80430017002c0038035022e01d404940a9822e111a03ac03f000201349a6800d265205842138cbb0026101ca56801b2b5e14cc38883a508da13d421c84d6806b020c005803f000e00040268583006a00340b084271976004c203801b2b5e14cc3888069074a13d45ba400b800e045c0058d9901064284005c00b000e045c000807501524d3400680bd0026193c6ce80198032369c1718d34815301d40038117088e01d404bc08f000d01d600580570106160c00080bd004f42bc0138efe803f1564ad2400b8016001c08b801f1b32007c021c0832141007e0038001022e01d4ab78093269a0034009804307e6007c6be80971a6a0374029409787e6157c6d14093888e367203ac007022e0834000801b0a66015c00684070e220404041858321220efcab39531290e29fc5ba8a5904760b845314057810600d2023cd391a86143c16e401f9b8636fc6e2801f1b01010e6f38dc91b0e37b46eb85871bd2155c0f140278756553200cce011972352a005c119000f011c8518047000e0064000804d0016480c0ec8c772692077432c400b808e001c00c80fd269a002c013801329fa043c8a380670085009e0238007003203f49a6800b0002009c32c815d017a04548a3804380ae42aa013c0fd269a00e402c8001009a4b442168043265a4fb40a1862d021e01d4954911b077e0e9490b846d004e19f40ca4075999a098460e8c3108220ebc6824053807248f41df94e2808f001c00c934d001600342b48013021e019c09e934d01be00c442981548033002c03e8e6d001601f4739800b000e006400980fd240653f4087807d01be00c41f983b50152086200cc047003239b2023c0191ce6001c005801902a60c6c08a810f008e0f241e584490a3639ac37a8c63055d0126019959d07960552023c1550062383a00cc07d001500561dd8d04800f001c108800a800f0054006801300ce005400680130016001c0008019017a193c0418d411bee0b8c6fc4019802a0034009934d0016001c01e8019010637c40248df68033152400a4007802a00340098067002a4d3400680130016011c0008007017a193c0a3801900a601d429a8457197211245c48d4a80eb38046a1819b1bb5014e6f08dff0cf63522003c015269a0034009800b008e355c01e83bf2a62001c02980499972351440c8d3c800f355c0038dfe808f020c0054015a842002c0688015007a002c000808300fa50c4018804700924f7c3248d21033a103c1d49476808f00c403e8083000234a41db931923fe20bc5f08d27008e004c024cb8b02a9011e694801b285e19642a9888b01e6344c314836129bd0066290823e802b044400580d10032004c005808300fa2e2c1da80148033002c06880dd0016000400c803f1c5e48f41d3942f010601f43148d290aa605ac90095b08033002c0ba808300fa493c00ac5a101f6344a005c00b023e42840058019021e03f49a6800d0ad2004c03380148033002c00080190026102c07e920329fa043c03190910bfe4284023864f08ae06dc85b823521821bcc55f846f217d011e85b8eff03fe336c1dc90ba8033428485b800b022a006484886f3067e1d3c392800b021e06dc22b8b3121221bcc3a7927b0a3a2e1a00cc01903ba011a00cd0c1008e002c0008649021e06dc00c80010016011c024803f077a16b41d083d520da018a024c00b0002011c324810f022a0fec848817500ea01248aa8f390756325c07e8f9880930fec1ba86f501fa012481e95c500aa128c31791568093317c82f83211de100668bb91790032415a023c00b0002006c0238093216e115c0db81152122) (ReplayFast.packedGroup 6 0x580c0fb81750249031603d8e7a80871f7443491ff07ee0e145f3807b00620e32020c07b1cd9007e00081d50232010400f93df000214bc08b934d0ae604ec021905301c2085454685271b51010e6c18d1f208a36f46e78dd503ee105437883bb0285010600081e10002075408b80411b9e0ed408c902b1c0a2c9c5f3401f800207540b284bb003d010608c81130b3215cc020934d022e2e2c08983f70202010c1db915b1022203c8ff85010f7220bc21a8d97006607dc0b191e704d205a2021c3f71ba6088c6de8d3b1aaa173413480d3077621a428087b71066002ca9f4041822e00041fb8d911a66360c2e6803126da11342a982e319b220446c9850106ca577408c86eb1b022b84174827d0d522caa00fc24d000201040219027003e03140f08001022a4504065912522ba558437886eb0d3a4662062d34d0002372c6f98d251bb2192c1d7813729d604f428282171011007e02180010aaa367c08a90a300660edca22881123fe140441780cb2ac2457c37583cb0d3a031400f90ca8197045406840438002045c02181e11b450316062909c808714bc08b80010b3215cc07785550252032c07785990002045ca5280432ade558437586f10d3a36a2021c0010b32045ca5280ef0aaa044c6e38d3b0762010a094c5550b3215cc2978117000207dca5280cb81960efc1dd8da90a4e2d7a077c5990226045c9a683f71a66360c68b8d85006255bca228415101247fc40a882f280a10d423081a101dd0106126804102de04a408a815302c245048cb912522ba02d2094c129000105be0a9816102dd05d69278be682df045c6e795f71c0a2f9c08c8b2682d3002c6b0416183c200020a9d4c900010106126934d07ee0104089810f029b05846c440418b3215cc126934d00020fdc0a9814d0aaa058408a81690082521c1dd845715da2d341348cbc82d33c947a08e1b2c363cb20b0cdcb1bee3494b0d8dd8829b4124834846b20a2053477941538b3215cc126934d0002045c0a9944902c201041dd8b6704aa29e20b1cd3b1a9200ccb004161822e00040fb81192949054e6c18d911a2e3614699814d806251149808c0c80c3112c06a806115e1051e000838a828756040624053889609a406a805280370eec00d413f9b46103c6be85551b3e365c0fb816f1b5104f628d849c8277193423f413186ca0702093cf870012442208fcf1300123b4a082cf57001240ea07cc08501ef01ec73440f5a702365c28285271b521c44329836501e304040e0400b8112002c04f40ef8a4e364a072c0010a1a0932070c86f03ee35f206fc51b0a5235c206ec5290a36391a06dcd4f0b42362205ec5cd27361f72022c4a7080e10ac02d828b0baa310c65d80452b5e153405e83a481b310542088166819b01142138cbb04a603340e482d081af05546cf40d383ee0942068c1f72125032e38a869c819309a450940bd894e119427782a90e2e135a059c50f254d02c6022842719764ca47fc8caf029a03bc1a440af8976148c13b40ada95a109c0228c4300b608cc14381cd074a485c0e540a9981a0ec49d640a58dea025e0fb85e881271bd4035c1f7015901a637586ef099d019e0fd8d1880c34dd49ad40579c9a004c7274053838a0bd2026c0890062128c17792c725e205a490a40278dea0fec2ac9397004e20441e89574804f0fec9fc939680430eac96b401b882a341200cc0e10315002e24580a4800f1bd428d80ac8003001c83d8027002600640038001022e03f408a810f00ce05fc83f4001804e004c00c80670036002c1f98027002600649a680070002566c0d98021017a193c8458527086a20b4419882b101621d4411804d283a046405340218036002c1f98027002600649a68007077e54c408c80f70041006e00c80270026019c005801b000e0004013864f2116006405e934d2b360fcc00981b30a4e10d441688331056202c43a8823264e01367898f0d1e320e540d2401b80160fcc013801300324d34003801b004336dc6da8dbb103236ba00dc0270026002c1f98019269a001c1df953103020414000801b20f203dc20387110a6601340e780af07c22dd40108191211101369a68cb9220a0d5481d4027800e08e400cc019000e41ea00cc019000e0004013811700160134327840b01fa480ca7e908b046e043c031907901ca014c01f83bd247a521c2d685c3030a060ca46827105ba108c5074053814e0fcc0d98053218e02ca026c027022a0132029c40f170901360058027022e00640038001009a41e4029803f03ba4f7c1de80511c5e018432d948703a616b42dc80db014e115c1d186bb274e4ac43368679210e1c9c2ac8af5171a0b9c595405380a6001c01381170032002c08790790366015c0ee806187e63bac81f90390dea06b202bc0572206440405c8be680af00cc83c81af22de0552029c007001606cc83c8027022e0064000864921161c940298057014e115c2e28b5280af043c01340538de21bcc8804027804e04640058019000e014c68d8db3082a0554019809680a7002c00c800700a63a1403093b127be0322029c0770015009e00c80070002009c009864f2116002c02b805302c636ea029c00b00a6001c0008019004e193c845801303ba0fcc83c8077027604fc72a40578016014c00380010032009c327908b002601ac5c58dbb1b6651e40348d3680a7)))) (q (q (ReplayFast.packedGroup 6 0x13c9558263012201a202cc411076e3bcc771851704c5013e00f8d0d023a383c03d8eda80930edc04d823100c20fdc1db8031288a47fc417955502163d441398e3a805f007c6868e7500f63f2a00fc01f005e075408a9097205608ac08b90c4808707dc2278026805f007c08a81171a1a03f4087802f048e32e478e402f876e02447808e7304e63dba00fd0cd022a045c07e810f076e022c84a401b802a343403581d5002a414c686800700da0fdc1da801b016653fc8ef83810892362200dc01b002a414c686800700da0ed41fb801f005e010cabf402f87ee143caca8d62803f0ed41fb850f086a20b440591df070a00c40898d328037001c6d04015802a08f400081bc802b001c6cc907b0036000c00f802f03aa0052017c0591d35007e00d81d5214e000c00f8411082a3a7200fc01f077604541fb8435105a428c017908c803f146c287913e8037045c1fb810b023a006c870828d1fa9006e08b804e800f007c042801f0036001c033800d01ed007e00d801f000e019c00680010126023403e81dd076a0122049c0011fb2077403a40678002110483d808502ba0932003c01b000e003400f804d0126019c1da8085001a0004725800d0143154c29183f700f611541c08811101e14048f0826d188241e40848e288127007c00d8007001a024c0264067800e006c00685e4809b01340008bec809b00047ec83b5015e38f47ee816b082a08b2003c01b003e41ec042907b009a00046b5824d00ce108c0509383257a3d44096800702363b7c9fb8af0800f3f8c0f88006814300041044049809238e203ac0011f5601d471e4093810a01ec742408d800256ca035c001061d019e1dd8fec809b00047f5808521bd006e0ea801a808301ec709401b83c2006a00ec44f0099006e00e8041003e019c035801b006605541e4820a80370234001902b203e042408d801b00f6034c1c6401b9c723b6400d8f50811b024c08180970dea5624001902b076e023471c85e31ea1024e049809783ee112401340938dea562481583b701e63b64046c523259101ae001806b011a046c0498fe6811b0ed4ac4806923be203c3dc808d0006024c084807b1c360ab4719409380f63a4a046c3b523be47fc417880f0f7220443cf80330006403c7238a971dc63f9c20a810901463d440449273014101ae1da958900d2477c0fb881123fe1404417806b00f63f22035c00301ba16ba034c46b00f63ed2030c2d703be0182033c573003a5624020801f022a019c08784570a3611245bf85311985019e0208115003a007c84981df022a043c2b98061ab12115c13a8f01204e11341348af4803b075400e405980f63faa00ec1e1003900be37a9293012e408200ec041003e016400e80158006019c1dd806b00d2042408d80151dbe01ec70a4015800608f400a8e41066238b40178060802b105403d80151ea101ae37a851b000608f40358e411f5e023420a81f72b02076a035c6f500f601ac198406981a23f8a033ce9f00f63fb200ec01d007e043c0ef811508ae09d428d8067074e0eec0eb805120563c9c134844b030a2bca033c51b022a000c1fb80671c2a105421a91650149019e28d811507ee112c0348067105a20f4438908c80d3000c11e84151d1e024c198406787ee10d200ec1150006043c28d801d00ce115c1df857307ee10d4416882b25262054052844b169a2d2c03485310e4a2d4c05a94131cc502d6898956d221d02967938f1b014a3bba034cb4d169614c439291fb16a62d4406395c880cf103c20a8e9680b3007c851404184de07840ea8d99076a007c020811108ae435402c837500060fdc829857300ce26b44088809101e47fc28091e1105e12f405a813b027a10d41e4841500d2130205acb8b026a3642033d1df283a34ca020c0c503aa007c6cc8041016a4f7c1da8d9f0006085409d90530ae61c949878a99004a21bc20a8066816b07840ea83bf1b32493c020801f042a04ec09f825b20a6544a020cd99003e075405a83b5008102d66e08df71b120ed405a4059803e367a020c003171600960aa8031006634cc07d80da803f007c01280bb00820164204829b0b96042c08e806303ce030c00680cb27be392c66c803101c2382c0428e1081c301ec03e8edc81970934042807b0509030e7e1808520f5010602080bb804a007c06580590812042c08e81fd00c6079c02780bb00f6000c06140d398ce0c8a061ce2718ce383a05dc29b0b9609349ef8fa91f9a00cc66c404f8006034a012c01f004a02ec02780e1001a030c071c08501c5030e7f0807b018503867f8808521cd013eabe80e1001a102408e806303ce039c0ee804f1c9658040188edd00f63842070c1571f86021413d40bb803e00940704041803e02ec00f804081c3010405dc00d061d01066b5825d010a02ea012c0410242075400f812503c2007c001802517160fdcabf83b70086358c5f383f70006009460c8043876e01ec2948d170786028a020c003003e010401f842301960164085811d0812078403181fd002e079c1d380431cf601ec7e840438006034cac4911700862f9c0188ed881a739b403d8fc280830104ac580cb803e0316001953a8083007c126800301960104062840900c6079c08e810b0006034c03d8e6e81a7000c1fb83a900f62f9c7078ffd0645034603d8e8e81970934001948f2a92) (q (ReplayFast.packedGroup 6 0x522016c01f00820204016404180820122016c03d07e6007c01a81b90016346c6db8bd30a5254fc416880b26da34dc0038049007a0fcc01a801f02ca176c569802d01ca0efc40c831d085603a2024c01f009202040234049808a00e4003803d07e6007c01a9289037205940098157023a042c06683bf03024de40288087057a070a023c03d07e600d40dc801f1b6e2a246bf4045807a0fcc01a81b9003e002c7448a891ca901069018006807b41ec01ac01f0102001c9c0800b0006346200fc01f004900b602d80070bb62b4c0098045043d00960008fbe803f104c005800700064e0400f802d004a34540ac8e46804b075400393810016000c1da958307e6104c012803502b2397c8ad811110263a4c3d98a16806b002c68b81351a49009600393810006104c005803502b2386c72f82e3197217647628ebd1d2614c41b28024806b002c6888d25256a0102016c02d0016000c71d402d83aa044c01680072702002c00183b52b060fcc01a8e0d22b647fc4179551283e388c70e81192c2e1c6a01ac3f30006002c99388130f660464b0b92ca805b001c9c0800b00060ed4ac183f31a2e456c8ff882f2a7e55442828d2f02320d94329871101e2347200fc003001639b200ac007002600047f0400b8016001c901806503aa1792005c07b00ee0054005824b002a002c00393811ad60fcc6b18d73082a143c1da80a3105a202c8ad81e11ae9002e00081e1082a001c0009381003e002c059803d076a10d4416880b1afa00cc01a401f82c2002c1f9800700024e0400f80330092011c01680ab1b45011e00380012702004c388865306ca14cc3cb879b0232044c98a94bd1972011a024c00700024e046d0402d876a0fcc6448e06803f001c00093811af9005620a801f02c200547e1802d000e4e0402c8033082a05547e44015802a007c0b08423007e0ef45ae8469009204749504049803e05846b2402d9ac604d46b8401f803e001c2928d64804b194c9cf871308b9007e20a801f00160ed40168024806b456c1c184491be500b6019800700024e0420a80d6804b001c0009381004a362200fc00700024e040098119022604046cc83b5003e36446e28d491ac200cc206401f800e00049c0811902023664297802d1a6a001c0009381076a040408c801e805b001c00093811b0234cc1718d930e22194c0984015849a00040f08014803f1134018941d101e1ee46cb8b791aa100560038001270210541df821300160fcc00a81190222115c86a8b4f0ca604f4051882d10164db404e8382802b001c00980012702002c1f98213082a019400a8025029a37ca00ac0010226002c003938104260efc00f802d002a366a016c001290e001c9c080131b2235247028dc50aae09a401a85b314b1007e00080072702007c00a825a803f0004003938100260bda00ac001077e044ca43852f00160fcc00393810426105400a80a915d640ac6e182691a89005600080f5000d002e003800127023662003c007002a3434005823d00020812005c00b002a3434003807b1cf1003e134802d000a027c1bf800f017d002e00f80151a1a582c00f81d5003e002c00a8d0d000e01247268d771f761054090803302aa4042024c0151a1a001c08a8d2b082a00540038d8f0066055408c8df4803f001c0008fde8017007c005404187e62f1200fc007002a34341da851b003e0f24209841501d6015c695810f1c3d007e00a800702aa00c40198fbb1b1e043c77a400b802a3434003800b1a563b0408b8e4c801710540039099002a007c8088df520ce00cc00580a3105a202c0a281e12329002e00a83b507e6001c07e8f9f021e00ccb0e837d070609a4005880e803f005420a8007003e00cc02080a3105a202c0a2936d009235dc08e8ee48093045c0f08e028083001c00f8041023a044c6bb4041800e42647e780150066001c08b8d4726da09a4080880f1abe002e3dc800a803f3eec08b8d8e802b42a4003c007002a007c09c8007002a3434b05401f99c6000200ac0150106001a00dc427038d00560038081002a006c7ea80031c81006e00a80490001005603b8007800e077400a4007800e006c00080150082007c0268085049a05747208e47048e3922026c01f0082001c00d80d9009a41ec686803302aa3a1200fc01f003655f2026c3311a1a3952020c01b008201ec032807d00023f5403a8fd880830104090801e8083010400d8015049201349ef804f00f60004030841500aa01f41ba800107ee3eac7ec85590172128405e404f80f6005402693df00360004027806180fa3f82027c01f00360104124841500aa0004027805980fa3eaa027c37500020fdc2ac80b9017a12940274041800e006c03d80650081013600d81468093000c736401f9b323434035801b83c2005600380151a1a006c00f800100920134725807b00b20edc04280a11d0901661fb83b72aaa20b44059445006201ec042811d1c21013600380150036012400f80011a1a392c0008e3b009a000402c8001023a038202cc273009f042c7a840499a1a007c020807b010a059a020c0011fb500be0848f50803f007c017823d1f9a01ec1a0402f83aa0edc00f8d0d005e10440248cb90082013c08d92ab04c6407a027c411076e016428482631db201ec70640418242047402081211f81012601784110ae60edc00f8d0d0092) (ReplayFast.packedGroup 6 0x154c06c40198032005200fc0d50062147c1fd8449075600844d0855b101e1bbc37a8837054e057a00ec9a102121bd406f401183c2002c00c80092702004408d811d01be007400f851f01a21124ac486f5004e4b241dc902a803f012406580ef0105007605d80bd01de0112008c0092702007c22480250022042406f804d07720104063804b01a5004600880c701a6035c04985570039004628f83fb089210842e68011013900969c08019014e012406580310086009401780de803f00249c0806501ce007c05580bb017a011404383b90aae023c002810901bd004609780111881012e28f805301a10066015800b00ca059400c810f0096059403280190002045406f938100be039c0f0804d81b240ac02180d680970594032801900be039c22483b9021e000408a80df2702059402f80e701fa01040498cdb018d01062cc9589004e03cc020403f80b6033201dc3030689003e1ff800e805b4e040ab402783ee009a010c3fb0041006600c802b83aa0002012c5cd08920fec1ba842100aa128c0678089004a1e843de883b0075009620080b680330054000804700120064ab98111009d006600a800100320c5400440198002009411e867f0012006403a80af00fa00ac1ae800b0772537c07f809c8057100c06f81990aae002a00cd02b008a0104201805707724c64404880f102a478407493fd00d20144211801901be0d74a6f80ff012100660229319101e47849fe8051089600fc64b802b012201340a084b306ca14c4a0381d1003100ae022804b2c19009600a8113005600940008122805700ac18a802c814b0344671800a805700ac0868047005a013c03a402b8056046400a402b808e00b401580df009e508c05080b501b2285c22682690f5a1edc23e404f81be07d4076800a803f039c004801f03c2013a043d4af24260ab200fc01f00de10240fe804f80f20202019c11d021602949ac8086803f01bc00f81651c96048403c80df009e03142ab83b9000a0474052400580660354134844d070e484c002401fa702007a077c1f700660ee488b40c981aa0322075ca3d05c228e200fc40900c6079c08e801f015e00c400540e987665252073c07d005b00b400a4007800e06da072c0072a71038e00395d881c3001cae240df800e424206ec0071bd9036e0038d5881b3001c79b40d7800e4612069c00720b9034600390bc8197001c80340c7800e3ce2062c00721b9030e00390fa817f001c65140bd800e45da05dc00722e902e60038de6816b001c89b40b3800e3fa2058c0071e4502be0038efe815b001c79a40ab800e3cca054c0071a7d029e0038ee0814b001c78740a3800e45e2050c0071f2d027e0038ed4813b001c7b64093800e3e62048c0071eb5023e0038f92811b001c7ce408b800e3e3a043c0071ef9021600390f68107001c8024081800e41fa03ec007216d01ee00390ae80ef001c85c4075800e42ea037c0071ce101b600390be80d7001c7954069800e413a033c0071bad018600390e880b3001c66e4057800e411a028c00720b1013e0039036809b001c8304049800e3eca023c0072049011600390568083001c778403f800e318201ec0071b6100d60038bde805b001c04740298846129c145401f800e42ec85090bd0772580200ac0071f8d002e00390a080133674003c00701020104003805f005201aa003c045010a00d400180450016002400f80070026440c0168dbb0ad205740ab904121e2442401993a48017002c041804880170024005802901020052014c01f0b323d7a005c02d0012007c00380130052002c0018dbb02ba042c0ab814f024e43c2005c0090016001c0098d2d27023a32016c0090016001c009806f1d4500a6004800b000e004c0168015270234b2004c0090102007c0148003000200f2014c009010200fc0148008807f002418a801e8053020c01f4009803e00d400180010092011c014815d049a02140038003003e057400981570ad20ed4000824d2a6e0fcc20980a3105a202c993804d020641f4082803302aa43f40048f7e809b3c44053817d1e2500a60228085006a000c000801f000e176c5698029077a006a014c047006a000c0248db3089201346da80010a6e037c6d78a550052269ca7089bc809b01140248035008e02140018db3076a000c01c9399034604b40c74049806a000c00f800700260114023804902ba04740858157010a0fcc1da8529009a3ff424d81331f01013608f8f0c8093011401a808500063652023c04504be00d2022c0350083000c000801f007b09341de80070026570a01ac035007a03e201ac03d006900fe00580011c7900f6003800b2702346200fc01f007a00fc00180810002001c00980831fc100fe00f800b000e004c73d403d803e00f401f80850006000402d80070bb62b4c0098c4b049a35e4213815701620d2a01fc003007d00b60018001000e004c126802d1af100fe0ad8006807b007c0058007002634b49c0800101c63a3200fc01f0106007c042801f007a08f4000824d084e00fc00385db15a6004c9948caf1aca055c056403d803e08f401ac001001638ea016c42702ae042c1a5401f803e0204003802d240600d46ca402d803e00d40168529007a06e40038013008a011c0ab8041205643fc8828033271501061f9800b000e176ca9f882d107a202c8ad83cd2462))) (q (ReplayFast.packedGroup 5 0x165c003402980b60d1a00cc005001e114c228800b004200e402d82a100fe006200ec4070072016c15084271886523401482a90b0a30b200cc0211a1a000c0a58005088a016c05f803d02a203b41d383ab010a0184213948d0b0a0aa2007c2d7032e00147a680210006052c222820d0032002c0a880af07fe285c3d687b701aa003a00cc14b05ae0594054803d04d2032419e807114ad001e054810701b5001600380050042000c00080190029001e01080030101001601180470042000c0408021000600040058d0d0aa200eca7e80df004e008c00a833d000a02bc134802d02160074227948715b50016002811d000d00b6010809d004e00bc0168076805f000c0ab402d8042002c001800104fe0052015c005000e009e0108013004b34340054023804215a40054021800a01ba00ec01d0145007e0028006803b001430b8006803707bc040400d8baa46ca003c06f000601f4000800d01020c1400394fd0011006603f8008800f003404080df002a147c19e80190256102c031802d007614dc22b8b29000e00ba00cc015003200b49018103007e002c0728fe51076208c03d809d0d2a01da00cc0090102006403f80b28033037c0f7805f089232840a883a700fe311400d8098801b00340054005803e004c06880050032007408a811701be01f402380970015007601580048033001400080a500110016002801480230174256828a800b001400e9381003201e4008401d80420066009800580f2001400c80118022030a00cc023003a001406280190065008e9428005800a007a010c07300220372002c01d0016010cac5811d0242042c06f8025018e008400293df0045009601293df004e0eac070806b010e01a2013c005015d009601080ae800b4d6404980910ab20012010c021077200c48154021a6b2024c04895890009007600e808080330eac1dc8018803b01f40058043003a007e008806c803b007401081030126007c9bd40218236037c224851f05ea009c41f91ff006e00841d581d501c50086224851f0236037c17a883f23fe00dc9bd81e10206028200ec01d01a1007e1dc81e101ad007622483fb0a3e00741d583b903aa038c9cb880f23c20bd462080df021200c49ef80e0803b147c224937b003a007c01b880f106e478417a80df0212027c4d0804102be1bac04686bd0c9a025200fc0a10212008406f401d8a3e16649ef801f00d60074045401f8a3e009406f85ef003e02ba021c0730011010622580d52a5620949c4401980c24f7c0424011803201e4040801100e60062018c0d70142021c06c402f889602c2008c1d500210096084809c8043147c37a89a12592) (q (ReplayFast.packedGroup 3 0x6e002800b00420aac1d5801d0a9a006a00ecc4300b1006e0108013000a002c1d3845108a600740ee95668033008c0108003007a002c0028445001e0544010800307720774042400f80360022003c02b032e0b5c0b28021000a000c003811d0216102426884d500c600ec00781570026083a007c2d7032e00147a6802102ca003c16e817302e2006401482691436544406093668053144c056401985ba05b40b980eb2879003e16694bb2b7d001e0078019004200140058d0d080e1144229803900b60a8401a9343000e109c265828a800f0084002800b1a1a101c22884530072016c1508035268600a405c809b00ce) (ReplayFast.packedGroup 2 0x40028014800300040018020800b001c00280df004e007c0908008800f0084001807f010100160038021005600940238023001e0014005801903ba0e9c20380130042016c01c956f084e005c57c800d00210066023807f0031003e00d8005800a002c0118021088a000c00781510011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37905 : (runProg 6 (evenMask 217) (s37905,get4 s37905 0) p37905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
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
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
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
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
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
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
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
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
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
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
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
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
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
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h44 h56 h66 h68 h78 h84 h85 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R Z7462 u104 104),(R u1 Z3 1)⟩,⟨Z1136,(R Z4716 u56 56),Z1136,Z1136⟩,⟨(R u37 Z1913 37),(R Z6130 u98 98),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2795,Z7030,Z2795,Z2795⟩⟩,⟨⟨(R u8 Z368 8),Z3860,(R (R Z7572 u21 21) u85 85),(R u8 Z368 8)⟩,⟨(R u27 Z1377 27),Z5472,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2230 44),(R (R Z6428 u21 21) u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2944 121),Z7109,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4356 u56 56),Z7675,(R u78 Z701 78)⟩,⟨Z1539,(R Z5647 u56 56),Z1539,Z1539⟩,⟨Z2433,Z6662,Z2433,Z2433⟩,⟨Z3187,(R (R Z7221 u21 21) u85 85),Z3187,Z3187⟩⟩,⟨⟨Z813,(R Z4538 u56 56),(R Z7810 u104 104),Z813⟩,⟨Z1733,Z5797,Z1733,Z1733⟩,⟨Z2620,Z6948,Z2620,Z2620⟩,⟨Z3303,Z7338,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R (R (R Z7491 u21 21) u85 85) u98 98),(R u65 Z31 65)⟩,⟨Z1173,Z5020,Z1173,Z1173⟩,⟨(R u37 Z1974 37),Z6216,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2830 u56 56),Z7051,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z481 u14 14),Z3891,(R (R (R (R Z7589 u21 21) u85 85) u98 98) u104 104),(R Z481 u14 14)⟩,⟨Z1394,Z5507,Z1394,Z1394⟩,⟨(R u37 Z2278 37),(R Z6462 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2978 121),(R Z7134 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u78 Z717 78),Z4396,Z7703,(R u78 Z717 78)⟩,⟨(R u27 Z1566 27),Z5710,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2449,Z6892,Z2449,Z2449⟩,⟨Z3206,(R Z7248 u98 98),Z3206,Z3206⟩⟩,⟨⟨(R Z905 u20 20),Z4586,Z7849,(R Z905 u20 20)⟩,⟨Z1814,(R Z5839 u56 56),Z1814,Z1814⟩,⟨Z2661,(R (R Z6966 u21 21) u85 85),Z2661,Z2661⟩,⟨Z3327,Z7390,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3746,Z7510,(R u65 Z125 65)⟩,⟨(R u8 Z1204 8),Z5272,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u121 Z2109 121),Z6314,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2858,(R Z7072 u98 98),Z2858,Z2858⟩⟩,⟨⟨(R u91 Z544 91),Z4120,(R (R (R Z7611 u21 21) u85 85) u104 104),(R u91 Z544 91)⟩,⟨(R u91 Z1430 91),(R Z5568 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2350,Z6526,Z2350,Z2350⟩,⟨Z3074,Z7160,Z3074,Z3074⟩⟩,⟨⟨Z754,Z4440,(R Z7755 u98 98),Z754⟩,⟨Z1622,(R Z5743 u56 56),Z1622,Z1622⟩,⟨(R u57 Z2490 57),Z6911,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3252,Z7281,Z3252,Z3252⟩⟩,⟨⟨(R u91 (R u84 Z967 84) 91),Z4624,(R u91 (R u84 Z967 84) 91),(R u91 (R u84 Z967 84) 91)⟩,⟨(R u37 Z1873 37),Z6032,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2690,Z6986,Z2690,Z2690⟩,⟨Z3441,(R (R Z7412 u21 21) u85 85),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z272 u14 14),Z3795,(R Z7545 u104 104),(R Z272 u14 14)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5443,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,(R Z6372 u104 104),Z2170,Z2170⟩,⟨(R u57 Z2915 57),Z7090,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u68 Z608 68),Z4248,(R Z7647 u98 98),(R u68 Z608 68)⟩,⟨Z1507,Z5602,Z1507,Z1507⟩,⟨Z2401,Z6580,Z2401,Z2401⟩,⟨(R u121 Z3142 121),(R Z7194 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z775,Z4492,Z7785,Z775⟩,⟨Z1648,(R Z5770 u56 56),Z1648,Z1648⟩,⟨Z2567,Z6930,Z2567,Z2567⟩,⟨Z3280,Z7317,Z3280,Z3280⟩⟩,⟨⟨(R u84 (R u68 Z1034 68) 84),Z4668,(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨(R u101 Z1895 101),Z6082,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2762,Z7007,Z2762,Z2762⟩,⟨Z3550,Z7432,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R Z7466 u104 104),(R u1 Z9 1)⟩,⟨Z1140,Z4724,Z1140,Z1140⟩,⟨(R u101 Z1940 101),Z6146,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2799,Z7036,Z2799,Z2799⟩⟩,⟨⟨(R u1 Z411 1),Z3866,(R (R Z7576 u21 21) u85 85),(R u1 Z411 1)⟩,⟨(R u91 Z1381 91),Z5482,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2235 44),(R (R Z6436 u21 21) u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2948 57),Z7114,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z705 78),Z4366,Z7680,(R u78 Z705 78)⟩,⟨(R u78 Z1543 78),Z5656,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2437,Z6688,Z2437,Z2437⟩,⟨Z3194,(R (R Z7226 u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨Z822,Z4546,(R Z7814 u104 104),Z822⟩,⟨Z1737,Z5801,Z1737,Z1737⟩,⟨Z2630,Z6953,Z2630,Z2630⟩,⟨Z3307,(R (R Z7354 u98 98) u104 104),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,(R (R Z7496 u21 21) u85 85),(R u1 Z40 1)⟩,⟨Z1183,Z5027,Z1183,Z1183⟩,⟨(R u101 Z1998 101),Z6238,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2836,Z7056,Z2836,Z2836⟩⟩,⟨⟨(R u78 Z486 78),Z4066,(R (R (R Z7594 u21 21) u85 85) u98 98),(R u78 Z486 78)⟩,⟨(R u27 Z1400 27),Z5525,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2307 101),Z6476,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2982 121),Z7139,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u78 Z722 78),(R Z4408 u56 56),(R (R Z7733 u98 98) u104 104),(R u78 Z722 78)⟩,⟨(R u91 Z1585 91),Z5718,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u44 Z2453 44),Z6897,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3210,(R Z7256 u98 98),Z3210,Z3210⟩⟩,⟨⟨(R Z909 u20 20),Z4594,(R Z909 u20 20),(R Z909 u20 20)⟩,⟨Z1819,(R Z5849 u56 56),Z1819,Z1819⟩,⟨Z2676,(R (R Z6970 u21 21) u85 85),Z2676,Z2676⟩,⟨Z3372,(R (R Z7398 u21 21) u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3752,(R Z7525 u98 98),(R u65 Z130 65)⟩,⟨(R u84 Z1228 84),(R Z5294 u56 56),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u44 Z2128 44),Z6336,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2890,Z7077,Z2890,Z2890⟩⟩,⟨⟨(R u91 Z554 91),Z4204,(R (R Z7621 u21 21) u85 85),(R u91 Z554 91)⟩,⟨Z1477,(R Z5577 u56 56),Z1477,Z1477⟩,⟨(R Z2355 u14 14),(R (R Z6540 u98 98) u104 104),(R Z2355 u14 14),(R Z2355 u14 14)⟩,⟨(R Z3101 u108 108),Z7165,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z759,Z4452,(R Z7762 u98 98),Z759⟩,⟨Z1629,(R Z5749 u56 56),Z1629,Z1629⟩,⟨(R u121 Z2529 121),Z6915,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3260,Z7289,Z3260,Z3260⟩⟩,⟨⟨(R u91 Z977 91),(R Z4636 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1879 37),Z6046,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2694,(R (R Z6993 u98 98) u104 104),Z2694,Z2694⟩,⟨Z3447,(R (R Z7417 u21 21) u85 85),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3813,Z7555,(R Z347 u72 72)⟩,⟨Z1324,Z5452,Z1324,Z1324⟩,⟨Z2214,Z6390,Z2214,Z2214⟩,⟨(R u121 Z2931 121),(R (R Z7095 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z634,Z4320,(R Z7652 u104 104),Z634⟩,⟨Z1515,Z5608,Z1515,Z1515⟩,⟨Z2407,Z6592,Z2407,Z2407⟩,⟨Z3155,(R (R Z7202 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z784,Z4502,Z7791,Z784⟩,⟨Z1654,Z5778,Z1654,Z1654⟩,⟨Z2578,Z6935,Z2578,Z2578⟩,⟨Z3291,(R (R (R Z7322 u21 21) u85 85) u98 98),Z3291,Z3291⟩⟩,⟨⟨Z1106,Z4676,Z1106,Z1106⟩,⟨(R u101 Z1899 101),Z6090,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2775 u56 56),(R Z7012 u104 104),(R Z2775 u56 56),(R Z2775 u56 56)⟩,⟨Z3568,(R (R Z7445 u98 98) u104 104),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3639,Z7476,(R u1 Z16 1)⟩,⟨(R Z1144 u85 85),Z4732,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1960 37),Z6178,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2803,Z7041,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z441 65),Z3876,(R (R (R Z7580 u21 21) u85 85) u104 104),(R u65 Z441 65)⟩,⟨(R u91 Z1385 91),Z5491,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2239 44),(R (R Z6442 u21 21) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2952 57),Z7119,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z709 78),Z4378,(R Z7691 u98 98),(R u78 Z709 78)⟩,⟨Z1548,Z5663,Z1548,Z1548⟩,⟨(R u44 Z2441 44),Z6884,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3198,Z7232,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z859 65),Z4556,Z7835,(R u65 Z859 65)⟩,⟨Z1775,(R Z5812 u56 56),Z1775,Z1775⟩,⟨Z2642,Z6957,Z2642,Z2642⟩,⟨Z3311,Z7369,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3692,Z7501,(R u1 Z44 1)⟩,⟨(R Z1195 u85 85),(R Z5038 u56 56),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u8 Z2020 8),(R Z6256 u98 98),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2841,(R Z7060 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z498 78),Z4092,(R (R Z7600 u21 21) u85 85),(R u78 Z498 78)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5541,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R u101 Z2316 101),Z6486,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7146 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z728,Z4416,(R Z7740 u98 98),Z728⟩,⟨(R u91 Z1592 91),Z5723,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2471,Z6901,Z2471,Z2471⟩,⟨Z3234,Z7264,Z3234,Z3234⟩⟩,⟨⟨(R u84 Z920 84),Z4604,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1824,(R Z5857 u56 56),Z1824,Z1824⟩,⟨(R u84 Z2682 84),(R Z6974 u104 104),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3378,Z7402,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3757,Z7533,(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1236,(R Z5427 u56 56),Z1236,Z1236⟩,⟨Z2150,Z6354,Z2150,Z2150⟩,⟨Z2898,Z7081,Z2898,Z2898⟩⟩,⟨⟨Z560,Z4220,(R (R Z7625 u21 21) u85 85),Z560⟩,⟨Z1496,Z5587,Z1496,Z1496⟩,⟨(R u78 Z2368 78),(R Z6556 u98 98),(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨(R u57 Z3106 57),Z7172,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z764,Z4464,(R Z7771 u104 104),Z764⟩,⟨Z1635,Z5758,Z1635,Z1635⟩,⟨Z2542,(R (R Z6919 u21 21) u85 85),Z2542,Z2542⟩,⟨Z3265,(R (R Z7294 u21 21) u85 85),Z3265,Z3265⟩⟩,⟨⟨(R u84 (R u68 Z1021 68) 84),Z4648,(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨(R u37 Z1885 37),Z6054,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2708 37),(R Z6998 u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3489,(R (R Z7421 u21 21) u85 85),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z352,Z3822,Z7562,Z352⟩,⟨Z1347,Z5462,Z1347,Z1347⟩,⟨(R Z2221 u108 108),(R (R Z6404 u21 21) u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2935 121),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z647 78),Z4332,Z7658,(R u78 Z647 78)⟩,⟨Z1530,Z5616,Z1530,Z1530⟩,⟨Z2418,(R Z6612 u104 104),Z2418,Z2418⟩,⟨Z3173,(R Z7207 u104 104),Z3173,Z3173⟩⟩,⟨⟨(R u8 Z795 8),Z4512,Z7795,(R u8 Z795 8)⟩,⟨Z1658,(R Z5784 u56 56),Z1658,Z1658⟩,⟨Z2589,Z6940,Z2589,Z2589⟩,⟨Z3295,(R (R Z7327 u21 21) u85 85),Z3295,Z3295⟩⟩,⟨⟨Z1110,Z4692,Z1110,Z1110⟩,⟨(R u101 Z1904 101),Z6102,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2779 u56 56),Z7022,(R Z2779 u56 56),(R Z2779 u56 56)⟩,⟨Z3589,(R Z7451 u98 98),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,Z7483,(R u65 Z27 65)⟩,⟨Z1148,(R Z4962 u56 56),Z1148,Z1148⟩,⟨(R u37 Z1970 37),Z6190,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2817,(R Z7045 u104 104),Z2817,Z2817⟩⟩,⟨⟨Z455,Z3882,(R (R Z7585 u21 21) u85 85),Z455⟩,⟨(R u91 Z1390 91),Z5497,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2243 44),(R Z6454 u98 98),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u121 Z2974 121),(R (R Z7129 u98 98) u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z713 78),Z4388,(R Z7697 u104 104),(R u78 Z713 78)⟩,⟨(R u27 Z1559 27),Z5691,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2445,(R (R Z6888 u21 21) u85 85),Z2445,Z2445⟩,⟨Z3202,Z7236,Z3202,Z3202⟩⟩,⟨⟨Z892,Z4572,Z7839,Z892⟩,⟨Z1788,(R Z5828 u56 56),Z1788,Z1788⟩,⟨Z2647,(R (R (R Z6961 u21 21) u85 85) u98 98),Z2647,Z2647⟩,⟨Z3315,(R Z7374 u104 104),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3729,Z7506,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1199,Z5236,Z1199,Z1199⟩,⟨(R u121 Z2093 121),Z6284,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2850,Z7068,Z2850,Z2850⟩⟩,⟨⟨Z512,Z4104,(R (R (R Z7607 u21 21) u85 85) u104 104),Z512⟩,⟨(R u91 Z1426 91),Z5550,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2325,Z6510,Z2325,Z2325⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7150 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z749,Z4426,(R (R Z7745 u98 98) u104 104),Z749⟩,⟨Z1603,Z5736,Z1603,Z1603⟩,⟨(R Z2484 u108 108),Z6906,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3245,(R Z7269 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R Z934 u66 66),Z4616,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u44 Z1832 44),(R Z5870 u56 56),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u84 Z2686 84),Z6979,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3417,Z7407,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3784,(R Z7541 u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u84 Z1245 84),Z5433,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z2166 u108 108),(R Z6364 u98 98),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R Z2908 u104 104),(R Z7085 u98 98),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u68 Z593 68),Z4228,Z7640,(R u68 Z593 68)⟩,⟨Z1501,Z5596,Z1501,Z1501⟩,⟨Z2382,(R Z6566 u98 98),Z2382,Z2382⟩,⟨(R u121 Z3132 121),Z7188,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z771,Z4476,(R Z7775 u104 104),Z771⟩,⟨Z1644,(R Z5764 u56 56),Z1644,Z1644⟩,⟨Z2560,(R Z6924 u104 104),Z2560,Z2560⟩,⟨Z3271,(R Z7310 u98 98),Z3271,Z3271⟩⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),(R Z4660 u56 56),(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u101 Z1891 101),(R Z6064 u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2740 101),Z7003,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3496,Z7428,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3833,(R (R Z7567 u21 21) u85 85),(R u8 Z361 8)⟩,⟨Z1356,Z5467,Z1356,Z1356⟩,⟨(R u44 Z2226 44),(R (R Z6414 u21 21) u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2940 121),(R (R Z7104 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z670,Z4342,(R Z7664 u104 104),Z670⟩,⟨Z1535,Z5623,Z1535,Z1535⟩,⟨Z2429,(R Z6622 u104 104),Z2429,Z2429⟩,⟨Z3181,(R (R Z7215 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R u78 Z806 78),Z4526,(R Z7806 u104 104),(R u78 Z806 78)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5789,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2593 u98 98),Z6944,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3299,(R Z7333 u98 98),Z3299,Z3299⟩⟩,⟨⟨Z1114,Z4708,Z1114,Z1114⟩,⟨(R u37 Z1909 37),Z6121,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2791,Z7026,Z2791,Z2791⟩,⟨Z3603,Z7457,Z3603,Z3603⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R Z7463 u104 104),(R u1 Z4 1)⟩,⟨Z1137,(R Z4718 u56 56),Z1137,Z1137⟩,⟨(R u37 Z1914 37),Z6134,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2796,Z7031,Z2796,Z2796⟩⟩,⟨⟨(R u8 Z369 8),Z3861,(R (R Z7573 u21 21) u85 85),(R u8 Z369 8)⟩,⟨(R u91 Z1378 91),Z5474,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2231 44),(R (R Z6430 u21 21) u85 85),(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨(R u121 Z2945 121),(R Z7110 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z702 78),Z4358,Z7676,(R u78 Z702 78)⟩,⟨(R u78 Z1540 78),(R Z5648 u56 56),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2434,Z6664,Z2434,Z2434⟩,⟨Z3188,(R (R Z7222 u21 21) u85 85),Z3188,Z3188⟩⟩,⟨⟨(R u78 Z815 78),(R Z4540 u56 56),(R Z7811 u104 104),(R u78 Z815 78)⟩,⟨Z1734,(R Z5798 u56 56),Z1734,Z1734⟩,⟨Z2621,(R Z6949 u98 98),Z2621,Z2621⟩,⟨Z3304,Z7339,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R (R Z7492 u21 21) u85 85),(R u65 Z32 65)⟩,⟨Z1180,Z5021,Z1180,Z1180⟩,⟨(R u101 Z1995 101),Z6218,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2831 u56 56),Z7052,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z482 u14 14),Z3930,(R (R (R Z7591 u21 21) u85 85) u98 98),(R Z482 u14 14)⟩,⟨(R u27 Z1395 27),Z5508,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2285 37),(R Z6464 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2979 121),(R Z7135 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z719 78),Z4400,Z7704,(R u78 Z719 78)⟩,⟨(R u27 Z1571 27),Z5712,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2450,(R Z6893 u104 104),Z2450,Z2450⟩,⟨Z3207,(R (R Z7249 u98 98) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R Z906 u20 20),Z4588,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1815,(R Z5843 u56 56),Z1815,Z1815⟩,⟨(R (R Z2670 u20 20) u56 56),(R (R Z6967 u21 21) u85 85),(R (R Z2670 u20 20) u56 56),(R (R Z2670 u20 20) u56 56)⟩,⟨Z3337,Z7394,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3747,(R Z7512 u98 98),(R u65 Z126 65)⟩,⟨(R u8 Z1209 8),(R Z5273 u56 56),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2112,Z6316,Z2112,Z2112⟩,⟨Z2886,Z7073,Z2886,Z2886⟩⟩,⟨⟨(R u91 Z546 91),Z4194,(R (R Z7618 u21 21) u85 85),(R u91 Z546 91)⟩,⟨Z1447,Z5569,Z1447,Z1447⟩,⟨(R Z2351 u14 14),(R Z6534 u98 98),(R Z2351 u14 14),(R Z2351 u14 14)⟩,⟨Z3089,Z7161,Z3089,Z3089⟩⟩,⟨⟨Z755,Z4442,(R Z7756 u98 98),Z755⟩,⟨Z1626,Z5745,Z1626,Z1626⟩,⟨(R u121 Z2516 121),Z6912,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3257,Z7282,Z3257,Z3257⟩⟩,⟨⟨(R u91 (R u84 Z970 84) 91),Z4628,(R u91 (R u84 Z970 84) 91),(R u91 (R u84 Z970 84) 91)⟩,⟨(R u37 Z1875 37),Z6034,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u84 Z2691 84),Z6988,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3443,(R (R (R Z7413 u21 21) u85 85) u98 98),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z3799,Z7552,(R (R Z296 u66 66) u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5444,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2175 44),Z6378,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2916 57),Z7091,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z614 u108 108),Z4250,(R Z7648 u98 98),(R Z614 u108 108)⟩,⟨Z1509,(R Z5604 u56 56),Z1509,Z1509⟩,⟨Z2403,Z6586,Z2403,Z2403⟩,⟨(R u121 Z3143 121),Z7196,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z776,Z4496,Z7786,Z776⟩,⟨Z1651,Z5773,Z1651,Z1651⟩,⟨Z2568,Z6932,Z2568,Z2568⟩,⟨Z3283,Z7319,Z3283,Z3283⟩⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),Z4670,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u101 Z1896 101),Z6084,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2770,Z7008,Z2770,Z2770⟩,⟨Z3563,(R Z7434 u98 98),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3633,(R Z7467 u104 104),(R u1 Z10 1)⟩,⟨Z1141,Z4726,Z1141,Z1141⟩,⟨(R u101 Z1941 101),Z6154,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2800,Z7038,Z2800,Z2800⟩⟩,⟨⟨(R u1 Z424 1),Z3868,(R (R Z7577 u21 21) u85 85),(R u1 Z424 1)⟩,⟨(R u91 Z1382 91),(R Z5484 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2236 44),(R (R Z6438 u21 21) u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2949 57),Z7115,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z706 78),Z4368,Z7683,(R u78 Z706 78)⟩,⟨Z1544,(R Z5659 u56 56),Z1544,Z1544⟩,⟨Z2438,Z6690,Z2438,Z2438⟩,⟨Z3195,(R Z7228 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R Z828 u72 72),Z4548,(R Z7815 u104 104),(R Z828 u72 72)⟩,⟨Z1765,(R Z5803 u56 56),Z1765,Z1765⟩,⟨Z2632,Z6954,Z2632,Z2632⟩,⟨Z3308,(R Z7356 u98 98),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R (R Z7497 u21 21) u85 85),(R u1 Z41 1)⟩,⟨Z1184,Z5029,Z1184,Z1184⟩,⟨(R u101 Z1999 101),Z6240,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2837,Z7057,Z2837,Z2837⟩⟩,⟨⟨(R u78 Z491 78),Z4080,(R (R (R Z7595 u21 21) u85 85) u98 98),(R u78 Z491 78)⟩,⟨(R u27 Z1401 27),Z5529,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2310 101),Z6478,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2998,Z7140,Z2998,Z2998⟩⟩,⟨⟨(R u78 Z723 78),Z4410,(R Z7735 u98 98),(R u78 Z723 78)⟩,⟨(R u91 Z1586 91),Z5719,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2455,Z6898,Z2455,Z2455⟩,⟨Z3211,(R Z7257 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u84 Z910 84),Z4596,(R u84 Z910 84),(R u84 Z910 84)⟩,⟨(R u44 Z1820 44),Z5850,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u84 Z2677 84),Z6971,(R u84 Z2677 84),(R u84 Z2677 84)⟩,⟨Z3373,Z7399,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3753,(R Z7528 u98 98),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1231,Z5296,Z1231,Z1231⟩,⟨(R u44 Z2130 44),Z6344,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2892,Z7078,Z2892,Z2892⟩⟩,⟨⟨(R u91 Z555 91),Z4208,(R (R Z7622 u21 21) u85 85),(R u91 Z555 91)⟩,⟨Z1489,(R Z5581 u56 56),Z1489,Z1489⟩,⟨(R u78 Z2362 78),(R Z6546 u98 98),(R u78 Z2362 78),(R u78 Z2362 78)⟩,⟨(R Z3102 u108 108),Z7167,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z760,(R Z4454 u56 56),(R Z7764 u98 98),Z760⟩,⟨Z1630,Z5754,Z1630,Z1630⟩,⟨(R u121 Z2532 121),Z6916,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3262,Z7290,Z3262,Z3262⟩⟩,⟨⟨(R u91 Z979 91),Z4640,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1880 37),Z6048,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2700,(R Z6995 u98 98),Z2700,Z2700⟩,⟨Z3449,(R (R Z7418 u21 21) u85 85),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3814,Z7556,(R Z348 u72 72)⟩,⟨Z1329,Z5457,Z1329,Z1329⟩,⟨(R Z2217 u108 108),Z6394,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2932 121),(R (R Z7096 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z640 u14 14),Z4324,Z7654,(R Z640 u14 14)⟩,⟨Z1518,Z5610,Z1518,Z1518⟩,⟨Z2412,(R Z6606 u104 104),Z2412,Z2412⟩,⟨Z3158,Z7203,Z3158,Z3158⟩⟩,⟨⟨(R u8 Z785 8),Z4504,Z7792,(R u8 Z785 8)⟩,⟨Z1655,(R Z5779 u56 56),Z1655,Z1655⟩,⟨Z2580,(R Z6936 u98 98),Z2580,Z2580⟩,⟨Z3292,(R (R Z7323 u21 21) u85 85),Z3292,Z3292⟩⟩,⟨⟨Z1107,(R Z4680 u56 56),Z1107,Z1107⟩,⟨(R u101 Z1901 101),Z6092,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2776 u56 56),(R Z7013 u104 104),(R Z2776 u56 56),(R Z2776 u56 56)⟩,⟨Z3569,(R Z7447 u98 98),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,Z7478,(R u1 Z18 1)⟩,⟨(R Z1145 u85 85),Z4953,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1961 37),(R (R Z6182 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2804,Z7042,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z443 65),Z3879,(R (R Z7582 u21 21) u85 85),(R u65 Z443 65)⟩,⟨(R u91 Z1387 91),Z5492,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2240 44),(R (R Z6444 u21 21) u85 85),(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R u57 Z2953 57),Z7122,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z710 78),Z4380,(R Z7693 u98 98),(R u78 Z710 78)⟩,⟨Z1553,Z5671,Z1553,Z1553⟩,⟨(R u44 Z2442 44),Z6885,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3199,Z7233,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z866 65),Z4560,Z7836,(R u65 Z866 65)⟩,⟨Z1782,Z5814,Z1782,Z1782⟩,⟨Z2644,Z6958,Z2644,Z2644⟩,⟨Z3312,(R Z7371 u104 104),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3694,(R Z7502 u98 98),(R u1 Z45 1)⟩,⟨(R Z1196 u85 85),Z5039,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u8 Z2029 8),(R Z6262 u104 104),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2842,Z7062,Z2842,Z2842⟩⟩,⟨⟨Z501,Z4094,(R (R Z7602 u21 21) u85 85),Z501⟩,⟨(R u91 Z1423 91),Z5542,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),(R Z6494 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7147 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z733,Z4420,(R (R Z7742 u98 98) u104 104),Z733⟩,⟨(R u91 Z1596 91),Z5730,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2477,Z6903,Z2477,Z2477⟩,⟨Z3237,(R Z7266 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u84 Z922 84),(R Z4605 u56 56),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u44 Z1826 44),(R Z5858 u56 56),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u84 Z2683 84),Z6976,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3380,(R Z7403 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3778,Z7535,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u84 Z1238 84),Z5430,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2162,Z6356,Z2162,Z2162⟩,⟨Z2900,(R (R Z7082 u21 21) u85 85),Z2900,Z2900⟩⟩,⟨⟨Z565,Z4222,(R (R Z7627 u21 21) u85 85),Z565⟩,⟨(R Z1498 u85 85),Z5589,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u78 Z2371 78),(R Z6560 u98 98),(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨(R u57 Z3111 57),Z7176,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z765,Z4468,(R Z7772 u104 104),Z765⟩,⟨Z1640,Z5759,Z1640,Z1640⟩,⟨Z2553,Z6920,Z2553,Z2553⟩,⟨Z3267,(R Z7299 u104 104),Z3267,Z3267⟩⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),Z4652,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R u37 Z1888 37),Z6056,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u101 Z2729 101),(R Z6999 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3491,(R (R Z7422 u21 21) u85 85),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3823,Z7564,(R u8 Z355 8)⟩,⟨Z1351,Z5463,Z1351,Z1351⟩,⟨Z2222,(R (R Z6406 u21 21) u85 85),Z2222,Z2222⟩,⟨(R u121 Z2936 121),(R (R Z7101 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z648 78),Z4336,(R Z7661 u104 104),(R u78 Z648 78)⟩,⟨(R u78 Z1532 78),Z5618,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2420,(R Z6614 u104 104),Z2420,Z2420⟩,⟨Z3174,Z7209,Z3174,Z3174⟩⟩,⟨⟨(R u8 Z797 8),Z4516,(R Z7803 u104 104),(R u8 Z797 8)⟩,⟨Z1659,(R Z5785 u56 56),Z1659,Z1659⟩,⟨(R Z2590 u98 98),Z6941,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3296,(R (R Z7329 u21 21) u85 85),Z3296,Z3296⟩⟩,⟨⟨Z1111,(R Z4696 u56 56),Z1111,Z1111⟩,⟨(R u37 Z1906 37),Z6106,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2781,Z7023,Z2781,Z2781⟩,⟨Z3591,(R Z7453 u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,Z7486,(R u65 Z28 65)⟩,⟨Z1157,Z4980,Z1157,Z1157⟩,⟨(R u37 Z1971 37),(R Z6194 u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2824,Z7047,Z2824,Z2824⟩⟩,⟨⟨Z459,Z3883,(R (R Z7586 u21 21) u85 85),Z459⟩,⟨(R u91 Z1391 91),(R Z5503 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2245 44),(R Z6456 u98 98),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u121 Z2975 121),(R Z7131 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u78 Z714 78),Z4390,Z7699,(R u78 Z714 78)⟩,⟨(R u27 Z1560 27),(R Z5702 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u44 Z2446 44),Z6889,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3203,(R Z7238 u98 98),Z3203,Z3203⟩⟩,⟨⟨Z901,(R Z4576 u56 56),Z7840,Z901⟩,⟨Z1799,Z5829,Z1799,Z1799⟩,⟨Z2649,(R (R Z6962 u21 21) u85 85),Z2649,Z2649⟩,⟨Z3316,(R Z7375 u104 104),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3742,Z7507,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1200 u85 85),Z5240,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2100 121),(R (R Z6298 u21 21) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2853,(R (R Z7069 u21 21) u85 85),Z2853,Z2853⟩⟩,⟨⟨(R u27 Z518 27),(R Z4108 u56 56),(R (R (R Z7608 u21 21) u85 85) u104 104),(R u27 Z518 27)⟩,⟨(R u91 Z1427 91),Z5552,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2329,Z6512,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7151 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z751,Z4428,(R (R Z7746 u98 98) u104 104),Z751⟩,⟨Z1606,Z5737,Z1606,Z1606⟩,⟨(R Z2485 u104 104),(R Z6907 u98 98),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3246,(R Z7270 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z936,Z4620,Z936,Z936⟩,⟨(R u44 Z1835 44),(R Z5871 u56 56),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2687,Z6980,Z2687,Z2687⟩,⟨Z3418,Z7408,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3786,(R Z7542 u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1251 u72 72),Z5436,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6366,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R Z2909 u104 104),Z7086,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u68 Z596 68),Z4232,(R Z7643 u98 98),(R u68 Z596 68)⟩,⟨Z1502,Z5599,Z1502,Z1502⟩,⟨Z2388,(R Z6570 u104 104),Z2388,Z2388⟩,⟨(R u121 Z3136 121),(R (R Z7189 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z772,Z4480,Z7782,Z772⟩,⟨Z1645,Z5765,Z1645,Z1645⟩,⟨Z2562,Z6927,Z2562,Z2562⟩,⟨Z3274,(R Z7312 u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u84 Z1030 84),Z4662,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u101 Z1892 101),Z6068,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2753,Z7004,Z2753,Z2753⟩,⟨Z3538,Z7429,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3854,(R (R (R Z7568 u21 21) u85 85) u98 98),(R u8 Z362 8)⟩,⟨Z1357,Z5468,Z1357,Z1357⟩,⟨(R u44 Z2227 44),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2941 121),(R (R Z7105 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4344,(R Z7665 u104 104),(R u78 Z698 78)⟩,⟨(R u78 Z1536 78),(R Z5634 u56 56),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2430,(R Z6626 u104 104),Z2430,Z2430⟩,⟨Z3182,(R (R Z7216 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨(R u78 Z807 78),Z4528,(R Z7807 u104 104),(R u78 Z807 78)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5792 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2594,Z6945,Z2594,Z2594⟩,⟨Z3300,Z7334,Z3300,Z3300⟩⟩,⟨⟨Z1115,(R Z4710 u56 56),Z1115,Z1115⟩,⟨(R u37 Z1910 37),Z6122,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2792,Z7027,Z2792,Z2792⟩,⟨Z3604,Z7458,Z3604,Z3604⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R Z7464 u104 104),(R u1 Z5 1)⟩,⟨Z1138,(R Z4720 u56 56),Z1138,Z1138⟩,⟨(R u37 Z1915 37),(R Z6138 u104 104),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2797,Z7032,Z2797,Z2797⟩⟩,⟨⟨(R u8 Z373 8),Z3862,(R (R Z7574 u21 21) u85 85),(R u8 Z373 8)⟩,⟨(R u91 Z1379 91),Z5475,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2232 44),(R (R Z6432 u21 21) u85 85),(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨Z2946,Z7112,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z703 78),Z4360,Z7678,(R u78 Z703 78)⟩,⟨Z1541,Z5654,Z1541,Z1541⟩,⟨Z2435,Z6670,Z2435,Z2435⟩,⟨Z3192,(R (R Z7224 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨(R u78 Z816 78),Z4542,(R Z7812 u104 104),(R u78 Z816 78)⟩,⟨Z1735,Z5799,Z1735,Z1735⟩,⟨Z2623,Z6950,Z2623,Z2623⟩,⟨Z3305,Z7340,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3666,(R (R (R Z7493 u21 21) u85 85) u104 104),(R u65 Z33 65)⟩,⟨Z1181,Z5022,Z1181,Z1181⟩,⟨(R u101 Z1996 101),Z6222,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2833,Z7054,Z2833,Z2833⟩⟩,⟨⟨(R Z484 u14 14),Z4056,(R (R (R Z7592 u21 21) u85 85) u98 98),(R Z484 u14 14)⟩,⟨(R u27 Z1397 27),Z5512,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2291 37),Z6470,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2980 121),(R Z7136 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u78 Z720 78),Z4404,Z7719,(R u78 Z720 78)⟩,⟨(R u91 Z1580 91),(R Z5713 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2451,Z6895,Z2451,Z2451⟩,⟨Z3208,(R Z7251 u98 98),Z3208,Z3208⟩⟩,⟨⟨(R Z907 u20 20),Z4592,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1817,(R Z5847 u56 56),Z1817,Z1817⟩,⟨(R (R Z2672 u20 20) u56 56),(R (R Z6968 u21 21) u85 85),(R (R Z2672 u20 20) u56 56),(R (R Z2672 u20 20) u56 56)⟩,⟨Z3339,Z7395,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3749,Z7519,(R u65 Z127 65)⟩,⟨(R u8 Z1215 8),Z5276,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2117,(R Z6318 u104 104),Z2117,Z2117⟩,⟨Z2887,(R Z7074 u104 104),Z2887,Z2887⟩⟩,⟨⟨(R u91 Z548 91),Z4196,(R (R Z7619 u21 21) u85 85),(R u91 Z548 91)⟩,⟨(R Z1469 u21 21),Z5570,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2353 u14 14),(R Z6536 u98 98),(R Z2353 u14 14),(R Z2353 u14 14)⟩,⟨(R Z3099 u108 108),Z7162,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z757,Z4444,(R Z7758 u98 98),Z757⟩,⟨Z1627,(R Z5747 u56 56),Z1627,Z1627⟩,⟨(R u121 Z2523 121),Z6913,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3258,Z7285,Z3258,Z3258⟩⟩,⟨⟨(R u91 (R u84 Z971 84) 91),Z4632,(R u91 (R u84 Z971 84) 91),(R u91 (R u84 Z971 84) 91)⟩,⟨(R u37 Z1876 37),Z6036,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u84 Z2692 84),Z6990,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3445,(R (R Z7414 u21 21) u85 85),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z300,Z3810,Z7553,Z300⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5447,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2207,Z6380,Z2207,Z2207⟩,⟨(R u57 Z2929 57),Z7092,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z618,Z4252,(R Z7649 u98 98),Z618⟩,⟨Z1511,Z5605,Z1511,Z1511⟩,⟨Z2404,Z6588,Z2404,Z2404⟩,⟨(R u121 Z3144 121),Z7199,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z777,(R Z4498 u56 56),Z7788,Z777⟩,⟨Z1652,Z5774,Z1652,Z1652⟩,⟨Z2571,(R (R Z6933 u21 21) u85 85),Z2571,Z2571⟩,⟨(R Z3288 u56 56),(R (R Z7320 u21 21) u85 85),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u84 Z1037 84),Z4672,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u101 Z1897 101),Z6086,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2771,(R Z7010 u104 104),Z2771,Z2771⟩,⟨Z3564,Z7435,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3635,Z7474,(R u1 Z13 1)⟩,⟨(R Z1142 u85 85),Z4728,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1958,Z6162,Z1958,Z1958⟩,⟨Z2801,Z7039,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z434 65),Z3874,(R (R (R Z7578 u21 21) u85 85) u98 98),(R u65 Z434 65)⟩,⟨(R u91 Z1383 91),Z5488,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2237 44),(R (R Z6440 u21 21) u85 85),(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨(R u57 Z2950 57),Z7116,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z707 78),Z4372,Z7685,(R u78 Z707 78)⟩,⟨(R u78 Z1545 78),Z5660,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2439,Z6692,Z2439,Z2439⟩,⟨Z3196,Z7229,Z3196,Z3196⟩⟩,⟨⟨Z830,Z4550,(R Z7817 u104 104),Z830⟩,⟨Z1771,Z5805,Z1771,Z1771⟩,⟨Z2639,Z6955,Z2639,Z2639⟩,⟨Z3309,(R Z7361 u98 98),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R (R Z7498 u21 21) u85 85),(R u1 Z42 1)⟩,⟨Z1193,(R Z5032 u56 56),Z1193,Z1193⟩,⟨(R u101 Z2000 101),(R (R Z6244 u21 21) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2839,(R Z7058 u98 98),Z2839,Z2839⟩⟩,⟨⟨(R u78 Z492 78),Z4084,(R (R (R Z7596 u21 21) u85 85) u98 98),(R u78 Z492 78)⟩,⟨(R u27 Z1404 27),(R Z5538 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2311 101),Z6480,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7142,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z724,Z4412,(R Z7737 u98 98),Z724⟩,⟨(R u91 Z1590 91),(R Z5721 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2464,Z6899,Z2464,Z2464⟩,⟨Z3219,Z7259,Z3219,Z3219⟩⟩,⟨⟨(R u84 Z911 84),Z4597,(R u84 Z911 84),(R u84 Z911 84)⟩,⟨Z1821,Z5851,Z1821,Z1821⟩,⟨(R u84 Z2680 84),(R Z6972 u98 98),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3375,Z7400,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3754,(R Z7529 u98 98),(R u84 (R u68 Z177 68) 84)⟩,⟨(R u84 Z1232 84),(R Z5303 u56 56),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u44 Z2132 44),(R (R Z6350 u21 21) u85 85),(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨Z2894,Z7079,Z2894,Z2894⟩⟩,⟨⟨(R u91 Z557 91),Z4212,(R (R Z7623 u21 21) u85 85),(R u91 Z557 91)⟩,⟨(R Z1494 u85 85),(R Z5582 u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u78 Z2365 78),(R Z6552 u98 98),(R u78 Z2365 78),(R u78 Z2365 78)⟩,⟨(R Z3103 u108 108),Z7168,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z761,(R Z4456 u56 56),(R Z7765 u98 98),Z761⟩,⟨Z1631,Z5755,Z1631,Z1631⟩,⟨Z2537,Z6917,Z2537,Z2537⟩,⟨Z3263,Z7292,Z3263,Z3263⟩⟩,⟨⟨(R u91 Z980 91),Z4644,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1881 37),(R (R Z6050 u21 21) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2703 37),(R Z6996 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3463,(R (R Z7419 u21 21) u85 85),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3816,Z7558,(R Z349 u72 72)⟩,⟨Z1330,(R Z5460 u56 56),Z1330,Z1330⟩,⟨(R Z2219 u108 108),Z6398,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2933 121),(R (R (R Z7097 u21 21) u85 85) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z643 u14 14),Z4326,Z7655,(R Z643 u14 14)⟩,⟨(R Z1526 u14 14),Z5611,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2414,(R Z6608 u104 104),Z2414,Z2414⟩,⟨Z3160,Z7204,Z3160,Z3160⟩⟩,⟨⟨(R u8 Z786 8),Z4506,Z7793,(R u8 Z786 8)⟩,⟨Z1656,Z5782,Z1656,Z1656⟩,⟨Z2585,Z6937,Z2585,Z2585⟩,⟨Z3293,(R (R (R Z7324 u21 21) u85 85) u104 104),Z3293,Z3293⟩⟩,⟨⟨Z1108,Z4684,Z1108,Z1108⟩,⟨(R u101 Z1902 101),Z6098,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2777 u56 56),(R Z7014 u104 104),(R Z2777 u56 56),(R Z2777 u56 56)⟩,⟨Z3570,(R Z7449 u98 98),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,Z7481,(R u65 Z24 65)⟩,⟨(R Z1146 u85 85),Z4959,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1962 37),(R (R Z6184 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2805,(R Z7043 u98 98),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R (R Z7583 u21 21) u85 85),(R u65 Z447 65)⟩,⟨(R u91 Z1388 91),(R Z5495 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2241 44),(R (R Z6446 u21 21) u85 85),(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R u57 Z2955 57),Z7126,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z711 78),Z4384,(R Z7695 u98 98),(R u78 Z711 78)⟩,⟨(R u27 Z1554 27),Z5673,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2443,Z6886,Z2443,Z2443⟩,⟨Z3200,Z7234,Z3200,Z3200⟩⟩,⟨⟨(R Z878 u85 85),Z4564,Z7837,(R Z878 u85 85)⟩,⟨Z1786,(R Z5819 u56 56),Z1786,Z1786⟩,⟨Z2645,(R (R Z6959 u21 21) u85 85),Z2645,Z2645⟩,⟨Z3313,(R Z7372 u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z88,Z3726,Z7503,Z88⟩,⟨(R Z1197 u85 85),(R Z5043 u56 56),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2032 u56 56),Z6270,(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨Z2845,Z7066,Z2845,Z2845⟩⟩,⟨⟨(R u78 Z504 78),Z4096,(R (R Z7603 u21 21) u85 85),(R u78 Z504 78)⟩,⟨(R u91 Z1424 91),Z5544,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),Z6498,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7148 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z739,Z4422,(R (R Z7743 u98 98) u104 104),Z739⟩,⟨(R u91 Z1597 91),(R Z5734 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6904 u21 21) u85 85),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3239,(R Z7267 u104 104),Z3239,Z3239⟩⟩,⟨⟨(R u84 Z924 84),(R Z4608 u56 56),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u44 Z1829 44),(R Z5865 u56 56),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2684,Z6977,Z2684,Z2684⟩,⟨Z3412,Z7405,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3780,Z7536,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u84 Z1240 84),Z5431,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6358,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2903,Z7083,Z2903,Z2903⟩⟩,⟨⟨(R u44 Z578 44),Z4224,(R (R Z7630 u21 21) u85 85),(R u44 Z578 44)⟩,⟨(R Z1499 u85 85),Z5591,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u78 Z2374 78),(R Z6562 u98 98),(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨(R u57 Z3112 57),(R Z7180 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z768,Z4470,(R Z7773 u104 104),Z768⟩,⟨Z1641,Z5760,Z1641,Z1641⟩,⟨Z2554,(R Z6922 u98 98),Z2554,Z2554⟩,⟨Z3268,Z7305,Z3268,Z3268⟩⟩,⟨⟨(R u84 (R u68 Z1027 68) 84),Z4656,(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨(R u101 Z1889 101),Z6058,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2732 101),(R Z7000 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3493,(R Z7424 u98 98),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3824,Z7565,(R u8 Z356 8)⟩,⟨Z1354,Z5464,Z1354,Z1354⟩,⟨(R u44 Z2224 44),(R (R (R Z6410 u21 21) u85 85) u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2937 121),(R (R Z7102 u21 21) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z650 78),Z4338,(R Z7662 u104 104),(R u78 Z650 78)⟩,⟨Z1533,Z5619,Z1533,Z1533⟩,⟨Z2421,(R Z6616 u104 104),Z2421,Z2421⟩,⟨Z3178,Z7212,Z3178,Z3178⟩⟩,⟨⟨(R Z800 u14 14),Z4520,(R Z7804 u104 104),(R Z800 u14 14)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5787,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2591 u98 98),Z6942,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3297,(R (R Z7330 u21 21) u85 85),Z3297,Z3297⟩⟩,⟨⟨Z1112,Z4700,Z1112,Z1112⟩,⟨(R u37 Z1907 37),Z6114,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2788,Z7024,Z2788,Z2788⟩,⟨Z3593,Z7455,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,(R (R Z7489 u21 21) u85 85),(R u65 Z29 65)⟩,⟨Z1158,Z4991,Z1158,Z1158⟩,⟨(R u37 Z1972 37),(R Z6196 u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2827 u56 56),Z7048,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z475,Z3886,(R (R Z7587 u21 21) u85 85),Z475⟩,⟨(R u91 Z1392 91),(R Z5505 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2249 44),Z6458,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u121 Z2976 121),(R Z7132 u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z715 78),Z4392,Z7700,(R u78 Z715 78)⟩,⟨(R u27 Z1564 27),(R Z5703 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u44 Z2447 44),Z6890,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3204,Z7242,Z3204,Z3204⟩⟩,⟨⟨Z903,Z4580,Z7842,Z903⟩,⟨Z1811,(R Z5832 u56 56),Z1811,Z1811⟩,⟨Z2650,(R (R (R Z6963 u21 21) u85 85) u104 104),Z2650,Z2650⟩,⟨Z3317,(R Z7376 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3743,Z7508,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1201,Z5247,Z1201,Z1201⟩,⟨(R u121 Z2102 121),(R (R Z6300 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2855,Z7070,Z2855,Z2855⟩⟩,⟨⟨(R u27 Z522 27),Z4112,(R (R (R Z7609 u21 21) u85 85) u104 104),(R u27 Z522 27)⟩,⟨(R u91 (R u84 Z1428 84) 91),(R Z5555 u56 56),(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨Z2332,Z6514,Z2332,Z2332⟩,⟨Z3052,Z7158,Z3052,Z3052⟩⟩,⟨⟨Z752,Z4432,(R (R Z7747 u98 98) u104 104),Z752⟩,⟨Z1620,(R Z5739 u56 56),Z1620,Z1620⟩,⟨(R (R Z2486 u104 104) u108 108),Z6908,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3247,(R Z7271 u104 104),Z3247,Z3247⟩⟩,⟨⟨(R u27 Z954 27),Z4621,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u68 Z1854 68),Z6029,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u84 Z2688 84),(R Z6982 u98 98),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3420,Z7409,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3787,(R Z7543 u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5439 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2168 u98 98),Z6368,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R Z2910 u104 104),(R Z7087 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u68 Z602 68),(R Z4240 u56 56),(R (R Z7644 u98 98) u104 104),(R u68 Z602 68)⟩,⟨Z1504,Z5600,Z1504,Z1504⟩,⟨Z2389,(R Z6572 u104 104),Z2389,Z2389⟩,⟨(R u121 Z3137 121),Z7190,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z773,Z4484,Z7783,Z773⟩,⟨Z1646,Z5767,Z1646,Z1646⟩,⟨Z2564,Z6928,Z2564,Z2564⟩,⟨Z3276,Z7314,Z3276,Z3276⟩⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),Z4664,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u101 Z1893 101),(R Z6070 u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2758,Z7005,Z2758,Z2758⟩,⟨Z3539,Z7430,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3858,(R (R Z7569 u21 21) u85 85),(R u8 Z363 8)⟩,⟨Z1358,(R Z5469 u56 56),Z1358,Z1358⟩,⟨(R u44 Z2228 44),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨(R u121 Z2942 121),(R (R Z7106 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4348,Z7673,(R u78 Z699 78)⟩,⟨Z1537,Z5636,Z1537,Z1537⟩,⟨Z2431,(R Z6628 u104 104),Z2431,Z2431⟩,⟨Z3184,(R (R (R Z7217 u21 21) u85 85) u98 98),Z3184,Z3184⟩⟩,⟨⟨Z809,Z4532,(R Z7808 u104 104),Z809⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5793,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2600,(R (R Z6946 u21 21) u85 85),Z2600,Z2600⟩,⟨Z3301,(R Z7335 u104 104),Z3301,Z3301⟩⟩,⟨⟨Z1133,(R Z4712 u56 56),Z1133,Z1133⟩,⟨(R u37 Z1911 37),Z6124,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2793,Z7028,Z2793,Z2793⟩,⟨Z3613,Z7459,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R Z7465 u104 104),(R u1 Z6 1)⟩,⟨Z1139,Z4722,Z1139,Z1139⟩,⟨(R u101 Z1939 101),(R Z6140 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2798,Z7033,Z2798,Z2798⟩⟩,⟨⟨Z406,Z3864,(R (R Z7575 u21 21) u85 85),Z406⟩,⟨(R u91 Z1380 91),(R Z5477 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2233 44),(R (R Z6434 u21 21) u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2947 57),Z7113,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z704 78),Z4364,Z7679,(R u78 Z704 78)⟩,⟨(R u78 Z1542 78),Z5655,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u44 Z2436 44),Z6672,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3193,(R (R Z7225 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨(R u78 Z819 78),Z4544,(R Z7813 u104 104),(R u78 Z819 78)⟩,⟨Z1736,Z5800,Z1736,Z1736⟩,⟨Z2626,(R Z6951 u104 104),Z2626,Z2626⟩,⟨Z3306,Z7341,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3668,(R (R Z7495 u21 21) u85 85),(R (R u65 Z34 65) u66 66)⟩,⟨Z1182,Z5026,Z1182,Z1182⟩,⟨(R u101 Z1997 101),Z6224,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2834,(R (R Z7055 u21 21) u85 85),Z2834,Z2834⟩⟩,⟨⟨(R Z485 u14 14),Z4064,(R (R (R Z7593 u21 21) u85 85) u98 98),(R Z485 u14 14)⟩,⟨(R u27 Z1398 27),Z5514,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2304 101),Z6472,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2981 121),(R Z7137 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z721 78),(R Z4406 u56 56),Z7721,(R u78 Z721 78)⟩,⟨(R u91 Z1584 91),Z5716,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u44 Z2452 44),Z6896,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3209,(R Z7253 u98 98),Z3209,Z3209⟩⟩,⟨⟨Z908,Z4593,Z908,Z908⟩,⟨Z1818,(R Z5848 u56 56),Z1818,Z1818⟩,⟨(R (R Z2673 u20 20) u56 56),(R (R Z6969 u21 21) u85 85),(R (R Z2673 u20 20) u56 56),(R (R Z2673 u20 20) u56 56)⟩,⟨Z3341,Z7397,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3750,(R (R Z7523 u98 98) u104 104),(R u65 Z129 65)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5281 u56 56),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u44 Z2118 44),(R Z6320 u104 104),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2889,Z7076,Z2889,Z2889⟩⟩,⟨⟨(R u91 Z550 91),Z4200,(R (R Z7620 u21 21) u85 85),(R u91 Z550 91)⟩,⟨Z1470,(R Z5573 u56 56),Z1470,Z1470⟩,⟨(R Z2354 u14 14),(R (R Z6538 u98 98) u104 104),(R Z2354 u14 14),(R Z2354 u14 14)⟩,⟨Z3100,Z7163,Z3100,Z3100⟩⟩,⟨⟨Z758,Z4448,(R Z7761 u98 98),Z758⟩,⟨Z1628,(R Z5748 u56 56),Z1628,Z1628⟩,⟨(R u121 Z2525 121),Z6914,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3259,Z7287,Z3259,Z3259⟩⟩,⟨⟨(R u91 Z973 91),(R Z4633 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1878 37),Z6044,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u84 Z2693 84),(R Z6992 u98 98),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3446,(R (R (R Z7415 u21 21) u85 85) u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3811,Z7554,(R u8 Z308 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5450 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2211,Z6388,Z2211,Z2211⟩,⟨(R u121 Z2930 121),Z7094,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z630,Z4316,(R Z7650 u98 98),Z630⟩,⟨Z1513,Z5606,Z1513,Z1513⟩,⟨Z2406,Z6590,Z2406,Z2406⟩,⟨(R u121 Z3150 121),Z7200,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z783,(R Z4500 u56 56),Z7789,Z783⟩,⟨Z1653,(R Z5775 u56 56),Z1653,Z1653⟩,⟨Z2574,Z6934,Z2574,Z2574⟩,⟨(R Z3290 u56 56),(R (R Z7321 u21 21) u85 85),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z1095,Z4673,Z1095,Z1095⟩,⟨(R u101 Z1898 101),Z6088,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2774 u56 56),(R Z7011 u104 104),(R Z2774 u56 56),(R Z2774 u56 56)⟩,⟨Z3566,Z7438,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,Z7475,(R u1 Z15 1)⟩,⟨(R Z1143 u85 85),Z4730,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1959 37),Z6168,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2802,(R (R Z7040 u21 21) u85 85),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z437 65),Z3875,(R (R Z7579 u21 21) u85 85),(R u65 Z437 65)⟩,⟨(R u91 Z1384 91),(R Z5490 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2238 44),(R (R Z6441 u21 21) u85 85),(R u44 Z2238 44),(R u44 Z2238 44)⟩,⟨(R u57 Z2951 57),(R Z7118 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z708 78),Z4376,(R Z7688 u98 98),(R u78 Z708 78)⟩,⟨(R u78 Z1546 78),Z5661,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u44 Z2440 44),Z6706,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3197,(R Z7230 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z833 1),Z4552,Z7834,(R u1 Z833 1)⟩,⟨Z1773,(R Z5811 u56 56),Z1773,Z1773⟩,⟨Z2641,Z6956,Z2641,Z2641⟩,⟨Z3310,(R Z7362 u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,(R (R Z7499 u21 21) u85 85),(R u1 Z43 1)⟩,⟨Z1194,Z5033,Z1194,Z1194⟩,⟨(R Z2009 u104 104),Z6250,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2840,Z7059,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z497 78),Z4088,(R (R (R Z7597 u21 21) u85 85) u104 104),(R u78 Z497 78)⟩,⟨(R u91 Z1421 91),Z5540,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),Z6482,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7144,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z726,Z4414,(R Z7738 u98 98),Z726⟩,⟨(R u91 Z1591 91),Z5722,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2465,Z6900,Z2465,Z2465⟩,⟨Z3233,Z7262,Z3233,Z3233⟩⟩,⟨⟨(R u84 Z913 84),Z4600,(R u84 Z913 84),(R u84 Z913 84)⟩,⟨(R u44 Z1823 44),Z5852,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2681,Z6973,Z2681,Z2681⟩,⟨Z3376,(R Z7401 u98 98),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z3756,(R Z7531 u104 104),(R u84 (R u68 Z187 68) 84)⟩,⟨(R u84 Z1234 84),(R Z5308 u56 56),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2135,(R (R Z6352 u21 21) u85 85),Z2135,Z2135⟩,⟨Z2896,Z7080,Z2896,Z2896⟩⟩,⟨⟨(R u91 Z558 91),Z4216,(R (R Z7624 u21 21) u85 85),(R u91 Z558 91)⟩,⟨(R Z1495 u85 85),(R Z5583 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2367,(R Z6554 u98 98),Z2367,Z2367⟩,⟨Z3105,Z7170,Z3105,Z3105⟩⟩,⟨⟨Z763,Z4460,(R Z7770 u104 104),Z763⟩,⟨Z1632,(R Z5757 u56 56),Z1632,Z1632⟩,⟨Z2541,Z6918,Z2541,Z2541⟩,⟨Z3264,Z7293,Z3264,Z3264⟩⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),Z4646,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R u37 Z1883 37),(R (R Z6052 u21 21) u85 85),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u37 Z2706 37),(R Z6997 u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3469,(R (R Z7420 u21 21) u85 85),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3817,Z7559,(R Z350 u72 72)⟩,⟨Z1331,Z5461,Z1331,Z1331⟩,⟨(R Z2220 u108 108),(R (R Z6402 u21 21) u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2934 121),(R (R Z7098 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z645 78),Z4328,Z7656,(R u78 Z645 78)⟩,⟨Z1528,(R Z5613 u56 56),Z1528,Z1528⟩,⟨Z2415,(R Z6610 u104 104),Z2415,Z2415⟩,⟨Z3172,(R Z7205 u98 98),Z3172,Z3172⟩⟩,⟨⟨(R u8 Z794 8),Z4508,Z7794,(R u8 Z794 8)⟩,⟨Z1657,(R Z5783 u56 56),Z1657,Z1657⟩,⟨(R Z2588 u98 98),(R Z6938 u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3294,(R (R Z7326 u21 21) u85 85),Z3294,Z3294⟩⟩,⟨⟨Z1109,Z4688,Z1109,Z1109⟩,⟨(R u101 Z1903 101),Z6100,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2778,(R Z7015 u104 104),Z2778,Z2778⟩,⟨Z3575,(R Z7450 u98 98),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,Z7482,(R u65 Z26 65)⟩,⟨Z1147,Z4960,Z1147,Z1147⟩,⟨(R u37 Z1969 37),Z6188,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2806,Z7044,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R (R Z7584 u21 21) u85 85),(R u65 Z450 65)⟩,⟨(R u91 Z1389 91),Z5496,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2242 44),Z6450,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2973 121),(R Z7128 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z712 78),Z4386,(R Z7696 u98 98),(R u78 Z712 78)⟩,⟨(R u27 Z1558 27),(R Z5689 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2444,Z6887,Z2444,Z2444⟩,⟨Z3201,Z7235,Z3201,Z3201⟩⟩,⟨⟨Z883,Z4568,Z7838,Z883⟩,⟨Z1787,Z5820,Z1787,Z1787⟩,⟨Z2646,(R (R Z6960 u21 21) u85 85),Z2646,Z2646⟩,⟨Z3314,(R Z7373 u104 104),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3727,(R Z7504 u104 104),(R u1 Z101 1)⟩,⟨(R Z1198 u85 85),Z5215,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u57 Z2067 57),Z6282,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2847,Z7067,Z2847,Z2847⟩⟩,⟨⟨(R Z509 u66 66),Z4100,(R (R (R Z7606 u21 21) u85 85) u104 104),(R Z509 u66 66)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5545,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u101 Z2322 101),Z6500,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7149 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z748,Z4424,(R (R Z7744 u98 98) u104 104),Z748⟩,⟨(R u91 Z1598 91),Z5735,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6905,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3240,(R Z7268 u104 104),Z3240,Z3240⟩⟩,⟨⟨Z927,Z4612,Z927,Z927⟩,⟨Z1830,(R Z5869 u56 56),Z1830,Z1830⟩,⟨Z2685,Z6978,Z2685,Z2685⟩,⟨Z3415,Z7406,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3783,(R Z7540 u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1242,Z5432,Z1242,Z1242⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6362 u98 98),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2907,Z7084,Z2907,Z2907⟩⟩,⟨⟨(R Z586 u4 4),Z4226,(R Z7633 u98 98),(R Z586 u4 4)⟩,⟨Z1500,(R Z5594 u56 56),Z1500,Z1500⟩,⟨Z2376,(R Z6564 u98 98),Z2376,Z2376⟩,⟨(R u57 Z3118 57),Z7182,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z770,Z4472,(R Z7774 u104 104),Z770⟩,⟨Z1642,Z5763,Z1642,Z1642⟩,⟨Z2557,Z6923,Z2557,Z2557⟩,⟨Z3270,Z7308,Z3270,Z3270⟩⟩,⟨⟨(R u84 Z1028 84),(R Z4658 u56 56),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u101 Z1890 101),(R Z6062 u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2734 101),(R Z7001 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3495,(R Z7426 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3830,Z7566,(R u8 Z357 8)⟩,⟨Z1355,Z5466,Z1355,Z1355⟩,⟨(R u44 Z2225 44),(R (R (R Z6412 u21 21) u85 85) u98 98),(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨(R u121 Z2939 121),(R (R Z7103 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z651 78),Z4340,(R Z7663 u104 104),(R u78 Z651 78)⟩,⟨(R u78 Z1534 78),(R Z5621 u56 56),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2427,(R Z6618 u104 104),Z2427,Z2427⟩,⟨Z3180,Z7214,Z3180,Z3180⟩⟩,⟨⟨(R u78 Z804 78),Z4524,(R Z7805 u104 104),(R u78 Z804 78)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5788,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2592 u98 98),Z6943,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3298,(R (R Z7331 u21 21) u85 85),Z3298,Z3298⟩⟩,⟨⟨Z1113,Z4704,Z1113,Z1113⟩,⟨(R u37 Z1908 37),(R (R Z6118 u21 21) u85 85),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2790,Z7025,Z2790,Z2790⟩,⟨Z3596,Z7456,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3661,(R (R Z7490 u21 21) u85 85),(R u65 Z30 65)⟩,⟨(R Z1170 u21 21),Z5010,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1973 37),(R Z6202 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2829 u56 56),Z7050,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z480 u14 14),Z3888,(R (R (R Z7588 u21 21) u85 85) u98 98),(R Z480 u14 14)⟩,⟨(R u91 Z1393 91),Z5506,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2276,Z6460,Z2276,Z2276⟩,⟨(R u121 Z2977 121),(R Z7133 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z716 78),Z4394,Z7702,(R u78 Z716 78)⟩,⟨(R u27 Z1565 27),Z5708,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u44 Z2448 44),(R Z6891 u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3205,Z7246,Z3205,Z3205⟩⟩,⟨⟨(R Z904 u20 20),Z4584,Z7846,(R Z904 u20 20)⟩,⟨Z1813,(R Z5834 u56 56),Z1813,Z1813⟩,⟨Z2655,(R (R Z6965 u21 21) u85 85),Z2655,Z2655⟩,⟨Z3326,Z7385,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3745,Z7509,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1203,Z5266,Z1203,Z1203⟩,⟨(R u121 Z2106 121),Z6304,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2856,Z7071,Z2856,Z2856⟩⟩,⟨⟨(R u91 Z541 91),Z4116,(R (R (R Z7610 u21 21) u85 85) u104 104),(R u91 Z541 91)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5557,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2341,Z6522,Z2341,Z2341⟩,⟨(R u44 Z3069 44),Z7159,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z753,Z4436,(R Z7754 u98 98),Z753⟩,⟨Z1621,Z5741,Z1621,Z1621⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6909 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3251,Z7280,Z3251,Z3251⟩⟩,⟨⟨(R u91 (R u84 Z964 84) 91),Z4622,(R u91 (R u84 Z964 84) 91),(R u91 (R u84 Z964 84) 91)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6030,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u84 Z2689 84),Z6983,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3437,(R (R Z7411 u21 21) u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z247,Z3794,(R Z7544 u104 104),Z247⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5441,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6370 u104 104),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R Z2911 u104 104),Z7089,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u68 Z605 68),Z4244,(R Z7646 u98 98),(R u68 Z605 68)⟩,⟨Z1505,Z5601,Z1505,Z1505⟩,⟨Z2392,Z6578,Z2392,Z2392⟩,⟨(R u121 Z3138 121),(R Z7192 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z774,Z4488,Z7784,Z774⟩,⟨Z1647,Z5768,Z1647,Z1647⟩,⟨Z2565,Z6929,Z2565,Z2565⟩,⟨Z3277,Z7316,Z3277,Z3277⟩⟩,⟨⟨(R u84 (R u68 Z1032 68) 84),Z4666,(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨(R u101 Z1894 101),(R Z6072 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2760,Z7006,Z2760,Z2760⟩,⟨Z3546,Z7431,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u8 Z367 8),Z3859,(R (R (R Z7570 u21 21) u85 85) u104 104),(R u8 Z367 8)⟩,⟨(R u27 Z1363 27),Z5471,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2229 44),(R (R Z6426 u21 21) u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2943 121),(R Z7108 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4352,Z7674,(R u78 Z700 78)⟩,⟨(R u78 Z1538 78),Z5641,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2432,Z6658,Z2432,Z2432⟩,⟨Z3186,(R (R (R Z7219 u21 21) u85 85) u104 104),Z3186,Z3186⟩⟩,⟨⟨Z810,Z4536,(R Z7809 u104 104),Z810⟩,⟨Z1726,Z5796,Z1726,Z1726⟩,⟨Z2616,Z6947,Z2616,Z2616⟩,⟨Z3302,Z7337,Z3302,Z3302⟩⟩,⟨⟨Z1134,(R Z4714 u56 56),Z1134,Z1134⟩,⟨(R u37 Z1912 37),Z6126,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2794,Z7029,Z2794,Z2794⟩,⟨Z3614,Z7460,Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37905 ok37905)
