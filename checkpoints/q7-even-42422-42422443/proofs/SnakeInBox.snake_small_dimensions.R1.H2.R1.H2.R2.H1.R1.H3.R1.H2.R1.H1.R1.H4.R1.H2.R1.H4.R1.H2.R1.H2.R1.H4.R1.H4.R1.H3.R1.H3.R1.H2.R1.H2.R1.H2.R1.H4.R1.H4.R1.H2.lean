import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s34433 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178761) (lf 8560226102284798001212) (lf 90117)) (node (lf 125906229436579) (lf 117653516222469) (lf 125906229436579) (lf 125906229436579)) (node (lf 1144019321196298414) (lf 9372026971011221946454) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1876195) (lf 5682272792713718054926) (lf 1876195) (lf 1876195))) (node (node (lf 1384601) (lf 3195205) (lf 1384601) (lf 1384601)) (node (lf 12685025445) (lf 1135039055815114757) (lf 12685025445) (lf 12685025445)) (node (lf 5973352521) (lf 1022431474555158548) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 1153018271562596372) (lf 614443) (lf 614443))) (node (node (lf 10403111059) (lf 3473789) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 9298140896832749518900) (lf 12148170915) (lf 12148170915)) (node (lf 62127843418129) (lf 1022420480646676518) (lf 62127843418129) (lf 62127843418129)) (node (lf 9445818464107210014928) (lf 6936696432321592819738) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10805797005) (lf 837769595174993974) (lf 10805797005) (lf 10805797005)) (node (lf 3825639449) (lf 8855419042361449857082) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571222) (lf 140752723771472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577798329) (lf 1153025969217847332) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1204359) (lf 3277077) (lf 8560289153779092930622) (lf 1204359)) (node (lf 100617059360931) (lf 131950321729620) (lf 100617059360931) (lf 100617059360931)) (node (lf 1441185969646010400) (lf 9372026979807314968678) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 9003074085041039229092) (lf 1153006176531857422) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1155085) (lf 3408215) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 9371765740242601426990) (lf 1433647) (lf 1433647)) (node (lf 6107521091) (lf 1022435872735952918) (lf 6107521091) (lf 6107521091)) (node (lf 1941613) (lf 1153035863748902932) (lf 1941613) (lf 1941613))) (node (node (lf 5838675991) (lf 138547525812229) (lf 5838675991) (lf 5838675991)) (node (lf 93091568025198314593337364) (lf 918834385179476022) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432081) (lf 1022435874480783408) (lf 14027432081) (lf 14027432081)) (node (lf 2007267) (lf 1153025968546758682) (lf 2007267) (lf 2007267))) (node (node (lf 2214813711) (lf 1144014369970962486) (lf 2214813711) (lf 2214813711)) (node (lf 94905178124557991190806554) (lf 1080976068271833164) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825607806998102042) (lf 1152999579327774732) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153056760108089528) (lf 7010591507102250238000) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 1220741) (lf 3227943) (lf 1153043564356943952) (lf 1220741)) (node (lf 7046766629) (lf 1144031962022789206) (lf 7046766629) (lf 7046766629)) (node (lf 46734412161093) (lf 1022435872064864268) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 7010609502809062080526) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 783705509597364358) (lf 3391845) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131404458746023) (lf 9298140893534214635566) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436448837) (lf 1022439171539320858) (lf 5436448837) (lf 5436448837)) (node (lf 1941709) (lf 7674566193072293806102) (lf 1941709) (lf 1941709))) (node (node (lf 3825410071) (lf 1026916381612605486) (lf 3825410071) (lf 3825410071)) (node (lf 9002839869819446395028) (lf 8855401025763917086774) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933445) (lf 1130512370738184252) (lf 5704933445) (lf 5704933445)) (node (lf 8389566549) (lf 8560081971703559094304) (lf 8389566549) (lf 8389566549))) (node (node (lf 6375530511) (lf 1080966174076698682) (lf 6375530511) (lf 6375530511)) (node (lf 12685107381) (lf 9371972922318135263308) (lf 12685107381) (lf 12685107381)) (node (lf 1826911) (lf 6936714439023520940044) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975676) (lf 1153029268558086192) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 598033) (lf 3277113) (lf 598033) (lf 598033)) (node (lf 3959775267) (lf 1144034161180262490) (lf 3959775267) (lf 3959775267)) (node (lf 98531217821732469624815622) (lf 1022431474152505358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145189) (lf 7010438369321756573716) (lf 16175145189) (lf 16175145189))) (node (node (lf 10805715085) (lf 3441009) (lf 10805715085) (lf 10805715085)) (node (lf 16174686383) (lf 9371783757939645825076) (lf 16174686383) (lf 16174686383)) (node (lf 14966988999) (lf 140752723378208) (lf 14966988999) (lf 14966988999)) (node (lf 17114718383) (lf 7231979443291280621590) (lf 17114718383) (lf 17114718383))) (node (node (lf 14563942553) (lf 98964972666932) (lf 14563942553) (lf 14563942553)) (node (lf 101717107859607) (lf 8043699252721969889338) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110882003) (lf 1022425980218163268) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986798647) (lf 7674728328156437577760) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476967587) (lf 981896877879017548) (lf 11476967587) (lf 11476967587)) (node (lf 516143) (lf 1144034160575987796) (lf 516143) (lf 516143)) (node (lf 14967054497) (lf 7231979437793722482700) (lf 14967054497) (lf 14967054497)) (node (lf 141304359002353) (lf 1153035866164822072) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 155659) (lf 3293449) (lf 1153043563014766652) (lf 155659)) (node (lf 15369412773) (lf 119855693643860) (lf 15369412773) (lf 15369412773)) (node (lf 1144019321196298414) (lf 9371972930014716657754) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1876069) (lf 7010438366023221690382) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3162439) (lf 1138699) (lf 1138699)) (node (lf 15906349233) (lf 1144046255204073477) (lf 15906349233) (lf 15906349233)) (node (lf 14027399367) (lf 140752723279892) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 7969840197942238478356) (lf 1941707) (lf 1941707))) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 8855473082258443518004) (lf 12282388627) (lf 12282388627)) (node (lf 1513271052884082704) (lf 1022425978204897318) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 9445818464106941382832) (lf 8560009910810986151962) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12684845197) (lf 100064484294710) (lf 12684845197) (lf 12684845197)) (node (lf 12416639157) (lf 9298185936127558189114) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 140752723837016) (lf 1777753) (lf 1777753)) (node (lf 17248985273) (lf 8560081975002093977638) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1335435) (lf 3211543) (lf 8560181070686570725444) (lf 1335435)) (node (lf 6715398561535624495238) (lf 138547525812308) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1597507) (lf 1022395190134030348) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 7010483402019495477262) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1207006482650996740) (lf 3227993) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 61026184060967) (lf 9297996778346138517550) (lf 61026184060967) (lf 61026184060967)) (node (lf 14698520779) (lf 1022405086678351898) (lf 14698520779) (lf 14698520779)) (node (lf 8389501029) (lf 5903651740395191353366) (lf 8389501029) (lf 8389501029))) (node (node (lf 84023517546404981246148614) (lf 810743599498428462) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973740197) (lf 8486421108292781178934) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 140754334122032) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 8560289133987883630618) (lf 2023651) (lf 2023651))) (node (node (lf 4228128791) (lf 102260219002885) (lf 4228128791) (lf 4228128791)) (node (lf 9224227824150620029098) (lf 8412679180088710447180) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126021967331868874) (lf 7674512144379207122956) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1040507) (lf 1153022671488221232) (lf 1040507) (lf 1040507)))) (node (node (node (lf 188423) (lf 3440943) (lf 188423) (lf 188423)) (node (lf 11342766245) (lf 1035947767908483077) (lf 11342766245) (lf 11342766245)) (node (lf 97926681115943860034904068) (lf 140754333827084) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129454243913) (lf 1153025967741452302) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3288473615) (lf 3359079) (lf 3288473615) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 9298194936729743179822) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827885064449117683724) (lf 1022408385615937568) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584210991) (lf 1153009475603660822) (lf 7584210991) (lf 7584210991))) (node (node (lf 5972893717) (lf 1135002771930857477) (lf 5972893717) (lf 5972893717)) (node (lf 31339772698647) (lf 9371927874227233570870) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973385237) (lf 1130531062436134972) (lf 5973385237) (lf 5973385237)) (node (lf 7852433461) (lf 8191183119025716002848) (lf 7852433461) (lf 7852433461))) (node (node (lf 10551960982613844508686) (lf 1144016568389681157) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1548469) (lf 9372026965513663807564) (lf 1548469) (lf 1548469)) (node (lf 8523604055) (lf 7010555458514021908492) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902529118) (lf 1153043562209460272) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1106053) (lf 3440955) (lf 1106053) (lf 1106053)) (node (lf 1532075) (lf 1135032458745249797) (lf 1532075) (lf 1532075)) (node (lf 14430036163) (lf 140752723230734) (lf 14430036163) (lf 14430036163)) (node (lf 16175145129) (lf 6493974571253223391252) (lf 16175145129) (lf 16175145129))) (node (node (lf 14027071633) (lf 3359091) (lf 14027071633) (lf 14027071633)) (node (lf 16174686353) (lf 8486421107193269551156) (lf 16174686353) (lf 16174686353)) (node (lf 16040730767) (lf 1022418281489170468) (lf 16040730767) (lf 16040730767)) (node (lf 13577312605488510992464) (lf 8560145016600784257046) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3959644179) (lf 981883683739484212) (lf 3959644179) (lf 3959644179)) (node (lf 105015642742935) (lf 9298077849736501100602) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653084887) (lf 1044959921273897028) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023639) (lf 8560181050895361425440) (lf 2023639) (lf 2023639))) (node (node (lf 8338730055520019054755) (lf 1026932874152804428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228341815) (lf 1135033558256894036) (lf 4228341815) (lf 4228341815)) (node (lf 17248755921) (lf 8560145011103226118156) (lf 17248755921) (lf 17248755921)) (node (lf 17249050865) (lf 7969849227131725791292) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 548883) (lf 3260685) (lf 8191237178713918963774) (lf 548883)) (node (lf 56628540203047) (lf 125353251864660) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228325409) (lf 9298239996915272777818) (lf 4228325409) (lf 4228325409)) (node (lf 107598678076773038304280612) (lf 8191029986742780477454) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9597722763) (lf 3342663) (lf 9597722763) (lf 9597722763)) (node (lf 15906152589) (lf 1144052852743716988) (lf 15906152589) (lf 15906152589)) (node (lf 14564270277) (lf 1022407285433204758) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 8191210134026410508308) (lf 1958091) (lf 1958091))) (node (node (lf 10182836929063844724740) (lf 3539327) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482805) (lf 9372026952319524274228) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 140752723427366) (lf 16174948557) (lf 16174948557)) (node (lf 974947) (lf 1153018271965249562) (lf 974947) (lf 974947))) (node (node (lf 12684796045) (lf 1080963975053443126) (lf 12684796045) (lf 12684796045)) (node (lf 12416622745) (lf 9371981919621785370682) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 140754334498910) (lf 14564384969) (lf 14564384969)) (node (lf 17248887001) (lf 8560118003799113007142) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1597603) (lf 3522847) (lf 1153035866970128452) (lf 1597603)) (node (lf 8486322024707295297670) (lf 139647037456468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161584323) (lf 1022405085738827788) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 8191075022739054264334) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187981) (lf 3391835) (lf 1187981) (lf 1187981)) (node (lf 105015240155307) (lf 8043699246124900122670) (lf 105015240155307) (lf 105015240155307)) (node (lf 1663115) (lf 1130494776270176282) (lf 1663115) (lf 1663115)) (node (lf 16980517101) (lf 7674539171474529533974) (lf 16980517101) (lf 16980517101))) (node (node (lf 819738705199775878) (lf 837765197262700590) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103916265447573) (lf 963870381587464246) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839151171) (lf 1022439173552586808) (lf 5839151171) (lf 5839151171)) (node (lf 2056403) (lf 7674584212968361459744) (lf 2056403) (lf 2056403))) (node (node (lf 6375858209) (lf 981886979388424197) (lf 6375858209) (lf 6375858209)) (node (lf 9224227823600260169882) (lf 9371909871923351961676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 1153003977374351372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089211) (lf 1153024870511509552) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1237127) (lf 3375413) (lf 1237127) (lf 1237127)) (node (lf 11879653541) (lf 1080983766396960858) (lf 11879653541) (lf 11879653541)) (node (lf 918844288368394372) (lf 1022405085873045518) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13282128667113555558440) (lf 1153035863346249742) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5435957261) (lf 3211625) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 8855256909476329340980) (lf 1450033) (lf 1450033)) (node (lf 936861435992506508) (lf 1022421579755667488) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175194343) (lf 7969822184643240591382) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268893333) (lf 1144009971924451374) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123407855638) (lf 8855473083357955145782) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1022425979815510078) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 8191201133424225517600) (lf 16980549861) (lf 16980549861))) (node (node (lf 270361) (lf 112159112200268) (lf 270361) (lf 270361)) (node (lf 1564735) (lf 1035945568885194836) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 6936804511016068513804) (lf 1827031) (lf 1827031)) (node (lf 115457101795695841518534718) (lf 8560136028093227171896) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1646727) (lf 3244349) (lf 1646727) (lf 1646727)) (node (lf 12550758563) (lf 1144039658738401380) (lf 12550758563) (lf 12550758563)) (node (lf 1646665) (lf 1022407285298987028) (lf 1646665) (lf 1646665)) (node (lf 1007725) (lf 6936714443421567451156) (lf 1007725) (lf 1007725))) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 981883680853753908) (lf 3959857203) (lf 3959857203)) (node (lf 16040845455) (lf 1022424878559035428) (lf 16040845455) (lf 16040845455)) (node (lf 13577312604388730732592) (lf 1153029266813255702) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14698111123) (lf 1035926877187244037) (lf 14698111123) (lf 14698111123)) (node (lf 9076653869361651925142) (lf 1026922976333430842) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 1022435875957178438) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783927) (lf 8191327234213792120864) (lf 17114783927) (lf 17114783927))) (node (node (lf 10773348921001831055364) (lf 1080976069681348684) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 69823216672815) (lf 1144052852273938516) (lf 69823216672815) (lf 69823216672815)) (node (lf 140752388292816) (lf 8191291194421656813580) (lf 140752388292816) (lf 140752388292816)) (node (lf 3195139) (lf 7969876248729490063420) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 8191291221909447508030) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 126452763508820) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4094042145) (lf 9371981942711529554020) (lf 4094042145) (lf 4094042145)) (node (lf 130307766132901) (lf 7010456380421731205134) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 13624270987) (lf 3244369) (lf 13624270987) (lf 13624270987)) (node (lf 1062946280492531852) (lf 6863008546213539004462) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 15638143177) (lf 1022421579084578838) (lf 15638143177) (lf 15638143177)) (node (lf 2056395) (lf 7969876226739257507860) (lf 2056395) (lf 2056395))) (node (node (lf 12147925139) (lf 112159246352389) (lf 12147925139) (lf 12147925139)) (node (lf 33538930286613) (lf 8043618185729653817398) (lf 33538930286613) (lf 33538930286613)) (node (lf 1712273) (lf 1022421580829409328) (lf 1712273) (lf 1712273)) (node (lf 679987) (lf 7674701303260138422298) (lf 679987) (lf 679987))) (node (node (lf 103364831690892) (lf 1135007170716205110) (lf 103364831690892) (lf 103364831690892)) (node (lf 32439015923739) (lf 963882476215369804) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777865) (lf 6493893502061884063756) (lf 1777865) (lf 1777865)) (node (lf 1153056760913527000) (lf 8191210143922015158310) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 172037) (lf 3260709) (lf 7969930297422576746566) (lf 172037)) (node (lf 3825541159) (lf 1135024762163740677) (lf 3825541159) (lf 3825541159)) (node (lf 8338874188302428700867) (lf 1022421578413490188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 1153012773601722382) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3154255887) (lf 3342685) (lf 3154255887) (lf 3154255887)) (node (lf 105015240155279) (lf 1080959575597416494) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535388921925) (lf 1130507970409906202) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676941) (lf 6789122477532624715798) (lf 15906676941) (lf 15906676941))) (node (node (lf 963870385950048390) (lf 95666437783598) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103915996881045) (lf 1080963973643927606) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 855787289937690684) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 7969741125347505913888) (lf 1728691) (lf 1728691))) (node (node (lf 4228079631) (lf 1026922978682372154) (lf 4228079631) (lf 4228079631)) (node (lf 68723570860085) (lf 9298140910026889052236) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389304397) (lf 7231844329804901122060) (lf 8389304397) (lf 8389304397)) (node (lf 8389500989) (lf 8191210149419573297200) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 204807) (lf 3408183) (lf 204807) (lf 204807)) (node (lf 15637815465) (lf 1135026961925505114) (lf 15637815465) (lf 15637815465)) (node (lf 1026932878649892996) (lf 1022420479036063758) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638257893) (lf 1153043559927758862) (lf 15638257893) (lf 15638257893))) (node (node (lf 9731956877) (lf 3457387) (lf 9731956877) (lf 9731956877)) (node (lf 7583703057) (lf 837768492375031860) (lf 7583703057) (lf 7583703057)) (node (lf 1062963875027648652) (lf 1022431475360464928) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114718439) (lf 7674692293861860409366) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805780629) (lf 918833285130780677) (lf 10805780629) (lf 10805780629)) (node (lf 101717107957911) (lf 9372026953419035902006) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641372183) (lf 1022439173955239998) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800679) (lf 7674701306558673305632) (lf 8523800679) (lf 8523800679))) (node (node (lf 1335331) (lf 963882479369502796) (lf 1335331) (lf 1335331)) (node (lf 8523341883) (lf 1026940568519524436) (lf 8523341883) (lf 8523341883)) (node (lf 17114587355) (lf 7674692288364302270476) (lf 17114587355) (lf 17114587355)) (node (lf 9445881521099734106334) (lf 1153025970560024632) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1646725) (lf 3440961) (lf 1646725) (lf 1646725)) (node (lf 11879669901) (lf 1135033558995271782) (lf 11879669901) (lf 11879669901)) (node (lf 7047028807) (lf 1022420479438716948) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 7231916391796985692180) (lf 909387) (lf 909387))) (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (node (lf 3959840803) (lf 1144013269855010868) (lf 3959840803) (lf 3959840803)) (node (lf 1071978771065159822) (lf 1044959919126413348) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 141303419314385) (lf 8560289131788860375062) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 120409073868947) (lf 1135006071204577332) (lf 120409073868947) (lf 120409073868947)) (node (lf 3825655861) (lf 1144016568389894202) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068439) (lf 140754334302278) (lf 135804653068439) (lf 135804653068439)) (node (lf 17249001705) (lf 1153043561135718432) (lf 17249001705) (lf 17249001705))) (node (node (lf 11342749859) (lf 1135019265344110668) (lf 11342749859) (lf 11342749859)) (node (lf 140200551866551) (lf 8486529212276024311894) (lf 140200551866551) (lf 140200551866551)) (node (lf 1153043564894748832) (lf 5903624714399380570126) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3416479) (lf 8191246184813662093372) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90119) (lf 3211529) (lf 1153035866433257532) (lf 90119)) (node (lf 12148088997) (lf 117656670355540) (lf 12148088997) (lf 12148088997)) (node (lf 139650796044470) (lf 9372081014206750490710) (lf 139650796044470) (lf 139650796044470)) (node (lf 1892579) (lf 5903633721598635327502) (lf 1892579) (lf 1892579))) (node (node (lf 1646745) (lf 3227973) (lf 1646745) (lf 1646745)) (node (lf 11879620749) (lf 1135039056419192944) (lf 11879620749) (lf 11879620749)) (node (lf 7047094345) (lf 1022435872601735188) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 8560117993903508357140) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 9371927873127721943092) (lf 12148170899) (lf 12148170899)) (node (lf 1513271052884082760) (lf 1130506871703568422) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 9445818464107210014896) (lf 7010483408616565243930) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12684894363) (lf 837769595309211702) (lf 12684894363) (lf 12684894363)) (node (lf 11511025036863824265240) (lf 9298140900131284402234) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076770979996205891734) (lf 140754334384208) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577667257) (lf 1153029267752779812) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1335431) (lf 3293461) (lf 1153043563148984382) (lf 1335431)) (node (lf 127005338427555) (lf 131950455947348) (lf 127005338427555) (lf 127005338427555)) (node (lf 1441185969645944864) (lf 9372081023002843512934) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9003056068993060733092) (lf 6493974567954688507918) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1206973497100812292) (lf 3424599) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 26941189349415) (lf 7527109347266800336942) (lf 26941189349415) (lf 26941189349415)) (node (lf 6107521035) (lf 1022439171270885398) (lf 6107521035) (lf 6107521035)) (node (lf 7584194661) (lf 8560262109091584475156) (lf 7584194661) (lf 7584194661))) (node (node (lf 3691175955) (lf 138547391594503) (lf 3691175955) (lf 3691175955)) (node (lf 93091568025196665124454420) (lf 7896125297933001785398) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16174948553) (lf 1022439173015715888) (lf 16174948553) (lf 16174948553)) (node (lf 2007251) (lf 8191291202118238208026) (lf 2007251) (lf 2007251))) (node (node (lf 4228128795) (lf 918836583665713157) (lf 4228128795) (lf 4228128795)) (node (lf 105016045559987) (lf 1135019264605585484) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610245066907) (lf 5903624713299868942348) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153055660596461752) (lf 7674674293757002055728) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 1351813) (lf 3309863) (lf 1153043564893814872) (lf 1351813)) (node (lf 3825606697) (lf 1144031962157006934) (lf 3825606697) (lf 3825606697)) (node (lf 55531042086981) (lf 1022439170599796748) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 8191201123528620867598) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 3424613) (lf 1187857) (lf 1187857)) (node (lf 131404458745999) (lf 9371927869829187059758) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535388872717) (lf 1044959918455324698) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 7969714098252183502870) (lf 1957999) (lf 1957999))) (node (node (lf 5972893719) (lf 1035923578652311557) (lf 5972893719) (lf 5972893719)) (node (lf 9002857884217955877012) (lf 9298122883533751631926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933397) (lf 1022431477239513148) (lf 5704933397) (lf 5704933397)) (node (lf 8389566517) (lf 1153018272367902752) (lf 8389566517) (lf 8389566517))) (node (node (lf 6375858199) (lf 1135009369000722437) (lf 6375858199) (lf 6375858199)) (node (lf 1548475) (lf 9298194953222417596492) (lf 1548475) (lf 1548475)) (node (lf 69825364451415) (lf 1153011673955860492) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153060609606910140) (lf 1153030368069730352) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 598041) (lf 3309881) (lf 598041) (lf 598041)) (node (lf 3959775243) (lf 1035953265466703877) (lf 3959775243) (lf 3959775243)) (node (lf 12027736550504451858438) (lf 1022435872199081998) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638241481) (lf 8191029990041315360788) (lf 15638241481) (lf 15638241481))) (node (node (lf 11879456909) (lf 3457393) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849705) (lf 918833285667848244) (lf 132503030849705) (lf 132503030849705)) (node (lf 16040730823) (lf 140754333990944) (lf 16040730823) (lf 16040730823)) (node (lf 1958063) (lf 7674701301061115166742) (lf 1958063) (lf 1958063))) (node (node (lf 14564139161) (lf 98961684070407) (lf 14564139161) (lf 14564139161)) (node (lf 135802102669463) (lf 8412634134196832010298) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 1022431477776384068) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 8191237162221244547104) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013838499) (lf 981896874993221639) (lf 12013838499) (lf 12013838499)) (node (lf 8523341871) (lf 1080989262411497556) (lf 8523341871) (lf 8523341871)) (node (lf 17248805073) (lf 7674701295563557027852) (lf 17248805073) (lf 17248805073)) (node (lf 17249067249) (lf 1153043562746331192) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 286731) (lf 3326217) (lf 1153049060572987452) (lf 286731)) (node (lf 8412526037914533249156) (lf 119852807913479) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228358193) (lf 8855473103149164445786) (lf 4228358193) (lf 4228358193)) (node (lf 57731139018789) (lf 7231799294908138962958) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1006739467) (lf 3211591) (lf 1006739467) (lf 1006739467)) (node (lf 15906250893) (lf 1144046255673950320) (lf 15906250893) (lf 15906250893)) (node (lf 14564270279) (lf 140754333892628) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 1153024868632461332) (lf 1941675) (lf 1941675))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 9298194940028278063156) (lf 12550824099) (lf 12550824099)) (node (lf 1513271052884049936) (lf 1022431475763118118) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 9445818463007429755056) (lf 1153009475872096282) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10805747853) (lf 981884783251111990) (lf 10805747853) (lf 10805747853)) (node (lf 12416639145) (lf 9371972912422530613306) (lf 12416639145) (lf 12416639145)) (node (lf 12691760790363645214744) (lf 140754334449752) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16443580633) (lf 1153018272770555942) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1597579) (lf 3277079) (lf 7969930296323065118788) (lf 1597579)) (node (lf 8486285992611741450374) (lf 139646433132549) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4765294659) (lf 1022398488668962828) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 7231844330904412749838) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9731940491) (lf 3277145) (lf 9731940491) (lf 9731940491)) (node (lf 34637770711055) (lf 9371783754641110941742) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980235) (lf 1022407285701640218) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 6936669408524805292054) (lf 7315693645) (lf 7315693645))) (node (node (lf 100615582834835) (lf 819750798618968110) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973740181) (lf 8855355989767643299894) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107603027) (lf 1022420481854636088) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 1153043560733065242) (lf 2023635) (lf 2023635))) (node (node (lf 6375612439) (lf 102263507550266) (lf 6375612439) (lf 6375612439)) (node (lf 9224227824150620029082) (lf 8486466156383682871372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126021967331868826) (lf 6936651388628737638412) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1007707) (lf 7674692308155511570480) (lf 1007707) (lf 1007707)))) (node (node (node (lf 319495) (lf 3457327) (lf 319495) (lf 319495)) (node (lf 11879653543) (lf 1035947769988956250) (lf 11879653543) (lf 11879653543)) (node (lf 112713432342723) (lf 1022398488803180558) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129454243881) (lf 8191237152325639897102) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5435957263) (lf 3408231) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 9298239972726016966702) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323589) (lf 1022413883174158368) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735143) (lf 7305658333195195957270) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825475609) (lf 1135002772535476270) (lf 3825475609) (lf 3825475609)) (node (lf 34638307581975) (lf 8855464076158700388406) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 140752723607612) (lf 48933972254741) (lf 48933972254741)) (node (lf 2072821) (lf 8560118000500578123808) (lf 2072821) (lf 2072821))) (node (node (lf 10551960982613844475918) (lf 1144016568860000314) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 16980091061) (lf 9372081008709192351820) (lf 16980091061) (lf 16980091061)) (node (lf 14967070935) (lf 7231916387398939181068) (lf 14967070935) (lf 14967070935)) (node (lf 14093884496544902529086) (lf 1153049059767681072) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1187975) (lf 3473723) (lf 1187975) (lf 1187975)) (node (lf 1400971) (lf 1135032459349426276) (lf 1400971) (lf 1400971)) (node (lf 15503777987) (lf 140754333843470) (lf 15503777987) (lf 15503777987)) (node (lf 8855486620552901755048) (lf 7231844334202947633172) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14027202705) (lf 3391859) (lf 14027202705) (lf 14027202705)) (node (lf 1080961229026295952) (lf 9298077846437966217268) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 13624729743) (lf 1022420480512458788) (lf 13624729743) (lf 13624729743)) (node (lf 13577312605488510992432) (lf 1153025968278323222) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6107389979) (lf 981883683873701940) (lf 6107389979) (lf 6107389979)) (node (lf 135802505322647) (lf 9371864826031473524794) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610110881943) (lf 140752723673156) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023607) (lf 1153030366995988512) (lf 2023607) (lf 2023607))) (node (node (lf 1351717) (lf 1035940071326973957) (lf 1351717) (lf 1351717)) (node (lf 69823216705591) (lf 1144040757645852756) (lf 69823216705591) (lf 69823216705591)) (node (lf 14564335777) (lf 1153025967607234572) (lf 14564335777) (lf 14564335777)) (node (lf 2105597) (lf 8191210156016643063868) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 548899) (lf 3293453) (lf 1153029269497610302) (lf 548899)) (node (lf 88858040197222780681601030) (lf 125351037140999) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228259873) (lf 9372026973210245202010) (lf 4228259873) (lf 4228259873)) (node (lf 107598678058756990325784612) (lf 8559964868217642598414) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10403029131) (lf 3457357) (lf 10403029131) (lf 10403029131)) (node (lf 15906349197) (lf 1144052852877934716) (lf 15906349197) (lf 15906349197)) (node (lf 15638012101) (lf 1022408384944848918) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 8560145015501272629268) (lf 1958059) (lf 1958059))) (node (node (lf 10182981044251920580612) (lf 98965106622469) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33538661834773) (lf 9372080995515052818484) (lf 33538661834773) (lf 33538661834773)) (node (lf 1712329) (lf 140754334040102) (lf 1712329) (lf 1712329)) (node (lf 974931) (lf 8191201130125690634266) (lf 974931) (lf 974931))) (node (node (lf 846764701211852940) (lf 1080963975187660854) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 833265998702641304) (lf 9298239979323086733370) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1777879) (lf 140753059471464) (lf 1777879) (lf 1777879)) (node (lf 17248886969) (lf 1153022670817132582) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 8560262135479863541828) (lf 7158066364012550996100)) (node (lf 1384489) (lf 981902375437156438) (lf 1384489) (lf 1384489)) (node (lf 13624729795) (lf 1022407284762116108) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 8560009904213916385294) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13758505101) (lf 3490139) (lf 13758505101) (lf 13758505101)) (node (lf 105015240155303) (lf 9298077843139431333934) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698504387) (lf 1022413882771505178) (lf 14698504387) (lf 14698504387)) (node (lf 16175177933) (lf 8191048005539336503318) (lf 16175177933) (lf 16175177933))) (node (node (lf 963853893275631750) (lf 918829990421299246) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716973625493) (lf 981884780365381686) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586627) (lf 1044959920468590648) (lf 6107586627) (lf 6107586627)) (node (lf 2056371) (lf 1153011675298037792) (lf 2056371) (lf 2056371))) (node (node (lf 1812127759) (lf 981886982274367546) (lf 1812127759) (lf 1812127759)) (node (lf 1548349) (lf 8412697194487219961932) (lf 1548349) (lf 1548349)) (node (lf 6107603021) (lf 6493974566855176880140) (lf 6107603021) (lf 6107603021)) (node (lf 2056411) (lf 7231979457584931782704) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1368199) (lf 3391797) (lf 1368199) (lf 1368199)) (node (lf 12416524453) (lf 1135026961187028997) (lf 12416524453) (lf 12416524453)) (node (lf 8412634141899923931268) (lf 1022407284896333838) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960348811304) (lf 8191327224318187470862) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 3288604689) (lf 3228009) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688745) (lf 9297978767246163886132) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707800064226900869260) (lf 1022424878290599968) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114734831) (lf 8191183113528157863958) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805780631) (lf 837768490630152197) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730988573316399126) (lf 9298194941127789690934) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232775721031) (lf 1022431477373730878) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549813) (lf 8560136014899087638560) (lf 16980549813) (lf 16980549813))) (node (node (lf 270353) (lf 112155823800327) (lf 270353) (lf 270353)) (node (lf 4228341815) (lf 1080981565829988436) (lf 4228341815) (lf 4228341815)) (node (lf 17114587351) (lf 7231952416195958210572) (lf 17114587351) (lf 17114587351)) (node (lf 141304358887615) (lf 1153024871048380472) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1187973) (lf 3350935) (lf 1187973) (lf 1187973)) (node (lf 12550758539) (lf 1080990361923141637) (lf 12550758539) (lf 12550758539)) (node (lf 4899528773) (lf 1022408384810631188) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 7010501419716539875348) (lf 893003) (lf 893003))) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 1026919677798547508) (lf 3959873587) (lf 3959873587)) (node (lf 1071978771065159878) (lf 1022425978070679588) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132507192074417) (lf 1153035863883120662) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12550627467) (lf 1035926879402246196) (lf 12550627467) (lf 12550627467)) (node (lf 9076626847213796245654) (lf 1035930175722389562) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631447) (lf 1022439174492110918) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577781975) (lf 8560262115688654241824) (lf 16577781975) (lf 16577781975))) (node (node (lf 88255274414891845003001860) (lf 1135019264605519877) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341879) (lf 8855419057754612645974) (lf 8523341879) (lf 8523341879)) (node (lf 122060287901856) (lf 1153035863212032012) (lf 122060287901856) (lf 122060287901856)) (node (lf 3227907) (lf 8560172059089269456956) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 1153035866567475262) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 126450682986503) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 3825606689) (lf 9372026978707803340900) (lf 3825606689) (lf 3825606689)) (node (lf 134705812644005) (lf 7231817309306648477710) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11476885643) (lf 3260753) (lf 11476885643) (lf 11476885643)) (node (lf 1062952877965000844) (lf 7527091332868290822190) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8560262142083443769540) (lf 1022424877619511318) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056363) (lf 8560172037099036901396) (lf 2056363) (lf 2056363))) (node (node (lf 12147957909) (lf 9060384773) (lf 12147957909) (lf 12147957909)) (node (lf 31339638464533) (lf 8855274924974350483510) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948497) (lf 1022424879364341808) (lf 16174948497) (lf 16174948497)) (node (lf 111830139851395718072385586) (lf 7969849208440028119066) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103364428988556) (lf 1144014369366392837) (lf 103364428988556) (lf 103364428988556)) (node (lf 94905178124558541550665770) (lf 981896874993287244) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777817) (lf 7010402336126691033100) (lf 1777817) (lf 1777817)) (node (lf 1153056760913526968) (lf 1153025969352065062) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 303109) (lf 3309861) (lf 8560226107782356140102) (lf 303109)) (node (lf 7046766631) (lf 1135024762768031830) (lf 7046766631) (lf 7046766631)) (node (lf 1613893) (lf 1022424876948422668) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 1153018271159943182) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9961448974183116652550) (lf 3318163) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131404458762415) (lf 1135002771931168814) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535388921869) (lf 1022424877887946778) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941733) (lf 6936696430122569564182) (lf 1941733) (lf 1941733))) (node (node (lf 1253401) (lf 963865986829303854) (lf 1253401) (lf 1253401)) (node (lf 6936804533563976614036) (lf 1135007169977679926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569923) (lf 1022421581634715708) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 6789194540624220913696) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6375563279) (lf 1035930177802911802) (lf 6375563279) (lf 6375563279)) (node (lf 8389107765) (lf 9371927886321861476428) (lf 8389107765) (lf 8389107765)) (node (lf 191321063718988) (lf 7674566187574735667212) (lf 191321063718988) (lf 191321063718988)) (node (lf 14020088513050675347516) (lf 1153025970023153712) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 598023) (lf 3424567) (lf 598023) (lf 598023)) (node (lf 15637881001) (lf 1144034160575987717) (lf 15637881001) (lf 15637881001)) (node (lf 1630279) (lf 1022421578547707918) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 1153049057485979662) (lf 16175145191) (lf 16175145191))) (node (node (lf 10805715087) (lf 3285391) (lf 10805715087) (lf 10805715087)) (node (lf 11216124826914795094032) (lf 8412553066105004310580) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14027415751) (lf 1022435873407041568) (lf 14027415751) (lf 14027415751)) (node (lf 1958119) (lf 7969840199041750106134) (lf 1958119) (lf 1958119))) (node (node (lf 12416393365) (lf 918833288956182580) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091751) (lf 9372080996614564446262) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 1044959920871243838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800663) (lf 8191210140623480274976) (lf 8523800663) (lf 8523800663))) (node (node (lf 2617548835) (lf 963882476215304199) (lf 2617548835) (lf 2617548835)) (node (lf 4228309039) (lf 1035947767908483156) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 7969840193544191967244) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106302) (lf 7674728341350577111096) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1253521) (lf 3473729) (lf 1253521) (lf 1253521)) (node (lf 12684976293) (lf 1144040757645852677) (lf 12684976293) (lf 12684976293)) (node (lf 5436416069) (lf 1022421578950361108) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 7674638249566820237332) (lf 909355) (lf 909355))) (node (node (lf 10403094675) (lf 3391869) (lf 10403094675) (lf 10403094675)) (node (lf 3959840787) (lf 8043744285419708792884) (lf 3959840787) (lf 3959840787)) (node (lf 1071978771065127054) (lf 140752723410980) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 141303419314353) (lf 1153043560464629782) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 120409073868939) (lf 1144013269854748677) (lf 120409073868939) (lf 120409073868939)) (node (lf 3825655849) (lf 8486466146488078221370) (lf 3825655849) (lf 3825655849)) (node (lf 135804116066455) (lf 1022435876628267088) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001689) (lf 7010510435711887654948) (lf 17249001689) (lf 17249001689))) (node (node (lf 99517145063587) (lf 1144026463994478597) (lf 99517145063587) (lf 99517145063587)) (node (lf 140200551866543) (lf 9298194958719975735382) (lf 140200551866543) (lf 140200551866543)) (node (lf 140751985574048) (lf 7010429358823966933006) (lf 140751985574048) (lf 140751985574048)) (node (lf 3514795) (lf 1153030368875036732) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155655) (lf 3227913) (lf 8191327249606954909756) (lf 155655)) (node (lf 15369314469) (lf 117656804573268) (lf 15369314469) (lf 15369314469)) (node (lf 139650796044462) (lf 8855464095949909688410) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859779) (lf 6789077437138304417806) (lf 1859779) (lf 1859779))) (node (node (lf 1646761) (lf 3260741) (lf 1646761) (lf 1646761)) (node (lf 15906250917) (lf 1135039055815114759) (lf 15906250917) (lf 15906250917)) (node (lf 7047159881) (lf 1022439171136667668) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 7010609506107596963860) (lf 1958125) (lf 1958125))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 8486529193584326639668) (lf 12550856883) (lf 12550856883)) (node (lf 1513254010118275088) (lf 1022421580158320678) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8892402629997261095088) (lf 7674566195271317061658) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403094669) (lf 918834388467810358) (lf 10403094669) (lf 10403094669)) (node (lf 101717107974313) (lf 9371927876426256826426) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061472918) (lf 1022439175700070488) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248985321) (lf 8191291207615796346916) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1597575) (lf 3326229) (lf 1153049060707205182) (lf 1597575)) (node (lf 127005875298467) (lf 138546787287045) (lf 127005875298467) (lf 127005875298467)) (node (lf 1441185969377509408) (lf 9372081028500401651824) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9003074083391570215076) (lf 6789122473134578204686) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9887797105876965343236) (lf 3178841) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34637904994343) (lf 837765193840148526) (lf 34637904994343) (lf 34637904994343)) (node (lf 1679563) (lf 1044959918186889238) (lf 1679563) (lf 1679563)) (node (lf 8389533805) (lf 8560289130689348747284) (lf 8389533805) (lf 8389533805))) (node (node (lf 5838659603) (lf 139646903238663) (lf 5838659603) (lf 5838659603)) (node (lf 93091568025198314593222676) (lf 8043699250522946633782) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948497) (lf 1044959919931719728) (lf 16174948497) (lf 16174948497)) (node (lf 2007219) (lf 1153035864151556122) (lf 2007219) (lf 2007219))) (node (node (lf 6375612443) (lf 918836587491065914) (lf 6375612443) (lf 6375612443)) (node (lf 105016045559963) (lf 1144026463994544204) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245001371) (lf 6493920523659648335884) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056315) (lf 8191183127821809025072) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1613957) (lf 3359023) (lf 1153049062854688862) (lf 1613957)) (node (lf 7046832169) (lf 1026940570734198874) (lf 7046832169) (lf 7046832169)) (node (lf 97926090784102505085681668) (lf 1044959917515800588) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243941) (lf 1153024868229808142) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1140973581) (lf 3457381) (lf 1140973581) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 9298185929530488422446) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448781) (lf 140754333941786) (lf 5436448781) (lf 5436448781)) (node (lf 7584211047) (lf 8191075027137100775446) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214797333) (lf 1035923580733145134) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424645268) (lf 8855419040162426601526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385285) (lf 1022435875286089788) (lf 5973385285) (lf 5973385285)) (node (lf 7852564565) (lf 7674674284960909033504) (lf 7852564565) (lf 7852564565))) (node (node (lf 6375858191) (lf 1135009369605242938) (lf 6375858191) (lf 6375858191)) (node (lf 16980091067) (lf 9371981929517390020684) (lf 16980091067) (lf 16980091067)) (node (lf 6376087639) (lf 6789194529629104635916) (lf 6376087639) (lf 6376087639)) (node (lf 1139548161054703804) (lf 1153035865627951152) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 598057) (lf 3359035) (lf 598057) (lf 598057)) (node (lf 1433771) (lf 1035953267547095140) (lf 1433771) (lf 1433771)) (node (lf 14430052551) (lf 1022439170734014478) (lf 14430052551) (lf 14430052551)) (node (lf 15638241449) (lf 7010456383720266088468) (lf 15638241449) (lf 15638241449))) (node (node (lf 14026940557) (lf 3482023) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849681) (lf 7896125296833490157620) (lf 132503030849681) (lf 132503030849681)) (node (lf 14027382927) (lf 1022408385884373028) (lf 14027382927) (lf 14027382927)) (node (lf 1974385) (lf 7969849206241004863510) (lf 1974385) (lf 1974385))) (node (node (lf 7969822190145161576596) (lf 98965106884660) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015642841239) (lf 8486421110491804434490) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748119) (lf 1022435875822960708) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089207) (lf 8560172043696106668064) (lf 2089207) (lf 2089207))) (node (node (lf 11476983971) (lf 981896878013235276) (lf 11476983971) (lf 11476983971)) (node (lf 1040447) (lf 1135032458745249876) (lf 1040447) (lf 1040447)) (node (lf 14966988961) (lf 7969849200743446724620) (lf 14966988961) (lf 14966988961)) (node (lf 2105599) (lf 7231979464182001549372) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 548875) (lf 3195149) (lf 7674728344649111994430) (lf 548875)) (node (lf 1368103) (lf 119855827861588) (lf 1368103) (lf 1368103)) (node (lf 4228358177) (lf 9298194960918998990938) (lf 4228358177) (lf 4228358177)) (node (lf 59930162274341) (lf 7674521152677973508110) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1812045835) (lf 3227975) (lf 1812045835) (lf 1812045835)) (node (lf 12684927117) (lf 1144046255808168048) (lf 12684927117) (lf 12684927117)) (node (lf 15638012103) (lf 1022401787874983958) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 7231979442191768993812) (lf 1958115) (lf 1958115))) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 9371981916323250487348) (lf 12550824083) (lf 12550824083)) (node (lf 12396716465226405969936) (lf 1022435873809694758) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974965) (lf 7010501423015074758682) (lf 974965) (lf 974965))) (node (node (lf 12684894357) (lf 1026920779524898870) (lf 12684894357) (lf 12684894357)) (node (lf 12416639129) (lf 8855473085556978401338) (lf 12416639129) (lf 12416639129)) (node (lf 1549287205854838808) (lf 1044959923018727518) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16443580601) (lf 7010591501604692099110) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1335443) (lf 3162395) (lf 8191291225207982391364) (lf 1335443)) (node (lf 8486322021408760414342) (lf 139646903238740) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13356277955) (lf 1022399588180606988) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 7674566188674247294990) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155211) (lf 3293529) (lf 1155211) (lf 1155211)) (node (lf 91277957943850287122169894) (lf 918829987132964910) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663171) (lf 1130493676758532122) (lf 1663171) (lf 1663171)) (node (lf 8389501005) (lf 7010456384819777716246) (lf 8389501005) (lf 8389501005))) (node (node (lf 118209782161559) (lf 819750798753185838) (lf 118209782161559) (lf 118209782161559)) (node (lf 99517816152213) (lf 9298077847537477845046) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933443) (lf 1022421581366280248) (lf 5704933443) (lf 5704933443)) (node (lf 2023603) (lf 1153049058291286042) (lf 2023603) (lf 2023603))) (node (node (lf 4228128783) (lf 102263641767994) (lf 4228128783) (lf 4228128783)) (node (lf 9224227824150619963546) (lf 8855401037858544992332) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126021967331803290) (lf 7010438364923710062604) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1007675) (lf 8191201142220318539824) (lf 1007675) (lf 1007675)))) (node (node (node (lf 581639) (lf 3211569) (lf 581639) (lf 581639)) (node (lf 12416524455) (lf 1035947770123173978) (lf 12416524455) (lf 12416524455)) (node (lf 125907571876035) (lf 1022399588314824718) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129454227529) (lf 1153029266276384782) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214731789) (lf 3424615) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 9372080992216517935150) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724033677) (lf 1022418281220735008) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927727) (lf 1153018271696814102) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972959257) (lf 1135002772669693998) (lf 5972959257) (lf 5972959257)) (node (lf 93694038668630720082395158) (lf 9298185933928534933558) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5704818709) (lf 140754334220348) (lf 5704818709) (lf 5704818709)) (node (lf 2007269) (lf 1153022670414479392) (lf 2007269) (lf 2007269))) (node (node (lf 10551960982613441822734) (lf 1144016568994218042) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 16980091061) (lf 981902372551442516) (lf 16980091061) (lf 16980091061)) (node (lf 1827035) (lf 7674638245168773726220) (lf 1827035) (lf 1827035)) (node (lf 14093884496544902398014) (lf 7674692312553558081592) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1253511) (lf 3506491) (lf 1253511) (lf 1253511)) (node (lf 11745452195) (lf 1135032459483644004) (lf 11745452195) (lf 11745452195)) (node (lf 15503909063) (lf 1022399588717477908) (lf 15503909063) (lf 15503909063)) (node (lf 909421) (lf 7674566191972782178324) (lf 909421) (lf 909421))) (node (node (lf 7674638256168252850316) (lf 3424627) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1466419) (lf 9371864822732938641460) (lf 1466419) (lf 1466419)) (node (lf 14966939791) (lf 1022421580024102948) (lf 14966939791) (lf 14966939791)) (node (lf 13577312605488510795824) (lf 8191237156723686408214) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10404369013426299748362) (lf 1026919680013271092) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 135801968320663) (lf 963872580610719802) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 140754334285892) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783975) (lf 8191291205416773091360) (lf 17114783975) (lf 17114783975))) (node (node (lf 55528894308389) (lf 1035940073407561804) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216705583) (lf 1135039055815114836) (lf 69823216705583) (lf 69823216705583)) (node (lf 17248755873) (lf 8191237151226128269324) (lf 17248755873) (lf 17248755873)) (node (lf 2105585) (lf 8560145037491505184828) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 8191246185913173721150) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 125353386082388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4094107697) (lf 9372081016405773746266) (lf 4094107697) (lf 4094107697)) (node (lf 107598678076771388835266596) (lf 1153003977508569102) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403045515) (lf 3178833) (lf 10403045515) (lf 10403045515)) (node (lf 846773498378748044) (lf 9297969756748374245422) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14564335817) (lf 1022413882503069718) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 1153025968144105492) (lf 1859787) (lf 1859787))) (node (node (lf 83418980840614172431630340) (lf 100064618266629) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 29140480991253) (lf 7527109351664846848054) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948553) (lf 1022418282294476848) (lf 16174948553) (lf 16174948553)) (node (lf 974899) (lf 1153024869035114522) (lf 974899) (lf 974899))) (node (node (lf 87971266199692) (lf 1135007169977434117) (lf 87971266199692) (lf 87971266199692)) (node (lf 1531963) (lf 9372026955618059157562) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 140754334580840) (lf 14564384969) (lf 14564384969)) (node (lf 17248755897) (lf 1153024869840420902) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 1089541) (lf 3195173) (lf 1153043563551637572) (lf 1089541)) (node (lf 2751782949) (lf 981902375571374166) (lf 2751782949) (lf 2751782949)) (node (lf 14161600707) (lf 1022408384273760268) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 1153009475066789902) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1679501) (lf 3539291) (lf 1679501) (lf 1679501)) (node (lf 97318524477583) (lf 9371864819434403758126) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698504331) (lf 1022418280818081818) (lf 14698504331) (lf 14698504331)) (node (lf 1974509) (lf 8559982887014198624278) (lf 1974509) (lf 1974509))) (node (node (lf 7896026202252887867526) (lf 918829990555516974) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702591025317) (lf 1026920777310175286) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698602707) (lf 140752723574840) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 6494001599448057430048) (lf 1859795) (lf 1859795))) (node (node (lf 4228079639) (lf 981886982408585274) (lf 4228079639) (lf 4228079639)) (node (lf 4094124085) (lf 8486484170782192386124) (lf 4094124085) (lf 4094124085)) (node (lf 8389353557) (lf 6789122472035066576908) (lf 8389353557) (lf 8389353557)) (node (lf 2056379) (lf 7674701315354766327856) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1630343) (lf 3424565) (lf 1630343) (lf 1630343)) (node (lf 15637749925) (lf 1135026961791287386) (lf 15637749925) (lf 15637749925)) (node (lf 1026930679425286276) (lf 1022408384407977998) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282160193960214593576) (lf 1153040261392826382) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 5436088337) (lf 3309929) (lf 5436088337) (lf 5436088337)) (node (lf 7583703087) (lf 9371765743541136310324) (lf 7583703087) (lf 7583703087)) (node (lf 1062963875027697804) (lf 882793496149786656) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1974511) (lf 7010609507207108591638) (lf 1974511) (lf 1974511))) (node (node (lf 12416393367) (lf 837768495663366196) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091763) (lf 9371981917422762115126) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775720983) (lf 1022435875420307518) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443547829) (lf 1153024869437767712) (lf 16443547829) (lf 16443547829))) (node (node (lf 1319065) (lf 112159246417996) (lf 1319065) (lf 1319065)) (node (lf 4228341807) (lf 1135024762163740756) (lf 4228341807) (lf 4228341807)) (node (lf 2089183) (lf 7674674273965792755724) (lf 2089183) (lf 2089183)) (node (lf 141304358756543) (lf 7231979461982978293816) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1253509) (lf 3375425) (lf 1253509) (lf 1253509)) (node (lf 11879669925) (lf 1135033558256893957) (lf 11879669925) (lf 11879669925)) (node (lf 5436416071) (lf 1022413882368851988) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 1153011674492731412) (lf 892971) (lf 892971))) (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (node (lf 3691405347) (lf 1080962874132299828) (lf 3691405347) (lf 3691405347)) (node (lf 999913480043151502) (lf 1022431475628900388) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 141303419363505) (lf 8191327228716233981974) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14698111115) (lf 1135006070465789957) (lf 14698111115) (lf 14698111115)) (node (lf 9076653868811560468630) (lf 1080966172667183162) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 1044959921408114758) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 1153040262600785952) (lf 16577781943) (lf 16577781943))) (node (node (lf 10773348927598900822020) (lf 1135019265209892940) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8523341871) (lf 9298140915524447191126) (lf 8523341871) (lf 8523341871)) (node (lf 140752388292768) (lf 1153043559793541132) (lf 140752388292768) (lf 140752388292768)) (node (lf 3260675) (lf 1153029269363392572) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 8191327250706466537534) (lf 1597573)) (node (lf 100616656707747) (lf 126452897726548) (lf 100616656707747) (lf 100616656707747)) (node (lf 11806195463340117327904) (lf 9372081021903331885156) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 128108474179749) (lf 7674539167076483022862) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624369291) (lf 3342673) (lf 13624369291) (lf 13624369291)) (node (lf 1062952877562298508) (lf 8855256906177794457646) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1663051) (lf 1022425977131155478) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 1153029266679037972) (lf 1663147) (lf 1663147))) (node (node (lf 810731505810817156) (lf 119855827861509) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661720085) (lf 9297996782744185028662) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432137) (lf 1022425978875985968) (lf 14027432137) (lf 14027432137)) (node (lf 2023669) (lf 8191210137324945391642) (lf 2023669) (lf 2023669))) (node (node (lf 103364831641740) (lf 1144014369836744758) (lf 103364831641740) (lf 103364831641740)) (node (lf 94905178124558541550665754) (lf 1026932871938080844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 7674485122781442850828) (lf 1794139) (lf 1794139)) (node (lf 1153056760913395896) (lf 1153029267886997542) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 565253) (lf 3162407) (lf 8560262136579375169606) (lf 565253)) (node (lf 3288670245) (lf 1135024762902249558) (lf 3288670245) (lf 3288670245)) (node (lf 55530505150531) (lf 1022425976460066828) (lf 55530505150531) (lf 55530505150531)) (node (lf 8781695141208057757862) (lf 8191183109130111352846) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11745239183) (lf 3514795) (lf 11745239183) (lf 11745239183)) (node (lf 105015105904783) (lf 1144009971320127534) (lf 105015105904783) (lf 105015105904783)) (node (lf 5167996997) (lf 1022425977399590938) (lf 5167996997) (lf 5167996997)) (node (lf 16980484301) (lf 7010483406417541988374) (lf 16980484301) (lf 16980484301))) (node (node (lf 1677910037) (lf 981880385204600878) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424759972) (lf 1144014369366638646) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569875) (lf 1022424880169648188) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 7674638256163890004000) (lf 2007157) (lf 2007157))) (node (node (lf 6375858203) (lf 1035930177937129530) (lf 6375858203) (lf 6375858203)) (node (lf 1423205656064114740) (lf 8486529206778466173004) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 191323345469524) (lf 8191075021639542636556) (lf 191323345469524) (lf 191323345469524)) (node (lf 1153060609606975724) (lf 7674728336952530599984) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 204817) (lf 3473719) (lf 204817) (lf 204817)) (node (lf 1400875) (lf 1144034161046044762) (lf 1400875) (lf 1400875)) (node (lf 12027664485213765386246) (lf 1022424877082640398) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257865) (lf 5903633724897170210836) (lf 15638257865) (lf 15638257865))) (node (node (lf 11879456911) (lf 3375473) (lf 11879456911) (lf 11879456911)) (node (lf 11879702697) (lf 8855274923874838855732) (lf 11879702697) (lf 11879702697)) (node (lf 14966989003) (lf 1022439171941974048) (lf 14966989003) (lf 14966989003)) (node (lf 16040911023) (lf 8191201127926667378710) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563877013) (lf 918833289090400308) (lf 14563877013) (lf 14563877013)) (node (lf 105015777091735) (lf 918836584202731578) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151126) (lf 140752723623998) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800631) (lf 1153025968949411872) (lf 8523800631) (lf 8523800631))) (node (node (lf 3422871587) (lf 963882479503720524) (lf 3422871587) (lf 3422871587)) (node (lf 516151) (lf 1080983764853276756) (lf 516151) (lf 516151)) (node (lf 14967054545) (lf 8560136003903971360780) (lf 14967054545) (lf 14967054545)) (node (lf 9445881521099733975230) (lf 8560172056890246201400) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1384593) (lf 3522881) (lf 1384593) (lf 1384593)) (node (lf 11476967565) (lf 1144040758115811430) (lf 11476967565) (lf 11476967565)) (node (lf 5973286981) (lf 1022424877485293588) (lf 5973286981) (lf 5973286981)) (node (lf 811083) (lf 7969786154746709934100) (lf 811083) (lf 811083))) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 9298122882434240004148) (lf 12282405043) (lf 12282405043)) (node (lf 1071978770662473870) (lf 140754334023716) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132506789224625) (lf 1153049058022850582) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 981886983751221386) (lf 1144013270325116980) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 3825655833) (lf 9298122885732774887482) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 1022439175163199568) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249001657) (lf 1153018272636338212) (lf 17249001657) (lf 17249001657))) (node (node (lf 12148056227) (lf 1144026464464650316) (lf 12148056227) (lf 12148056227)) (node (lf 140200551833775) (lf 9371981935014948159574) (lf 140200551833775) (lf 140200551833775)) (node (lf 827491) (lf 8191020979543525720078) (lf 827491) (lf 827491)) (node (lf 3547567) (lf 7969930291925018607676) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548871) (lf 3260681) (lf 1153040264479834172) (lf 548871)) (node (lf 125906229469349) (lf 119852807913477) (lf 125906229469349) (lf 125906229469349)) (node (lf 139650796011694) (lf 9298185953719744233562) (lf 139650796011694) (lf 139650796011694)) (node (lf 1859747) (lf 6936651389728249266190) (lf 1859747) (lf 1859747))) (node (node (lf 7379454317793767374980) (lf 3342661) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12685025421) (lf 1135039056553410672) (lf 12685025421) (lf 12685025421)) (node (lf 13490512069) (lf 1044959918052671508) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 7231970434992514236436) (lf 1941731) (lf 1941731))) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 9298185932829023305780) (lf 12282388643) (lf 12282388643)) (node (lf 12396716465226405969936) (lf 1022424878693253158) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9445818464107209818288) (lf 8191075029336124031002) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12684845205) (lf 100061195714565) (lf 12684845205) (lf 12684845205)) (node (lf 101717107974297) (lf 8855464078357723643962) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 1044959922616074328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248985305) (lf 6789194543922755797030) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1204363) (lf 3162391) (lf 7674737355146901635140) (lf 1204363)) (node (lf 127005875364007) (lf 138547391594580) (lf 127005875364007) (lf 127005875364007)) (node (lf 1441184869865881632) (lf 124807724097604) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1892455) (lf 6936696425724523053070) (lf 1892455) (lf 1892455))) (node (node (lf 1207006482449645572) (lf 3211609) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 26941189316623) (lf 8486340039101441851438) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980291) (lf 140754333909014) (lf 13758980291) (lf 13758980291)) (node (lf 7584194637) (lf 1153049057888632852) (lf 7584194637) (lf 7584194637))) (node (node (lf 5838921751) (lf 810743599364210734) (lf 5838921751) (lf 5838921751)) (node (lf 103916265447603) (lf 8412634131997808754742) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728595) (lf 140752723509296) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 8191327230915257237530) (lf 2056439) (lf 2056439))) (node (node (lf 2214780943) (lf 918836587625283642) (lf 2214780943) (lf 2214780943)) (node (lf 105015911276699) (lf 8043744298613848326220) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 7231790286609372577804) (lf 120410684874907) (lf 120410684874907)) (node (lf 1024123) (lf 8560118009296671146032) (lf 1024123) (lf 1024123)))) (node (node (node (lf 122887) (lf 3408175) (lf 122887) (lf 122887)) (node (lf 7046897705) (lf 1026940570868416602) (lf 7046897705) (lf 7046897705)) (node (lf 97926681115941660810297348) (lf 140752723214348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273498665) (lf 8191210130727875624974) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 2214731791) (lf 3539301) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 9371972905825460846638) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5167947789) (lf 1022407286104293408) (lf 5167947789) (lf 5167947789)) (node (lf 8523751535) (lf 8560009908611962896406) (lf 8523751535) (lf 8523751535))) (node (node (lf 3825410069) (lf 1080959577006932014) (lf 3825410069) (lf 3825410069)) (node (lf 1499191) (lf 9298140897932261146678) (lf 1499191) (lf 1499191)) (node (lf 7852466261) (lf 1044959920737026108) (lf 7852466261) (lf 7852466261)) (node (lf 7852564533) (lf 7969822190140798730272) (lf 7852564533) (lf 7852564533))) (node (node (lf 10551960982613844508694) (lf 1135009369739460666) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 16980091067) (lf 9298239989218691383372) (lf 16980091067) (lf 16980091067)) (node (lf 8523604059) (lf 6936768482219049484300) (lf 8523604059) (lf 8523604059)) (node (lf 2089087) (lf 1153040263674527792) (lf 2089087) (lf 2089087)))) (node (node (node (lf 79791760605869320014184452) (lf 3391803) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1400995) (lf 1080989263820882020) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 1044959917650018318) (lf 15503794375) (lf 15503794375)) (node (lf 16175145161) (lf 8191048004439824875540) (lf 16175145161) (lf 16175145161))) (node (node (lf 11879587985) (lf 3539313) (lf 11879587985) (lf 11879587985)) (node (lf 16174686377) (lf 8043699249423435006004) (lf 16174686377) (lf 16174686377)) (node (lf 14966988943) (lf 1022413883442593828) (lf 14966988943) (lf 14966988943)) (node (lf 62129454063665) (lf 8191210135125922136086) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269787) (lf 981883680853491717) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 8855355991966666555450) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881991) (lf 1022439174357893188) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023655) (lf 7969885240535582031904) (lf 2023655) (lf 2023655))) (node (node (lf 12013854883) (lf 1026932871938015237) (lf 12013854883) (lf 12013854883)) (node (lf 34638576148527) (lf 1144039658134208596) (lf 34638576148527) (lf 34638576148527)) (node (lf 17248805025) (lf 8191210129628363997196) (lf 17248805025) (lf 17248805025)) (node (lf 17249067249) (lf 7674701321951836094524) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 286739) (lf 3244301) (lf 7969876249829001691198) (lf 286739)) (node (lf 25841275035683) (lf 125351037140997) (lf 25841275035683) (lf 25841275035683)) (node (lf 4228325425) (lf 9371981937213971415130) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076773038304280644) (lf 7969669057857863204878) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1812062219) (lf 3293511) (lf 1812062219) (lf 1812062219)) (node (lf 15906349221) (lf 1144052852273938437) (lf 15906349221) (lf 15906349221)) (node (lf 14027399365) (lf 1022405086409916438) (lf 14027399365) (lf 14027399365)) (node (lf 2056431) (lf 7969849205141493235732) (lf 2056431) (lf 2056431))) (node (node (lf 46732801155093) (lf 3506559) (lf 46732801155093) (lf 46732801155093)) (node (lf 6863008549520194945170) (lf 9298239976024551850036) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1712333) (lf 1044959919260631078) (lf 1712333) (lf 1712333)) (node (lf 958515) (lf 7010555466210603302938) (lf 958515) (lf 958515))) (node (node (lf 12684894349) (lf 1035927978779656246) (lf 12684894349) (lf 12684894349)) (node (lf 12416622761) (lf 9298194943326812946490) (lf 12416622761) (lf 12416622761)) (node (lf 1549287205720621080) (lf 140752387530846) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 16443449529) (lf 7231952430489609371686) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1597587) (lf 3490079) (lf 8560226106682844512324) (lf 1597587)) (node (lf 8486322024707362447494) (lf 139646433132551) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13624713411) (lf 1022401787203895308) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 7969714093854136991758) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13758472331) (lf 3342681) (lf 13758472331) (lf 13758472331)) (node (lf 91277957943850287122169870) (lf 7896125293534955274286) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1794251) (lf 1022408385213284378) (lf 1794251) (lf 1794251)) (node (lf 16175177957) (lf 7231817313704694988822) (lf 16175177957) (lf 16175177957))) (node (node (lf 118209782145171) (lf 837765197128482862) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447589) (lf 9371864823832450269238) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107619411) (lf 1022424879901212728) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 6493992592248802672672) (lf 2056419) (lf 2056419))) (node (node (lf 6375612431) (lf 963872583764852794) (lf 6375612431) (lf 6375612431)) (node (lf 9224218816401005428890) (lf 9298122895628379537484) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126020317460381850) (lf 8191029985643268849676) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2072827) (lf 8560136023695180660784) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1171591) (lf 3309873) (lf 1171591) (lf 1171591)) (node (lf 15637749927) (lf 1080983766262743130) (lf 15637749927) (lf 15637749927)) (node (lf 125907840311491) (lf 1022401787338113038) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454227497) (lf 1153030365788028942) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3288473613) (lf 3457383) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 7527091336166825705524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062963875027697860) (lf 1022420480244023328) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523735087) (lf 7010591492808599076886) (lf 8523735087) (lf 8523735087))) (node (node (lf 5973155865) (lf 1144009971790233646) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730989123407855654) (lf 9371972910223507357750) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974708232082422267924) (lf 1022424880303865918) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007221) (lf 7674692299359418548256) (lf 2007221) (lf 2007221))) (node (node (lf 1318945) (lf 112155823800325) (lf 1318945) (lf 1318945)) (node (lf 2072765) (lf 1026938369496236116) (lf 2072765) (lf 2072765)) (node (lf 17114587355) (lf 1153018271025725452) (lf 17114587355) (lf 17114587355)) (node (lf 14093884496544365527102) (lf 8191201146618365050936) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1384583) (lf 3522875) (lf 1384583) (lf 1384583)) (node (lf 12550791339) (lf 1144039658604183652) (lf 12550791339) (lf 12550791339)) (node (lf 8486466154191170060422) (lf 1022405086275698708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893027) (lf 8191075026037589147668) (lf 893027) (lf 893027))) (node (node (lf 1204243) (lf 3539315) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 963869282075836468) (lf 3691421747) (lf 3691421747)) (node (lf 14966907023) (lf 1130507971080994852) (lf 14966907023) (lf 14966907023)) (node (lf 13577312605488242360368) (lf 8560172038198548529174) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12550627475) (lf 1026919677798285319) (lf 12550627475) (lf 12550627475)) (node (lf 9076653869361651925158) (lf 981886979388637242) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 1022431477910601798) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 1153035864554209312) (lf 17114783959) (lf 17114783959))) (node (node (lf 10773132748219717271556) (lf 1080976068271767557) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8523341883) (lf 1144046255204073556) (lf 8523341883) (lf 8523341883)) (node (lf 17248690337) (lf 1153029266142167052) (lf 17248690337) (lf 17248690337)) (node (lf 3162371) (lf 1153025970828460092) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 1153030369009254462) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 126450682986501) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4094107681) (lf 9298194966416557129828) (lf 4094107681) (lf 4094107681)) (node (lf 130307766132933) (lf 5903651735997144842254) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11476787339) (lf 3211601) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877965000868) (lf 9371756733043346669614) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 15638077641) (lf 1022420479572934678) (lf 15638077641) (lf 15638077641)) (node (lf 1859755) (lf 7674728321559367811092) (lf 1859755) (lf 1859755))) (node (node (lf 10182981059645284720644) (lf 102263641554949) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33538930286629) (lf 837769591886659638) (lf 33538930286629) (lf 33538930286629)) (node (lf 1974481) (lf 1022420481317765168) (lf 1974481) (lf 1974481)) (node (lf 811059) (lf 7231979445490303877146) (lf 811059) (lf 811059))) (node (node (lf 103364831690900) (lf 1135007170581987382) (lf 103364831690900) (lf 103364831690900)) (node (lf 34638710399003) (lf 9372080998813587701818) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564384921) (lf 5903597691702104670220) (lf 14564384921) (lf 14564384921)) (node (lf 15638143161) (lf 7231979452087373643814) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 106501) (lf 3227941) (lf 1153049061109858372) (lf 106501)) (node (lf 3288670247) (lf 1026938371845161046) (lf 3288670247) (lf 3288670247)) (node (lf 14161633475) (lf 1022413881831981068) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 1153011674090078222) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1171471) (lf 3195229) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 981880382318870574) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 1022421579353014298) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 1153006177068728342) (lf 16980484325) (lf 16980484325))) (node (node (lf 963870386017198214) (lf 95663149137925) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 134702591025301) (lf 1035927976699134006) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134467) (lf 140754334187576) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 7674593220167616217120) (lf 1859763) (lf 1859763))) (node (node (lf 6375563287) (lf 1026922978548154426) (lf 6375563287) (lf 6375563287)) (node (lf 8389107771) (lf 8855419052257054507084) (lf 8389107771) (lf 8389107771)) (node (lf 8389353549) (lf 6936696424625011425292) (lf 8389353549) (lf 8389353549)) (node (lf 2072701) (lf 7969849220534656024624) (lf 2072701) (lf 2072701)))) (node (node (node (lf 139271) (lf 3522869) (lf 139271) (lf 139271)) (node (lf 12416589993) (lf 1135026961187028999) (lf 12416589993) (lf 12416589993)) (node (lf 1026932878448541828) (lf 1022413881966198798) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404901) (lf 8560289127390813863950) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5436219409) (lf 3359083) (lf 5436219409) (lf 5436219409)) (node (lf 7583703081) (lf 7527109350565335220276) (lf 7583703081) (lf 7583703081)) (node (lf 1062962225558880396) (lf 1022425977802244128) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194287) (lf 7305757412386998288406) (lf 16175194287) (lf 16175194287))) (node (node (lf 14563877015) (lf 837768495797583924) (lf 14563877015) (lf 14563877015)) (node (lf 101717107957927) (lf 9298239977124063477814) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 999903577525436478) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 7231979448788838760480) (lf 2023543) (lf 2023543))) (node (node (lf 1319057) (lf 963882476215304197) (lf 1319057) (lf 1319057)) (node (lf 516155) (lf 1144031961552699476) (lf 516155) (lf 516155)) (node (lf 14967070935) (lf 7010609501709550452748) (lf 14967070935) (lf 14967070935)) (node (lf 140204310257855) (lf 7674701319752812838968) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1384581) (lf 3408193) (lf 1384581) (lf 1384581)) (node (lf 12685025451) (lf 1135033558861054054) (lf 12685025451) (lf 12685025451)) (node (lf 5973286983) (lf 1022418280415428628) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 7010555462912068419604) (lf 909411) (lf 909411))) (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (node (lf 3691405331) (lf 1135006070466052148) (lf 3691405331) (lf 3691405331)) (node (lf 1071971074081079438) (lf 1022435873675477028) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507191877809) (lf 1153040261929697302) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14698373275) (lf 1135006071070359604) (lf 14698373275) (lf 14698373275)) (node (lf 1515577) (lf 1135009369000935482) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 140752723689542) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 8560289137286418513952) (lf 16577650871) (lf 16577650871))) (node (node (lf 10773348927599102173188) (lf 1135019264605519879) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 105015911309487) (lf 9371927891819419615318) (lf 105015911309487) (lf 105015911309487)) (node (lf 140752388227232) (lf 5534689832924518449166) (lf 140752388227232) (lf 140752388227232)) (node (lf 3326211) (lf 7969885255928744820796) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138823) (lf 3227925) (lf 1153040264614051902) (lf 1138823)) (node (lf 127005338443943) (lf 131948912214021) (lf 127005338443943) (lf 127005338443943)) (node (lf 1441185969646010416) (lf 9298240003512342544486) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9003074085041039229124) (lf 8191048001141289992206) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877964951692) (lf 9297978763947629002798) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 6107537483) (lf 1022431474689376278) (lf 6107537483) (lf 6107537483)) (node (lf 9224444023323630321834) (lf 8191291198819703324692) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1237015) (lf 126452897726469) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 9371783759039157452854) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948557) (lf 1022431476434206768) (lf 16174948557) (lf 16174948557)) (node (lf 2056437) (lf 8560145018799807512602) (lf 2056437) (lf 2056437))) (node (node (lf 2214813719) (lf 1144014369366392839) (lf 2214813719) (lf 2214813719)) (node (lf 94905178124558541550600218) (lf 1035940071327039564) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376087579) (lf 8190993956846249820172) (lf 6376087579) (lf 6376087579)) (node (lf 1108019664322756792) (lf 8191291208715307974694) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1155205) (lf 3211559) (lf 8560262142076933308496) (lf 1155205)) (node (lf 3825541157) (lf 1144031961552699397) (lf 3825541157) (lf 3825541157)) (node (lf 55531042021443) (lf 1022431474018287628) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076843046387410583718) (lf 1153022669206519822) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11745222795) (lf 3375461) (lf 11745222795) (lf 11745222795)) (node (lf 105015105872015) (lf 9298122879135705120814) (lf 105015105872015) (lf 105015105872015)) (node (lf 42336231399437) (lf 1022431474957811738) (lf 42336231399437) (lf 42336231399437)) (node (lf 2072813) (lf 7231844335302459260950) (lf 2072813) (lf 2072813))) (node (node (lf 2214797335) (lf 1026916381478387758) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424759956) (lf 8486466144289054965814) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 981902380672499858) (lf 1022425979681292348) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389566565) (lf 8191147090228696973344) (lf 8389566565) (lf 8389566565))) (node (node (lf 4228046863) (lf 1080966172666970117) (lf 4228046863) (lf 4228046863)) (node (lf 12685107381) (lf 9298185946023162839116) (lf 12685107381) (lf 12685107381)) (node (lf 191323345420364) (lf 6493992581253686394892) (lf 191323345420364) (lf 191323345420364)) (node (lf 9445872513900345131196) (lf 7969876242132420296752) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 335889) (lf 3178809) (lf 335889) (lf 335889)) (node (lf 3959808043) (lf 1144034160575987719) (lf 3959808043) (lf 3959808043)) (node (lf 12027736542807803314182) (lf 1022425976594284558) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257833) (lf 6936651393026784149524) (lf 15638257833) (lf 15638257833))) (node (node (lf 14026940559) (lf 3408241) (lf 14026940559) (lf 14026940559)) (node (lf 11879702673) (lf 9297996781644673400884) (lf 11879702673) (lf 11879702673)) (node (lf 14027415695) (lf 1044959918857977888) (lf 14027415695) (lf 14027415695)) (node (lf 2089199) (lf 1153024868766679062) (lf 2089199) (lf 2089199))) (node (node (lf 12416458905) (lf 98961684070405) (lf 12416458905) (lf 12416458905)) (node (lf 135802505339063) (lf 7896125300132025040954) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038389123694614) (lf 140754334236734) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798679) (lf 7305793446681575456800) (lf 7986798679) (lf 7986798679))) (node (node (lf 11208532131) (lf 981896874993221637) (lf 11208532131) (lf 11208532131)) (node (lf 8523341879) (lf 1135026961187029076) (lf 8523341879) (lf 8523341879)) (node (lf 17248805081) (lf 1153024868095590412) (lf 17248805081) (lf 17248805081)) (node (lf 9408965512754617893054) (lf 1153029269094957112) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1646737) (lf 3547567) (lf 1646737) (lf 1646737)) (node (lf 12684976269) (lf 1144040758250029158) (lf 12684976269) (lf 12684976269)) (node (lf 7047028805) (lf 1022425976996937748) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 8191147083631627206676) (lf 811051) (lf 811051))) (node (node (lf 14161191059) (lf 3441021) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 8855419039062914973748) (lf 12550840499) (lf 12550840499)) (node (lf 1712209) (lf 1022413883576811558) (lf 1712209) (lf 1712209)) (node (lf 141303419117745) (lf 6493974574551758274586) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805797013) (lf 1144013270459334708) (lf 10805797013) (lf 10805797013)) (node (lf 3825639465) (lf 8486484160886587736122) (lf 3825639465) (lf 3825639465)) (node (lf 8191327264458147414166) (lf 1044959922079203408) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577798361) (lf 1153024869706203172) (lf 16577798361) (lf 16577798361))) (node (node (lf 15369281699) (lf 1144026464598868044) (lf 15369281699) (lf 15369281699)) (node (lf 105015844192430) (lf 9298239994716249522262) (lf 105015844192430) (lf 105015844192430)) (node (lf 843875) (lf 1153002877996924942) (lf 843875) (lf 843875)) (node (lf 3383707) (lf 8191291220809935880252) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p34433 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c39386550b361e72523ca47148a021a8bec06703e245e685388028cab45c466286550d1e1c1c3d991790b6a16e428f8bb2900f201c08988db104145ee2c790c980ce432445551798d1e1c1c3d989e997b216dc28f8b9c8cab19543cb86fd13d2063c2fd49e9a2e2195437e883505a2196c333837707661a644f484d508b145d68ba8804a2ef12040a6858f0a1a22a48bac8f111312ef6174808693d331246c187b10d321ed42698d6d09862ef45b18bc107b245b488948359b061a64022803f09a635b462484c313d119568b887b10e4e1a3c38f86e50e061c043cc825701d612540b191731b2a0b841438281189233f401b824122ea195446888f7106a07dc0f8831103b60e4c689835b216e357c1f1893ea2eb11e423f8d791ada01540228086906f23c441b517394de29c404351718e5e1a3c38f86610e060a043104cc587661ecc3d887a50e4e1a643da871f183a301c5c483d90b8e05ac662818922e21e6c32d8c170d961d6428b87d109aa24245df88fd093e22c443385a10e320e728b8c7b1183a1ed45c483d914da29ac6af87b10d361a3c3da840508060e2c1c6835b05c21c1c38182c90cce45be06f8086998b1ed45c487b3180e05ac662516da0a6107a8b5c163010d45a60a0814f0ab9457e1cf915f0b41459e1ba836f0202055409950d7895e435a8b2d1430b5e1a7c29e853b04d6458e1338032a0b70f0c82d5161861a0c2c255510d8f621b84886515f90de21fc45a515d8f621db436c87da86a71d8c1a948a391e6228a8adc16304ae03ac043515990fe21ba8abc85d119f239446750e18d06438443550dd8f5a0fac86e515588da18e28a9c90510ca45463d487cb0e2a0e6a8a7d09111f14536375914b85a20b1a8a4c7ad07a643728a3c7590d961f228a2c2270591450e34a87350b5d0d4e0938352a2831914375513f894a133a882c493010d41363da904d075e413c185830d220920b647a882ca27b4324033504d8f6a1a7413882732099218e45d8862a27714bc2ae513991b21a0a89bc6d30fb144d635a84af223944ce3e087230b5144c63b787d8a25f1e9c3ad87cca2071ed439c830b061a440c2d8512d8a924072895c7b502ee16b42d5869d0e720ec23fcc7f911f544a635a851f09a9449e39f87ff8ffe23e43dd511ba236228a845c6c12115449613483c3211702d414d417b8f6a05ec25a908b22491f3e3d487cea24b1ed4139817b075d448e2368f4aa24323ec47e8876a23f1d743e64585820204e22bfc5850e5615fa1f8c6cf0f521d741f887caa23b1b5434f511b91e6242a88cc4b1095a00ca88bd0eb2225445623687730c8213f427982bf01be0302889c7a90eb21b2c3e5462f8bfe18ba888c6030db611b43b98640a21f129487b510d87f61f6a885c3fd0fb5442612782490c41235e3018607045522ce34188f9120e235a3fdc7fb1165441e47e88b0a20b12d4881c4b3006512ae25584a70065423684688b0a203027421b8109006543fe322862ca1fb439c48550fb8c0a181c019489391ca224a87cd05111b943de36090b8a1eb1b1c879c7a90f9543c61e18296a1df180435d90b8a1db02d414c50eba1a62412874c84921cf23cc46650e587860ea2871c0e305d5433e3e890cf0559438647288d8a1bf02d414e50dd85e60e6a86dc127039943660ab8130a1af14d42d447c98f521f2286ac25f05aa0ab2869c90711f14346472884aa19f212c472890ca19b08a436e822ca19703e408e50c991b6201a863c3090e7604141b8463180a618c415b822aa18b010c12481df04150d161ae839286770cec392834481ff014c12582b3045103f607f80fd0e75430e17f83a8a18304c43bb8132a0930bf41b84f4b8eea41227a0cf4b1e76091c7a04f4b848609147a550bf8212168c29f50bd8082056c04350b38c66123485950bb8c0618d434f4f698e9e0cfa7b2c24b04920a5a7afcf5f1ed211cc7b24f5f88f211fc7af50b98f6a09a434f4001801a00042a68444a167014c85950b780a6093404350b584ca1b04254869ea16708b4018846ea16301542468086a15f0e4c856c74f068542ae0bf8183068542a60c5818f0685429e47b8834a14b092402981df0459428e1598053049608ba444c8f51111428628e8086a13f1ebc35b87510f7d42763d4875d07e61f4284dc497010d426647c87ff10ca23a41cd867f0e35425e33786750e360e6c84ac8ed11e621a2836c7b30b9a41b2849c6e309f942464838864a11f1ea4179875d074241943e5508d8ff22422845c7390b61412e82585b0a1131ea41f686cf04be1f3c832839ea10f0de4210508585fe0d0a841c7af0d7e0f3c3a587bea103180430f507f8eee1cea83ec7b3095216ba82bc7b320ad21f648884230ffb1ff443e507b89221e6283cc16b074141de09381c6a0eb1d2c839c7af0d7e1f12838c203010d41be3d985350bae41b625785a8a0d71ecc29a85d7095e16c2834c7b504d20eba833c7a920cd41863d490610ffe23e482e88670ff22424833c7cd0f9e1c3433687baa0bb0e74387905ca0cb2424831c8fd10cd41863d48865120a0e7438a87cca0bf0bc41cd505d873e19d43dd505b84d20eb282cc305080d415e25785350b61415621684870e9a1152829c87520a3241c482504f8b5e1ce41d7504d8b5e412e29d853d0065412630186dd044e1902823c7710fbd) (ReplayFast.packedGroup 6 0x378480781450116028c2409196a36301d403b83450032007402281af034e3bb42e685d10a7d425684a871a9f3b3e3c03b80691b16196c00d822b129629dc0228c4914d63e7410889971af225dc3a391b112953e3e03b80691b16196c00d822b129629dc38e87250e7a1d3c3c6878b12ee3e3c1b991b100ea00640348133236f17442fc51b18caa47046c58643008a312453585fd007e010c37e91b6908b211451351a184223e726bcc041008646c2422c655129647046c5865b0c8601146248a6b0e8a4684422803f008635e438351b185fa46ea422c2d114ee252c366803f008a21148e14f8f862201d40228077132e0e4c10883791f1d21163a285fd0d56183c45f8907108a46c28e2c907117e183c35591c393ea46e625284d2a36346c415751a18caa252c8e08d8b0c8601146248a6b0dfa46e48d091bca3830f8c8c08765152146fe4838844a37b010401f804305320a7c12e8269076627143d691490736265c17682f112ee46ee1c48340a34317f48d051b99b161bf44a58643008a312453585fd007e010c32a871d0e9e46044bb91b785320a7c12e8269076627143d682f1073646864328907117e183c35591a0a36b08d46875197a32e019a8d9c067232e02a28d8c03f0086097412f91a5053946be18d831d083946b602180451f0546961e189c48f4b00fc02182690f49468e26f869ea34314444fa518187a20f8c54891758da61f6a6c5c6d50a2e1c026c1c03f00861c0c6bcc693053135b6368863a9a6f0f441bb83f907fa0e244e2894b12ee1eb412f82f1076a10741cd8cfda12221d2671c7690b261e62624c6010e9a198430f47a587860a7232ac69b0f4a1954021803f19fa338c01f80450d32134c62489f499fb195401f80450f661a6467e84d3189227842da89d099fb195401f80430f4a1a6c671c6fd0531331647288c49893360c6b684c31891329e3d887b505721012645c6cb0c552016478880500cd22a6285868fa2ea019a32ac71f0e4e46043d286690d1e19543838cc51372196c3728d8319c622a43cb8d8b010e165c0ab815d191646946bc84750072329c0248d370296360c06a868f0e0e0b848d181d9234233f411f831b22f3019c8bc81eea34334dc14091a0a3571cfc35485fd06820cfc0f583b3235318443dd91a7918623cc47f51a588de00c417091a39a6e1ec439987270f6a08ac1b984010822357a6c5c0dd05ca362c63551a1882e35326c5c7b10f6a06b42028d5e9153360c38f87271372338c06a879d1b1612040a6850b113223c4454858f0b1a15448d0846f085a15146b651a18d321a3c6bc8557194e055404380dd09ed467e0aa8086a30f0acc1154d13871a021a4dcc9e9125a1e72413c8f5104d24ee2cd8086925b057c4dc48eb91fa23ac38d46558caa1e948c085250e4e1c7c496879d0dfa196c33486091a52362c49d8087217a04ec1c8815f02aa0e346458ce3194e00e407880d30092344c8c3822d218a00c467e8455047a35b423e854b100f201c0334d138f621ed420084131abd24ee6c58d290e621c9c34d868f00a2013c0298055194e31ac68982c91af2160c1538557127546768cc81132337229c40ec8f71039466623e858ea32f2034401492d8dfa1e5c49680e91a6e465c694492d8f2e1bf43348d371a5224b40438161232f106c671492d8d1e013c34d805305920144393873306e634dc6948ca718d6344c1a482a71259465629280869a830f646a051938eb21d845ad519185e20bcc569518f86a2242c42dc8f310b546363a3918b91e623b6476871a90a723f4429518991e222a28c3c7b10d361a3c3da918588060b1a6cac7590d9613e427b85c108b61f4487e862a9a93233c4354d4187aa2b32681c5b31795331634c868f1069203647b880c93d305844dcc0e7010d20d6027805509ed1e9632a91810e5e1c9c347871f0e061c043cd89e904ae03ac3d289b9010e42dc02a863b106a29e23d2c7a51373010c0228d9519fa182c6b647a581d61c7c393879b04ae0b444f48087216e1a3c39787270c76015439f86a90e3e1e6c1bb87b10f4a1ed441a89bd14fe0edc1ec841f22421eea41acd951a2618a46bc4655a3021cbc393868f0e3e195466288350cc21c0c380861f0f36188412b80eb008a021c85b89b90f6a35341dd83b70412255a4dcc68f0e5e1c9c31d80550f6a29e44e389b9076a08244bc49b99a92340c3148d40906b460434788351372460e12b86690e054606393868f0e3e199c3809171892a1e624dcccc50caa1a6c34791710e0e26e45358a6d010e039414d49b98f6a353469483b7083226e44db8ce322ff03a40435171998a19543da91711a9a0edc4dc89b7177945c66628a6b14da2ef241accc50caa1c9c38f879b0cd2199c6a68d37082e10546718d290dfa20d2662c6550e4e1ed438f89e91a9a33143ce8d3702c2105c6714cc58cc20e446628b89076a2c1a662c3910cc22b6e1dd83b715b527a6393871f0f32058c3cd46558e4e1c7c32a879d22fe27a40b08ce293d345fc38f87270caa1e6c333866922e2331467189e9106b1a643478707106a039c8c2517f8e3e1c9c32a879b0cce19a48b88cc50d1e34dc8bf91810e0e20d434c868f2306461604390b1009e13da8c1c0e31892360c3d9869909aa13145d985b51739460637e841b1a5127a63d989e90f6616d428d8a46a2ff)) (q (ReplayFast.packedGroup 6 0x248e4c6873f1245234e4c7806900ee006c49582290ffe011462488d31a9301a403b801b0452010c022899d129e29bc53e840113960f6c2fe86cd0ec208447cb8f7b076e097c30591491a9218b24c7c98f0eca23124c7c041008625f43a791a092571dac379860d918a25f226ec315008a3124034801b00ee137411487ff0c1a24ac4c74cd5a0a610824c7c7c700ea0c4403b839308021d0c1dd8e9912460de47ec492b80ea0c4403b83930e860eec4c7893f1256251435483df1195263e1dd874307c6248c1bc83c31fa5248e4c6898f0d52232a306c06900ee006c26e82290ffe01d418883930caa1e94469899d0802253c53e83db0c19234e3b283ff22e9219612f91489097097c82f47ff8cb61d9c6b644dd86220c543d3804518921dac26e87ff0f4a219449f89b715b63a644254865839e0c5435487430f4e00fc02183bb1d323a743dd88f911f6241c47e886510ee108c16882990ac6097482f89ba8fff19543b588c5008a312453786550ed623143ff427784ee1a7a3ffc31507761e9435487430f4e253c4e5825f05e20f543ff44dd8ed60c543d380451892195426e893f0776231453783e310961e944db484b8d9e0114624825f05e20e6c435886f11ca21fc42589112226299432d8d6d0ac6233610682d1055923162ea91368ca71b5428b87068ac7196c368870289bb0c542b187a509ba3a6435485fd0e861e9c020803f006a010c02286e507763a747998f831cea370c3dd8145019a240447d88e511fa231443b86110c8611fc6c182d1083e0dfc32988d311aa23c445d880f1012028c001806689bb195418a85630f4a1dac26e9175129e272c1dd83d5119913761e88655062a158c3d2876b0776233489b83bb0d5217f43a187a709ba190c8d444dd99aa1b4c6c1870104ee137434f48cd8d5217f43a187a7129e272c12f82f10736219448388bf10a21854191854d1459158e18a865512461dac8ba86a90e861e9c1dd85631bb2233432d8a7d128a26ec1f186cf1f1b097c74bc7bb21a6454a466c3bb008a233474c8f8c919b360c8ba8045129e272c1ea88cd04ee3a5c7f64f8da04a182c809456387761dac8ba86a90e86376474e894f1396158c1ea8d830c86107274ec8cb1d330f8c1ec892e8ac70eec35485fd0f4e01144a789cb07aa158c20e82771d2f182c7f24dd9860a09a48724da787ca232a6bcc5c30f91248e18a86a90e861e9c1e889230cb6369c4a283bb0f4a35e44dd4da79246190c1e883150d521dac3a18041007e19541dd88cb0f4a107489b81950032005c2ec817c99ab010401f819c883b1aa42fe87430f4e00fc02289cb083a253c12f82f1073612744328907117e183c25e84d713f9248e18a8cd50c16360c16883d10d5201041dd87430f4e248c7534d7984be0bc43ffc39b0ffe219266acd8305a20f443548041008a0eec3a187a71d3a248e3dd831b11db240c3fe841e919b29f436886391ada42ec26d870091971e9c88b87ba8ac7107424e911c897f152c8ce44b98ac61cea20ec9cb129e097c178839b0d9a438218acf9d062a1ca46c5865b14ee190c0228c4914d617f432a894b230210744bb894b0d9a1a5434b8643007e010c0228299053a1bf41d984d313ea469435587470bfa1eb412f82f107362194435890711ca22fc46c860f0d0612fc25c8c3e862b3e7418a4849861e1cea379c74f1af10c5618a8045189229ac6c58643129617f432d8a770caa470420e89770e8e00fc02187a5138a1eb412f82f1076a0e6c4328907117e184435589f50de60a6434e84d68de701146c5803f0dfa1362306c21106f23e3218ac045189229ac2fe8d8b0c86196c53b86551296470418a841d92961b343a78d79132e1d84108862d1196233447e88f310ce21247c743158caa252c8e08d8b0cb629dc3668643008a312453585fd12ee0c544cb8761042218b48ab8e6a862b01146248a6b12ee1d1c32a894b2382362c32185fd007e010c3d289c50f5a097c17883b50736219448388bf062a0a6434e84d713ea1aac66a860e862b19544a591c1138a1eb412f8977076a0bc41cd886b11ca23644258865120e21d40228c4914d607b43a38d8b0cb629dc366807700d2006c1158315039e190c2fe803f05a21bcc37e91af055e10741bb838111da465c3068dd891db19544a591c1138a1eb412f8977076a0bc41cd8865120e22fc0228c4914d61d1c6c586430bfa248c020803f006a1e2c476860f1d32369c74b86ab090203148d943159f3a0c528d0c2ff07820d0a7cec03f00860b841328298862b0c5447691ac9f1f46f44a5803f00860b44156825d04be0a741df89c49cd70bbc1bc834e9bc31a4c3834dd98d061274269869f13ea09dc25f84b91bb134de868886a99ab110c5134315862a23b60228c4914d6289c22189f5108b011401f851123710c5632a894b238201dc0348d8b0cb6006c1158a77008a312453588451f1e3e7418a86d50e0d0c564a582d111da35e418a874712ed23b602291a1132d0c5632185fd008201143b58d7912ee07b48cb8de11cd633547ab8d37235e0c541aa8a9110f21cec3ac88f30a4e23b28cbcd790ed61e744bb85fd007e01148cb82ed060a27143d6825f076a0e6c8e28864a32f01d400c80690e760dcc2b281329bc335e43b589230f2e37841aa91b10e7537860638041007e00d4022900d1d1a) (q (ReplayFast.packedGroup 6 0x13d2885c42d08dd437e36f87d8a19f101c81150bf967216cc5a24d958f52365285dc6db222902660268098a12f00dc8d9508f8f4e46aa842c7b322c941e63d6915ea0bb1ea48674097809e025a829c2df22a5413e3009084a09737648b34c8b8f66412a338c671212d24b63d3905c8c3f180430f490781aa45da47ec7b3226523de3da904e91eb1eb483c48f387d6423a478c5ff22a923be3d490ba91d31da482948e58f62442a425c7ad1095238e2ff8c8a91b7014c8c348d584ae24b21a2c1550689232636090de91831ea488f45618ac242fa1cfc7ad073d183e2fe860e822300e4088462b8bfe18aa0fac03b03e907c601d81f083e700ec0f941ef807607ba222c03d0889111e01e8446814f00dc05340a3806e028a052c037014902a601b80a88253012409441158072045205dc047017508560258214842f012c10b42138096084a10dc04b0435045e01c8116889300f422441f7807607da10cc04b0431044e01c811288bf013422f4461809a118222ec04d08b9118e02684628f9b1ea43e6462d8bfe18b245ec8fd1181202648388089137241c46447f591b61fd2442c8db110920e646d88389023236c408488d91b6226a3f9c8f10fe5220e4788882908323c4420481f91e2207a43fc8f11119215e43f8856906321fc418482f917a20ba461c8e5227122ee47288e290ab23cc42a489f91e6227a45cc8f3118521ce43988b8910f21cc44348af90e622ba44ec873113922464398890916f22ec46a484f9176213a421c8bb108520ee45d883a8fe323dc3f8488191ee22da41ec8f711011fbe47a87ee901723d441e471b91de1c6a404c8e90e35019e40580669007202403348019006019a3fbc80100cd00563fb80148feb1fd400a47f38fe600523f8c7f1002921be437887f226324443e850ff8d8a17fc87f47198b8e0fbc0b5839d0e321ea41cf86810e2a19ec3e888b1921223f445885a087371eb41cd43a18f5a0e821cec7ad07391f463d487d08b431eac2d046118bfa1842309c5fd0c2518562fe86149b071ad46c150d980a2436232ac7b10ca935b63018d6ca24b1b04892505b8f6a416a86bc7b321ad44263d89136a1cb1ec489850c180a24302318c24b0c61433602990cca197180488450c38082432a2c2c0510b0942ce3da90c2a0ab093c859422980a608a2115c053045508b6029822c8463014c118446f80aa11ba3eec7b10fb91f6e3d887da8fb31ec43ec47df8f621f7a823c7b1208d08be029822e8b5b1ecc2d645ab8f6616aa1d8c7b5076116c63d985b08b531ecc2d445af8f6616ba3e0c7af0f8107a630381e88873181421c46418c061902099c051026504d602881348273014409c413780a204da060c04f01810476020811c8263014409846218c021882311c6010c4518fe301863e8c7b180c31e463b8c0618ea31cc6030c71082e021820a88a701142294451808a114222bc04508ad1156022845488b3011422c43a98f6a0ea21d5c7b507550eb63da83ac875f1ed41d746258c0218923e2c7af0f891f0e3d787c28f7f1ebc3df47bd8f5e1ef27cec7a721c939d60218e7498931abc62449058d6a3e7246cc7b32285235e02988d68d07011482a44bda226243447288d9120a241c45f85ff0f4e1aa439f860f0d0610ec25e849d099e2caa8d7c5b716551fbe3f78014a35b101c7dd409988ea22a204bc0c1012e026434f443389f613e4219846ea35311bc30284350e75467639d810b013d465e34b827304e21cec8c0c5370a7200ca04fc697013d12fe0a4803d097d027e34a809f21f545d67aa8fd308363ec28aac6cb0c59454e13280df01ca0b248528298a24f1c843948798a22f013c02982c88fff180c11387fe9f071d3430086210f36094c7c1510d8e9a19843cc50e58f561ea460a50e18ed21b54301865b22a9434e02a857ea1771b343ac87d0a10b181c34b820b0531417e2fe85ff182d360e1748d829d3b0e3474e5053871a04b41b9461f8e9a41ec30f4f7b825a3dea3d1c7690b021c8c3ce47a18f421c743d14f978bf624ee2cc893a9f1f055c0aa879c9f1b1cb43928f838f321e6c0b183929ef7165c2bf4e9d8716021a74bc76b0cd20e2c3cd4e7580de008c1054dd980a2014c1ba4d838daa146c3834d49a0a222fa4a2c5ff0d9a1d84108862c92471e9c74b48fb934a16e44d548d3a1d20ab2462c73f0d521eee3d387ba90cf180c3ff46558eca45d2306c3df07b2260220ec765221901a67ce8068862b3dfc745831b1fa501a618a80451892195403487a5083a1ca4301860d07fe45d46a48e991ab918363798d830c19107618a87430f4a01a43948603008a312432a83bb083a24fc4a286a91d3a23144a7441d862a0eec3d280690e52180c0228c4900861954433917511a629f44e583d519da353c537860b0839234e1f18d5c90cf01a434b8043007e1e9418a83bb05320b443a187a7008a312402083d1191233ec18d841f10ee23f447d88670f76212c35489b68f9701040218c7919d60c6c69544dd807e010c14e4069862a0114624865509ba234c3d287c700d2006c03b8e991b061bcc11484010ffe3e6c3e5893f125e2514354873f076e232a3e5c7cb076e26ec10889808f971b3c3d389230eba08443e58a65120a1aa48934d839d321e9c4b6892712aa1aa439f86cf076e3e324c7c3bf0082010c495c74f2109) (ReplayFast.packedGroup 6 0x465c85950878776421a915c25105d546e63aa91b8a453465c1d752018db648028f6c74d23d91f763b287dca44f024401952258c3a19aa911c7670c8148860a88130a43f0824310521da1fa25128abd157069d486e2ff87612315486617f83aaa42f0fa45ca521585a244921a9c2f306a5484e08d8086a4231a7414d513b824e1d8c89d518785e60e725a2c157026d2d060e488311169264e126822e8867264c3f58432965708244644b1b85fe0cfa568c3c320d1264e59c8b57230e2d149088b59132617245a04993a4222d648c38993132216e459584a9237616b429d853d02ce05dc0ba803316360fbc83083b307722b440fe8267119148463f284329ca73bd40d38e52a41f0a3c34f520d82a604c2905c81d1001482610492078d7618925a2cb3916ae16d45a2520582ee41328c3c5cd230d480e25491f4a3f705dc83e51f98d7e47728f0c6e30d3d47761e787c4a3ab0e9420151d384d20ea28e0c2ff0e7546be1eb91e88d1f0ebc13784068a0f1a3c283518788662d142f187eb16ae46bc86bc4a523e91f0613490b2886710cc8ea91fb16b247043e04b41a1ae2d023e0c7c10e4647548c38b4523762cac8ee8b570ea22ce45a585a9088612cc8e951dd96721c8c8dd85b91655461e8fc87c1886647548fd8b59230e1f028e9c457206947260fe82968f8310cc8ea91c9168a47ec5ac87c116ae0f948e9902323ba40228e4c7c1239146ee25485a8a30f171c2e48b4516821ecc8c347c1a3762cac21991d523f62d643b391e10f821ef435b8b4b08b22ce422183c708060f9480851ed8ece47b2900c46d09e547fe36d87230e3a11b431c878b0af9461e3b984af0c0614d423691870af947f62188450a3f71db436c87d8a3ab47542e68b4523f31d2c8e4d1c9167147d636080b509a947562e085d516b217345a285d116822ce43ad85b516ae47543fd890f23e947de3a4918aa3eb0f943e6511ba23615728f9c87f113147b632c90cb8c7218fc34286dd219647b411451f1a1d61eea8f7c6dd0c7147b60ef8620a3d70bc41dc91e98f76453c1ce51e783ae17ea8f0c5990cba1e628ecc3e50f9d475e1278228a37b056c1c9516782024302219c4330a26475c2cc85f0a2871e6488fc74f072542fe23288ee9eeb111444380669ed7122c24687989b1f025c27b4b519eea3dac2ab8ec88c3f198c30f47a38d6e1e8a25ec095018110ce8eb90bf097a47845ac843316ae1d2c8ec8b4b23762ce422c91bd165510ce5a89147121e20bc4858b410ebe363c6c885ff1326447c5a284af167214a43a0918b0b5216b417685b90e461cac0b391a91656143c0bb85f708662c6c0e780b707de072225ed1d7097a1da42c9914316ae1d2c8ec91db0f31450e88f9166a17f475c8a191d7097a1da42c990bf16b2171c5a2853520ae16048f2c10123c7055409851e1a3ae44e28efc74b237547761e18402a3b7096c33551d387660eec1db8ad1163605dc17f9068a38f1d2c3e0504387820eba7b9c25707253ce64018843042521be13783a88e4f0fbc43787188b2f3ce43148f72897b12f439390430b2e450e8a18b40a0872d4425e87270b2e2d043af859b22721e848218b590c861b2c8a3890d119e18ac2ab8efb02a617d28a9c6ab22a546e6104833c8e4f17445a085cd168a14bc2e08b510baa2d648a384bd0102166c8e387a10cd618043a691d90f3a2d5c39385b723b62cac54e850f07ea17ec0a984071dd6155c80f51558252209c3fb47a38ea242022cbc7690102165c3d091550f3912f65a88993132212f48eb91cf16b21e8c5a085c9228e1b8c8e98b45095e2ce429491c708b613cc8dc8519010d474e8a3852f238e116c59c85b323a5476e37185b71656129435c91cb84ca1a7a3d1d1d723961e8a8ebc5cd16a22d142ea8b590ba2475c5a051d98ea21adc3de51d78b82451c4849107223e2d5c3a591d5a3aa05ac58d83c70f81475629785a1093e46ec59547a3968a164c3d181310202415a8e9cb2b23a3143c25284f2a39f1b848e6c7650fb1472e3b4859316721e743a591c98b6a2d5a8e3c75f121a242c46788a311c6156c32185890f41471637090e4a387180413290cf8d761a7a25ec4bd0b82433c5ac91c18b92171c8b38b40a19f170486f90bf0e562d042e28b45095e16a285fc6df21c91af635e87c2897b12f454e913716b20fd485f90cea373143c59584af23722ce422c8b4b237b110c81a50bf8a1e2cac2e690bea3771af43de51b98e9a19943cd91b38e5616a288ace350352385225ed115097a46c63b785db21bd46b63a5879aa357096433551878a6a16c439d8587020e436225ed11516b212f42e085c722cf435c5a2515f820204c2477c57f0afa14e409844bda22a2a745ac83f516a223bc4868cc5230e12f48b3876904b2457c335518796721da4350918716ae1d2c35b86bd16962cac3a284430f36190c30751878d1216d45a291778b9614d42d444bda2ca2d5c25e91678b261e828b2c74b0f7912f65a88a9d16b20fd4477890d119e1d6436686430c5a1da425e915f8e9a164c3ce44bd8c862a745ac83f516a21b345a584bd054646b28aac74d0cd5454e221860ea22b44548418b56a22b2d0488a85c1228717245ac91398eca437a88ad115226f1d94899c5d521bd445688a85cd168a447e2da8b38a22b2a745ac83f5219d10ce21984f58d22)))) (q (q (ReplayFast.packedGroup 6 0x3e431a822c942725bc72a804d1c9e012c71c90551cb604e41b3804d1c9e00bc01680f908de18d66ff804d1c9e012c71c86350e3a1d3c341874d26e6393471b854b0c16284a4b7c04d1c9e012c71c90551cb60d9c0ab813501f21d3c341878f0e9a37fc7268e3f218a18de71b831b0c1625ba1b3c04b1c7201347278c6b18d24de40ab856f09160d9c09a802f261a18dc237436780a20db41b383610f3618cc8d4537d895e13e29bcd3791c6a054c0258e39009a393c6358c6926fa4dfc31b930d02614dfe0258e39009a393c6358c69241a00bc0168103045a15ec042846ea6fb4de471a8153009638e40268e4f18d631a41b4836d06ce0d84863857b02650ade15b82eaa6f3012c71c804d1c9e31ac634937d0af64de49bf836906c239242088e3ea6ff01347278c6926fa31ac0258e390c6e4c3409c857b8aea15ec39d537d809638e49be804d1c9e0d9c0f3937504594df6125824d26f738ec20d8e3ea6f3012c71c804d1c9e4dec82a937902aa1e829bdc36d06c21e729bcc13520aa00b43d09377849a08b29bac6330c6e1e62961d0c1258604c2861c15121854dce10590c504aa18ea9b8c30b04e20ea28ebc64123ae18e29b7c6b9089e18929b6c6c105394dae07180eb09a54da63be93678f121cea9b2c0db09794d8e25485aca2071ce488153618a5e16829afc75d21e54d76016820aa6b71b4432d8700a6b31dac1b8470ba3e21f22384c70b0d0a1c229abc6b30a3e1c029aac15302654bce12092f29eb33cf47ac840f1e894d4e0aa8136a6a3240445d86e8a20716c425a9102a69f11b43b9857c9af31d6c6bc534d8ff21eea826c5a32099491e3b59246a6971aec14d52478f6a491a9a4d159122243ca3f0c7e10f7d4d1e1ef90f2a68b172c8dd5343860603f41a15341a1e64cfe33d839aa67b0c141d4533ba3fa1144216857ca0f71164249907aa673173c3ec53378926116299ac16b2667049c75b4cfd99fa107a998c2fd0e754cbe32182d10dd54cb60ef8228a657143c89f507787e641da994c72d06794c9e10486bb052d22f645e88dea64b0c0c08c833ea6470a7c14d81fd04d600ca990c6450c1d4c7e395879e965709a4595531d8ed60e24824531b8e860ee43dd5319a1f21f2249ac933126a4814558521f8d76487a916c7b524594c5e1b290d8a62b19a40348086a6271e2c3bf873aa6230aac109530f863607ba986c10502061cea985c4a50dc64bba964c15725914c262a580f102294c1e342869109a5488e911866a89b3136434484d0a60b0c041838392a6070c2c13883aea60311cc215811325da111210ac62904294bfe40582130542030230bc03701a21fda265c6170996114a97ec68b0d3a135297dc15f01b6441297cc33302394bde3aa862489f7152c215844489eb13d427d484f9006213c16d52f587c60f541ed8b1ea5e7012c01d81db22fa085440588330fee19340f84887888a221c40a5143892e12540428083228549a60409268a5e31a1434884d4a5df1b048e552ed910e2092975c18f05314ba63739044a2fb00ec324864522f94b9e23c8804a5cb02141755121a10e4484971c6a50e860eec3dd52e185fa4a8a96fc7750dba089c31d52dd8d121a7414b47538ea61f1296dc23f007601240a0913ca5b30524078855702514b5e25284d4a5ab1b0426b52d388b21144012866512754b46083873aa59f03c4089482383c6082a409c61b0415018e031806100ca07bc41d882310264b3608892cb8012028a964c56f02654b1e3a68620a58b0d8c1ac873aa5870d9c39d52c19076204a95fd26d02254af630e8454a57703cc08952b98012029295bc83b10454ad6216910b0cb21152959c80d102d4ac604580baa2a341448489150a55f1cdc39483728e231c4438b92ada1e64aae832839aa553094410552a7a23249ca952c2ef06f20c7a951c76b06dd441602291049153120406a88a8a543187422c529f817a101294ecb7b076e2fea94dd1a70c1d142638a839a8a07140c0308508a5330d6c15f8406a52f1b3c12f8922a52b35c468686291b0d4a4e2a48112994f037415c8ca7012d4a4641d8802a51f0d7409b528d8a5e14a45f0528b8eb2444c87e88e2a513042c019528784be0aba942c0910181442e243910aa507076c0f75281808a00fc269527f86b60acc4c9527d85fe2b4283fc7b5060a41fa93dc2690759499e1829266a4f3054c09b52778db6089432052758222207441452738db61a7a714c1b31c51498e1ee9262a4e309bc917526f848244f22aec5290ab91aae3559232a4db2044410526b85e20ed41ce526980f60baa933c3f704de0ec2932c4350a7d498e093876324ad471e1e391c6a47b1dac91e52618eb61f3292fc22706e949760808132a4b70c141fc9252a4b309a41d8525786f20bbc1a8525587124902929c26907860ea2928c12706a1493e1db892ca49b1ce45685247860a1cea91ec74f247922d645a87fb22b2243c923505d8d9e4172925c6db0ee611b431c48c187e62302924c68107410fd61fa87cca48f0fbc3e787cd0cf61c541d0524387ea490a922c3b91095490e36787cea4830bf47b4523f8ea61efa472c7710dc2239291ec3890f3948ee17e8389067948e6132829aa46f09941655235819a02a2919c4430c2948c61048342a4330f0417f868f243148be1e090b2a4330f0490c522d85fe) (ReplayFast.packedGroup 6 0x182c0ed81f0a973021403f86e30daa0baaa5bc68909f152d62c9857ea9671b8c27b52a189264a82a58c61d04154a4e0798149252552be0a78804888b053c2c74007807a220c4028007088952b606e84bca9571a4c34e84fca9532034a3754a78d0a1a4c14b54a5808a03942668087004a114a84dc2592135528e1808032a94303940ce4179991605e4019517f82a645faa4fc47b0a8a13044b7c96f088944263f19108a3831ed48e0549d95a242e4a4dc17302de43eaa4cc2d50dd50b36391872b0f390b1616686930589525e36482aea92b196496f46378d6e18daa49d0771062244484e54898b925222a46c153291a04cc29e85a8a92307fc0f444d189a2135435c9054a91f0c1443753218d464c82a46c15329174fd492e85aea913230483b882f121d521e352931aa25b44b4748548584be23caa20c42b28814b3e09e92cea90743049fa873aa90315dc099487f90fe50baa3fc15506ba04c2a3ec451289e10bc279547b81a25192a3cc825115e163aa3bc80d286d51d63058bce916f22dc3285473a84611ba968c10925a151c6262946f81160314052546d8d721882a35c1db042551a624a8086a8cf122c0435465811a0294a31c81528c32274282545fa27a22ac2c6545d896e02923bdc7870ef64c32a2cc4b708a14c062609300853f1264a2c4295852a1a2c14f427d84fa1a7aa2dc88908b951660b0941292df25bc2c554578c6608b2a2ac49308a9514e246846ea8a3016c105461b8e9e186a214c02f085204cc2a8845ca89f10b42438450a82f0344a0b5437811a029243fc899112e21fc4069437289b11d422e544b84b6021aa24c24d0725511e34484fca88b1984357870286d74c34099436586ca0dac39d46558fc61952a21c4c1088951062ac845ca87f03e4099543d86be0d5439d543b84aa42c2a1cc4c7088a50de00680a4a5cf0134973543580320084043543383c60c3aa18c017003e021a19ac33506521ceaa17c4750a094b3640692cca85b131c052542b885e114a95cc899112e207c40692b9022150a6194820a866f047419583370e75509e28c893aa84b442ca11c6db0c7550862b59414a83f187422952bd89264af2a0ec36901fd201e01c8806a83700e40a48481100d5066215862908bd505e26180a4a72f1ad49cb541582ae4972a09c03f01c2021a274c4df09d21a7aa08c6df0fbd503e27a84a509e64bc4a06c6e32509502e1da884b87aa212aa04c75d07be0de48b690f2a80f10c422b54059a063052a01c6af1b154c06079854d26014b0605392c125055006079831b0221186e30d90c4a7ff055c2b58132a7fb00c40168455010604729fdc03104154fe607993f7829215249bcd37902254fd62b9810502654fce08090d8a7e308ac01480c083e708d40ed81f2a13703ac84d4f659eca236c1b8822c9a2f4fbc68b841b1a554fbe20b84191a294fb620b840d1a594fae04a90faa7c31a5c9f053e98712487a9f3c05100a64aba9f2c0dd05d60ae415a92a2a7874f0c6748d2b063a31da9f1c0c718c1477635f872123b94f8614e93c905354f7e3738cd8a7bb31bc0a48cdaa7b7130c06880a8a7b30c640a38110a7af042c87d53c1a77a35a423d8d7ea36b4f048da8cf8a7ab0c7494153d3829a051464153d19042044a9e7c0d925094f3606693cb811a028a9e4c6010c0e4aa29e3c0d7019231829e2c31d15e54f0e9e18c79062e31c29e1c319063633aa9e0c24104763392948d29103ed4efe01e803b19e14ef6241847f1ac54eee0ed917890e3207c43853b5a76a20029dcc0cd01aa30fa9dbc8051002203c966c81d25994ed640e8116a76700e401e8c7ca763037415c82eaa75f1a3434a84f2a71f0ccc90f4d0f8dce4e3a67fccff1a4a08dc6874cff848a08ec67f45678916159a9d6c6fd23b54eae63f855718d94ea607984bea74f31ec2a58d4ea43f1804303921ea74b182c66953a3809a012464e53a18e521cd42c184e10b014e7e2a68af2a73b1804303825504154e6e6b5854b1b114e66669854b19b54e5e1748706a72b18043028454a09f01cc03e80e501d6413a9c9c6010c06476c8d58d72916f22dc40145678c0618142b3846ea7230394383538f854e213a9c6d06307354e2e2478452a7130d246474a138082284a9c3ccf9190e0c6c699538587ae33429c1c6010c062f9c5f7864517d54e06484906307394dfe300860300e201bc33553739a66106c69251718e521c8424b91709ed71ca43908f6aa43f094c1054d7399c234d420d8d26994735cc6c285571945432612d8392942703ec04990fa92c71804301878b8106020433546378ea21f1231ac17502e200ca1b3c755243d016602480591c290456864858a80b71aec840405986ce1d3c0258e3900b20d8471f8367009a393c8618dff00b63954341874d0f16393486286371cb5016e8618dff009638e402c83611c7e0d9c08a854b00b6393208ac04b1c72258c18d8e370e9a431202dc367009a1a0c727405986ce013472780590d06393202cd3731bfe013472786350ade39542a88367009638e42a5805912c6284c30490c51c6e182c18d8e5b0f1a38fa02cc54b0aa2001402c805b062204549bcc825115e162a9b9c3670e9e430a82ac42d08a9284e003805900b6162c223896f910a22aa31ac367009638e40268e4f20aa396c4b78e551426020c0428135005a)) (q (ReplayFast.packedGroup 6 0x2d6c1798763298208348c2556d8fd62b32ab5c7eb172d0e7e1ea825f073d4bf61e480b525fa422a8c3c3d3230d55a60cf8350a71b14d439d533f883e4cfc43b86752719559e1848032a67f107c43d88771176418c99f86eaa9f31b8c25785cd2a0a09b4a7c55658342108a31fc7750c7d558e37184af0d3d558622a84d89ea71dd411383729bab105420d8f529ba737542608dd2aabf1d7c8c550e9855a43a431654fb90d642448688875055a107c106837706dd026e05a809d013533f612f82d519fa0e6a3b6c30129f51b6636c876d0c75557607d811caab71244228555983fe0a5aaabc3c90d8202d446484dd0332066c10481fd0bde04648fa84d9094e12ac0388454813b0f240ea811b1bf1026e360869325e24db426e9556803f1b0400f809b013a4db4aabc203214138ce7bb8e3303823b1aa7dc26729f55556344869d0539550e2529542aaa710c4aa6555189b2121c2685523aa4605f2aa5c043007e0a52823c6e107fa411a97bd2f72a961882aa7c51d08a9553690483672a97124c22855498d4e1a8c5df55478a1e4b5aa9fc02f02f948c63aa9230a0b34b7c6114ed3a0b641645684ebf87b6108a737c185053939760fe829c9c871f94a9f4e3d830a0ccc14a4e2b9c56070475f4e2f9d8607047174e279c4e3aec0e08f509c4b0404a3f4a9f96ae0b5454f4e079c4a3b740d78e069c4b06ac0d38e429c0b38147a48eb903823892702ce3d1da606bc7024df9816a0672438ce5d1cde07046fc43bd90e20ef2aa2c3bf0f81550e28784f8aa8316ac2d687390d3a0eba747c54d1d1d54fe3f583c315262a449028c1529ce340aa9ec1cf033954ee3b48580a5674acc9584e838a9a3a0aa9cd47f0262046c19f55378d0a1a44267485386f24a94429841eaa6b10bc22b553389221152a98c6c90dd554be3b3863aa91f0fdca475461885e1142347c68f07553edea3080669cef39dc7d085490f2a3eda429c85310ed22de24188b6aa5b057408e514b841a452aa95c645184554a627f84d89b1f1a4c34b869d1b1d497e3ba925ea9f353e42d4409d813a024c26a5527886e14faa92c4d909aa0114255487f898a21faa91c02b0a7d54863d5852b11d544be1f285c9225d547e1ef935eaa3b0f942e387ccaa370f942e387ce9adb1ad4383485d84be0bcc108834f055a434442e48cd8da21c144668d6ca6531c7499451c984ce4722a8cc2fd03fa5432a8bc1550265545636e82c7265e18eaa89c6430dd5544613790b2a12b0bcc0b5852f212a461a8e2c5d32389543e3ae9051212243cc33d9148aa1b09b411081e8aa171aa439f8610aa131d3c19f811b0ece24ec043865d0f3d541e210834d833e0d32a49c6c929255416a8086350b5616b429e9503896a00caa80c53b096616a296ac4a9016a4b52a7fc26905fe23240fe8269224a2324360825105d6010c03591612939475e018843523ad53f613782ff044653ee0fe81e8a9f31cd434f50a18a424282a7bc119032d53cea7994f58e7216a2a79c5ad0b521c8c29d833d03fa18d2a78c6b529bb09a414b48d38422234ca6e514f876e097c462914f229153be3f287650fb5453636e92df044e190c8a654ed876e1eec47c909107b21d748a4867b23e1533647c867b299953ae134933ca9d3099435a869ea0f3171c0b587cf0f9a19ec33c871320f1450616a9140a9cf143c86b54e58d9a1914a4954e38f7643ac46053458a6a4d12a70c305075d4aa6360936d25520a6a43ec6cf05aa21f43e748fd8f861a2447e51f1a3e243ca8cac5232329455e3b0821122ae5372a6fd31b229e4912a6ec6451289536e1828ad0a2fb192c8be53158cce4c52969c49125a54a9e30192a6a4531ed49144d958bfe365285dc6032175535634c94d4a9a31a94a68496f88fa25ba43fc0d110fd4b0611a92c0866f056c19b48a9829a22a28cbc7b5232d46a602a91a8a1bb1d7486e54cf876a533a9b7c3c926dd52662408504a9271a94a4c50778b92524a388c5c920ed19de33b87108e4f171c39351d78db2475a9afc6c726bd11162428444a94b123ca52517f80a245faa00c1472801506623f9418a7ab08d49ea51838d6a460aa6cc14502254bee12d92fa89f711dc27d530982864c2210ac23b04294c3e11f930e96570f0459552b589264ad2a58c2552961132e24b84ca8ea70f343a9481384aa204aa14c2532851535e0a8943ea83f124ca0f5457849e515a941c2352505413e343904ea7c31a1c9f052f982b64be2970c38925c14c5e0819316a4ef1dd493b52b1818a4ac2947c155251d23c63ac88f091c71d6447148db8496236a2b0c4310ac1503606c940ca65b09249964059808e016282ac48720a94d262489394a4131d5490450dd87d64d2486e51d78eda475aa6ad2d1013a05f2a69c3b505aa533a71ec1a7035638f21fcc3f92679528e18194a2a2c312ac8b0816f075d53468f8935ea6f30b54a04516382924de2842c0b50c0212a484284d70d3e05c40ba844f22c5533e1ea8cfd281548e61709238a2131d9488454cda1220e6a9b7c755041223249b7826b04ce00cc1818119068518de1e78636a47f0f2c91f54cba89e18e28e3c7e9238d532633686752559531e3ba8640a98b196492554c38cc20d9a8b5c25722d553064758859069d03fe1ad80fea8db1144a368454a97f1b8c25e54bd8092050c40254bb8476) (q (ReplayFast.packedGroup 6 0x23e48488901198a47a493582ed1eca1bcc69c83890ed60f2455a92551f6646e408d943f03d60dcc7a98053003e2f045e286452a1534e62c9934513fe464a55ac951056e2ad25fec37d263e0e543f2840329fe0df408783b70e821a943dd88f92122240c3fe890121a24a1ca8487e52a26059c8358d3904ca3d94178839b0cf654343a086a50f76240c3fe88ff10b6215448088bb0f4e0de48438321033e150ca838351243608343ab87632a2a2ff27b2c97d12fe0adc5764d39821e1d04352837d076e1eec47f87e50f4e09941e495571a722cbc5d882f31ec9544e1db91872a1b26744d082b7165d542608787e5129e254415b85b915694c7e08787e5263e16e4a738bbaa7fb1b9c810536785a20a621bec37d10124ff247bc4af0b590df647b87e506fa0f449fe83dd163e0f8455589cd139605c40ba90fb26ce1734a8253678ed61ecc183822120964a8c29a9366a7fb23dc3f28b85263f16d408748f791ee0df2895c76b0e9e0e243cf48f787a223dc2e6912a91ef1f941e8810f078653ac2da83dd16910df63f288f706fa043c2da85cd1709410e391931e9bf30bfc82148f7a9fe0df42f387e51bf209a41e1817711ee4c0c0cc8ad1095212d4259803f061a27fc0194df9a9fe0df42f185e7021e1f9413485b514c229745dd91f5078602d48b095551bf213640fe81ff27f953fe2dc810ea9f71b8c27c52518ec64942a7ac407245d4e9e37684830a09484e9d38d54803f0f2400f4d038ece18e2469c4072a891f06392872d0f3d0df608787e50e8216e42da837d1a06484c46987c107ee44aa909cb85158646ee18283f724a5340e1be8d030d920b54150876b0d4a53d43dd8901120622ec3fe86ed083e108c27f8377039e17cc2c9921323764d8c39c8177282a10141b85213a4262daa681c6c905aa0a843528b851776296c52f8d030f76240448188bb0ffa524c376841f0846120c12380d502963eda681ca6107660eec6818b0286fb0df4a7d92130f81234e55588d3156953ee3528b8516922b0c5dd94fb0f76240c3fe8a5d14c20f0c892801f05a22c0c1bc841ea9f7297453083b30776007c581437d85420df4203912b0f8153d61d988570f832dac4e589cd056d0df636482d505421a945c28b4914b6297c3e087bb1202240c45d87fd29261bb420f8423090603541bd837d1f6d1f061d983bb1606101c3e04f658a523d92a69c3790641530602980550c814cfe34e8298a50f0b54364839f2aca4a1a91dd47f0b01484e1e18856a10b05dc93e505987864812806c1df06e53f560ef822a9c870f049024d03813653fa469c17726c5215e0bb95408a4303cc088410f8fda043a15bc4a90f661b0405a92d523ea178c290851d23765414a8084550e461ce413381ff210a0a6431081e904b20ada34cc16b07ae49aa087c7e510ae539c087444b8bc61474a808454803f02d404e874f04ca555c84588c9003e0b7416f81fd2142021c8fa84d908961a6434a91010956528c39d877d264921e62ff955e90af1fac612410f8fd6234c3f28b131796340c60a810f0f66390c3f2956b1faa2a4c54888570e9241648a988bf21220f5c43c48c7860e543243cd26b10a7059c404c4af0b9a16b2087c7e516262d6c1bc8e432ad60f4c6818c1517963f5415083b505e21d2435387ad1012214c20f933f10f621e443b88bb10aa418c190926b2292043c0b3867b0cfe41ac3768c030a0214a43b192f3298120263f28b131a0630543f287b31c8655ac5e58fd515262a444048857983a1aeca7c48098fca2d6c1bc8e432ad60f4c5e58fd5076a0bc43a487ad0bfa110c8069153117e231c848885724d60c840b3854320d620243b18c02a01b2a4c54886430dce191461187670dba18ec31c8223289e541420185e32019340e3f28d02a2af00bc0188848a0b3190c32290589fab0ed456683d504be0b5436494d328160de45ad876b0b66101460a94fb1f4312bc2e694f49ecb1d8c8c548d38fd61f945e58a931522390cab585b3182a234c7d08c1d07ae3d927d0c2650792484a7b2c3c90e9e2a4c5488fa104ca0f245498a911faa0b7416f893b2326300c8ab8b5b0ed649541c482fd2a323ecc08c811b2a120a140998f6506e5455e3d682f322ad464e3d9874f0ed214d483585cb22ee16040ba95010afa1a54a51857aa2af1d142fe85290ec623ac42c92509fab55bcab848d38fca390cab5956d179616cc60a83c90e9e2a4c5488acd07aa234c7d0c377264a55cc73bc4b50966528c01981fd0679234e56686c90792234c1b382090cb23ecc6118b5b23262172469cacd07922f2c60e84431cee49a446983891f66080c175807f080a11647ea48d38d92097c5ad88d318461d9c7d08c030b2614d483585cb0b0205c40984fa184be1b244698c230e8a1a9c29486db1f4139de3d984051a3239da7d9c74f24753e862fe86c90f5a0bcc8ab8763184653048c58767041a2384a89863a9cef39dc7d98fa10232501c3be8336a4270d9c10493270f26198c33282df24260ceaab6c7eb0fca0b54ab682d11c8655ac5e585b3182a55c4344957507ae55baabac3c915262a441bb95738b9a53caab8c7b315262a44a7c556f8f660f241329327183a1d143a78a9315221a14343868922ee300c294956f0ed60e2417e94f3067a1cec2f382910b460662ab7c3c904ca4c9c60e85fd0f5a) (ReplayFast.packedGroup 6 0x23c2b08c48908dd583e3ad85c90fa15836294875b0ced582e3ac87d0ac130894a6351f78a5647dab03c2f10e9219dab02c0dd05d522ce2fe86a911662312955c0b1052934de39f94ec9247248c69b870f255534de879870d1245219635287ba87cf0f9c43282111a6e0ab2b01cedf034e3912b00c3dd210d57fe66286aaa99b024c019538d8f664e32a64c3d92992565ca6687baabfb1d3c021804106813fc6744854d1fe157ee02593baa1db1b0487652398d6a48e2afccf53080957de7e0860b1ef957d62ea801f21bd57ce2dc8b28abe30edc1ec91f0abdf171c2e48bccabcf1b5427955d1847e542a7b6cf6d0bd217ac7bc4f6da08217b47b64b17962a16e458b55bf82ce4862acec3b70d6514261ec8508a1d743ac3e752778ee611b49009277025e4462aacc75b268114263e787cd0cf614225b9c7e716e5553e3ae87d0a4eb03c409e9274a52f1b1c3e7515b82ce16825c8c6452b392e3e3ae9570971b0edc94b4b7f876e41e204dc6c10136553a234c4690b0d239e473949296f702d436095be96e71b4c99c4b658b8e408a553c74d0da61d948ad46b38d662e3c4dec7eb21051f263b295648d672a9c1d995f1171a1a94af78b7b172257442e4875b2bce2d945b985b516fe1acc3e4890d117626ec4de920325aa1b0427f85e30a3a1bb4a80950505a211541339558abe3579c5b28b730b6a50fc5bf4aa7abde2dec5c895d10b921d6caf38b6516e616d45bf86b30e821c2c352943f17191ace3d989bb137a1b1c3678b8d154e1acca7c444ba4064b549b7844a97232dcc2da8b7f0b9a44dc5c889bb137a57bc5bd85c916e616d45bf95e716ca5414a8084a907ca408c20284030d8202d446381ff1a7157beaf38b65268a2dfc2da8b72abdb13ccaf5c48b08dd57a6110826d058d579e2dc8b72a88b1da43cf515b8d5e1984a22910d0c3e1c048ad879aabcb49b496755e3812a05f2a25c4972895578672c81a71df5577e35887e922c921f61f1887cabbb09b4a4c55db85de1d2447555d982c2021c245849509e9575e3219152abab1d749a355d388ca13d2ae8c01f16e51dbe3b787e521bd4eee11a93baab9f04dc09887692619573618683b0ab97104c7ec55c98ada13d2ae3c8ff0f7557160bb8808a3c309bc8f0556381e2201a993c26505c20f24993507987de41e28c1c2e7230548ce3a29232a9331eccab151cb81965262355c7450d5518be3ac862e8f5f1ebc8e551538e8a454aaa4c6a52a914bee02792faa853078ca1455c3828a201a8d9c5cf0d0a1a248d99338ab8316d42dc8bb6a25302d489455bf8a3e135426c92f1094e51549ab55bd87d20e82addc52b0a522fdaadcc6b72a11567636286e8a9d31ad4a748265120a0b8488b87030e0e567496e55a584be0e6a3b9c7732b4956de1da831eab6b10b42295249a0c6441c92455b38daa13daad8c6c70dd142d63d986030dba42d2997c367265e4c9a924d2490b4156563d79594ab5f16cc51455ad824e2fd291fc6bf247d41e638c906520f156ae2e48bf490db4564488886d0ff614bc2e187d10cf21682ad4c2652309569e34e82c8ab4b11b42c355a381ae2002ad0c5cd0bed55c617983eb2ae1567e13282c884eb09d4142869eab3b09548ca559b81f654b2a42c6cf2909566635c84ab2b3200ca9a5c269269504d60a88134ab33113c2675597a99247c2acac6e32395564e0109592a9a31b1ca6848458d662112ac9c06d023956462348438a1974204a2790caa307094ca539182ab1f4c3409c558d84ca4c9a9f9c77308da4d3c9f98586ab1742346bc46398eea18e2ac4c2f1064535266a48614a55b0fb4367825f2559561e29a907eab0b1a4c14d558385e219daa81d5012a0616a2ac0c6b5053518be365862eaaff065c0ce809302f955f6182957b82ee2b42ab3c3072acd55e61ec9060896b037c25e44b38d3a12cc25a84dd006555de24784f2aaeb010c0208342a9971764a08534187c64d0232bc6d10cae532c840557385fe05dc34746778f5219daab8d4c929d91c5e3d690630e2d4d0636790f28e371b1c35291f08cff21a433f46778cee1c6c8c591590cff242c9a046778cfe19daab7c3c1291d55b672281af1ea955ae8038ff50a963a2aa74c6d729d14b9603f92e4aacb176486f555fa01239140e08ede8e2f1c5c475486f85fe0f04437555784ca422a86bc51121ad553e1e482ff04d2527446481fd22c154c61e3948e87f309a41fc551984ca2322437c3fb10dd54563519286aa270bf408d8387067d472e35f91dd23954a1e16a9530a37f124422c48e787aa237c46e88e720c646fc3fe9286aa1b0b5436486ecaa1301140218624aa0f124c99d54ff8162067200fc7ed003d50fe28f9202a6cf0bf41be531f82b6047290dc17704de37e28cbc12f0a72042a8c9c6d7080d426630581f0903f207c44c4f65880e494a15bc2a1080d043e2dc85b51775007e00f87e529fe2f2415b810e9a731354aa784d6856f2a2c54682b68ce30edc3d383d305e61d8c33890990f752ff6242945e821f007c08787e50b6a304a5e2c6c1016a4d9a5e0c7690e9e0bfc8cb8df88c731b6c31c437d879246e200fc37d07ae007a55ac7410f4e2ad200fd31f021e1d04352837d076e1eec48187fd11f2424448090d10fca4a1c5fe94ff10a6007a55ac52910f11c5e33f87170735007e35283b70f76))))) (q (q (q (ReplayFast.packedGroup 6 0xc6c63d40ab8e521c84689879f273a02ac1e487212a2502ae0f687290e42344c3ce879f0df6199c9ce804327ce1cdc1e4833f023202aa689d04f03da1ca43908d1300864f9c394868d0d0e1c8433386690f224e5c38380871f1e4fba827c1ed0df217ac82746f98e521c843cf86f90f39413e0f6842720e21ca4390904f0f361bfc9b9507199be413e37e86f91ae5109e0f687290e42190c2138d138fda1e6a5dec3c9067d29c60218251177908ae125822a939b180c302856f08dd146e672860b1a0d08ae170822a8a2b1ca439b82e105ce0a1c46b8c1d06dd02ae87d86870c0a4c8c0559070884f1a1c21393e91a26146c34b89cd0a2a00fc14c49cd8d2e1a1c46283b3052d1456213838927d223e484885150d0e1a3434b897f222e2544a0590f11399145628a86430d0e07b4346842707121c148278e9c8a2b07b434686870c86109c28a87048a37190c34381ed0d1a109c382860114de29c428d8b8b8a2a3a7228dc51b03d9249624793948c8f18045388a6f0d1a1a5439b8687076e52745c5442785a20ddc68981ed0dca1a5430086870c060e24b249641008a00d4492897d00d229bc53e83bb0f2a1bfc32388c52502240c51689fd0ffa110c2138d651152358ab24c7290e6e18044bf8a711bb20eec1e888ed91da2312b20c1ed0c861fb4a46552ba9360ebaa46c68d0d0e1c048b880eb1d39344e3218cf983da1ca434686870e422a4c5488cf90e021c0c74b879b22e203ac68953ef8e521cdc301860706e2236c95753a5a74a331a67cc7ed03d9307634b868705320b842024a2faa563072434c0f9012243ea3afc6070c0a59020f6c6010c064fbc0f691db0f2e1e4c24b84931b1235ac6c086950a8a47d4b24462b8d0e1c843de41eda7de0e349f4838907160ddc43487290e42593ca4687990fd6007c351868d0d2e1a1c301938317e228b45188af9145e2fac5158cf91b0e0eec39f92e30d8a07b448088ff198a233c45d88550c1e539437486eb087611f455e84ff05a20b6414c875f0c5a18ac106845b0592126c06c80868ebf1c543af832102920452a46c795291a364ab27c38b0e521a3434a87370e5e1804301872114de29c460c8be7003e364c89385990b2624ec8d48d770c52344446b8519017a13dab26c2f107720c7ab25cc750a96346aa46d3e919f6182c9a48d6aa7df58b4a4693ef0c06181439487210f3a164ca29964b0d1a1a546b985e109e5592e39487210f3a12642f59392a7df47749f756478c02180cb21c07f00fa19aa9f7d645068e21a4b16948d2c8e590c36286012c5a5234434801f17ce007c35286430d2a1a5c343873f27de22e4a85860f03d610ec14b83b310ca240445d86e909fe133cb24c4c117494fbe34b87370d0e1c8447f88c5076610549f78297053633349ce818b067d591e301801f17d5590eb219645803e2fc2b21c6c51a2a180c30087911a42190c34b86870d4a1bac47088df1172439c3fc9645092e19ac12a829707662194386862b08ee590ab22c6430d8a1a9437588df0ff2238445c8d150f22348468f84812c87053c3008643003e4b8c2c788ad10c60e0c11f950b17cd523630186012c5a1a3434a82592356523424b848d09ed590631a88d8ac774dcc66f56378dce349ab16c7290d1a1a5439b872f0c061c843cd879f2c5a16642f485df235213cab17d49d080958b639487212b77164c3cf548d81ba0bac9efc7290e6e0ae415a836e9a2f345c6678ccd082a332a610ccdf27be332a588c3c1067921a65458869172a2a3434686950e6e1a1ca4e48698c02306c3018c210e521a5439b87210f5a58ec588874705e258fcae3962d0f3a0dbc1b9849907a24e4cb17859324d62fbc600948d2b7621e44344b11ac762c44b1f95c78e521c843cd4b119622571cb1d87370e4258dc1a0964109321e440c69392ac831ca4b1d87212c7e1e72b1bc6010c86306c39b8721067247748478c24ab8f58ecb1b860118361cdc390833d03d6590432191dd184a1aa439f950b1172571ab20c7212c761ca43cd963f803e2fbab1dd63b071a477412b8c25151a2a2c34a86070c0a590431a8c13151a2a2cb1f5641951a2a2c34a87350b5e304cb1fc5b7179258f685091f4ac7758e49f486950e6a1a5c34391dd0532309405a81890b5e2f242db8c12ac730e24b1c5637876e58dab1cc6970d0e487c14b5637a3ba3092b1ad325015a43eab19c79d093246aa9f5c10127d558c62b784f2ac5f059c0b588d9182558b639486010c061c84127879d2c5712643355629803e4e0a68ccd2d1a32106c66855758db611b4a63522d8e9e55d4916516f892a45ba87ed14721fa18bab13c3e305aa3eeaa5bc685296d589635d8659258d511e1988392a6731d943f29338936b199c3348086935b26b44da8055009e1fac3a587bd23bf1a14a2349ad809e01544da89ad0a1e13d24d6c9c7134f269c2dc89ac936b177c2e689b5135a16d42d989c723be269ab11c6db0ece5302b10c48b092a13caac3c65b1a0550ee021943aa7e71d741ef8e6aa3ff41ac29a93f323fe561ab0fc50f09b1587625085a0ac3710642098feea44303e4910546780aa519ab0cc53527e5585e0aa925c87cf1b341f349238d9e248a436c75b10d9585628985f2abff57fc486435387d20d4a2e7c5cf2a090e862e1852f10da49241d089090cf61f42b09d11321fa) (ReplayFast.packedGroup 6 0x2b3260cc22b0e6e57f4390833f01f643ec0558603067a429460c5173a7123322611c22b0e6e57f4390833f01f643ec0558603067a42941db8c19812a02ac346869729362aac20182ce961b0cf419f90a524423402546c0ab0c06181c1508231151a1004682821127222c3469d83b723ba308a586c6030c0e02ac1508231151a10046828211045634b41bc8b0d18320f346114c198c0602ac30382a104622a342008d050c02084460c914f27212a3639b8ad10c06181c05582a1046245cc15080ab0c062a341088a7d29354e5634b8737080e0ec2680cc97069234029c8c6b304222aaa4dccd11137235729c1c083010a0e4a9b9ccd719bf33243148cdea287180434a860523ea115a115d143045545ce2038d04a2871a543008605272a115c24791f49a7315142a68c8294ff11fc2428d648c8f180c30393768457191c3f6822a8e0735843058cf2845729fc11586870c8e1a3438182810e0203ac12b80ab0e52450c300912702c6414c8b94c1b8726095c14b4b9592fa0edc9b94ac7987631042a58c2a94ff191c3f68a7f0456449a53fc79502c62b1c323822b01561ca434686870c06181c30287210e021c0c3df914304ae03ac1169435286201a4019946714fe34443148d76958f08ac32387ed1b252a364d08a7f04222542323cac7243e0c44199822b0c8e35a46438d930f2a361c23e81490a9651e408b4647958e477490f832f0086180c5469629172a352c1db86470c8a29fc41a86b2972b18043018a2e951b2b1c021921f065e180412991dd1a724e0c19986950d2e1a1c5468c1b184a20d42218b9517920e441db908b016a134c9c8936b28d134e6b148d6a958f2b1c11591dd0f2a58a434a86010d0e18146b48d870a8a28c45168bf10ebe2f842db8ba5016a34e2991d39918dd414e6c98d6b0c1633ea563cac70c0602ac3038257045a08ac39487370e5e180439091270b32164c8d48d931ad633ec6888d770c52182c60c4cb5a74a337a563c22b01561ca434686970c021a1c3018d931ad633ec693860b14de306c60c86e705aa449c6c08ac702c6450c82990b71a220b2431484e51aed08ae05586010c06096c3cb87930456258c8ed849707264c8c65a8333275a1cdc39090a90bf54eb634b8687053932d63c9932304b602ac11589630726180430191db092e4dfcb2391050f2e1cdc85792891b0235ac65a828309824bf45d253919a8a34f42a58c78a647096c055822b12c60e4c300860323b6125c9bf9647220a1e4c3cb833126460a1c65a532384564dfcb23825b12c64414055839306620cbc18887930c02180c8ed849708e21e5c303822d19f6360469393b301ae36246888c89029257ea5f5d64b1a4120d634b87372a5508ae9918aed045614563468695106908ae3c986030156181c12d822d1a22145499182e117d61e4c3cb86010c0a51541154beba6462bb4333879304b61a349cb90bc8a2b1e4c12d80ab0d2e1cdc150939100f62faca238407075214525f5c7970f26180c05586010c0a51549448beaa723180c055866704b642f49c88beb97d6084459e53918f261e5c300860528aa4a22991c79319f31a1c3294aed8c02180c24b93ac957b0554a1a947e93730a946934515a5ea3572213c79304b61ca430086030e42476c4dc851484574a2455e40aba3ba02aa0f6cc3b098a358a055c427152608ac05581ed0d1a1a1c67c879315da038c9c84cf9884e33e25c5c3b5172d109e11580ab084e07b434b873717160e240c2932327ce148c28a82871a8e0ebc570c3bb076e2b829f3c3890716056c0f6868d0d0e4f9c38280e5286a04729f3c389007e0ddc16880e32c923a729cdc03f015a046487d4b8b971608ac05581ed0c0218141c5838d294a145414394552735145634686870a2a1c125c5c22b007e02ac21381ed0d1a1a1c9918c871ad24e6c14387030e0a1e540728d870a9628c45c5539b845600fc05584271a8e0eec1db838926e71a3434a87370d0e2b844bf949ca6474c8c055822b007e07b434a87350cce062405a80b10b5e3a745308a310b6627fa991c22b26e6038c9915373ac7202aa98ac6970d0e0a5a65ac6950d0e134c6c08c471ad632d4944d39b191108ae0f680ab04564fa41c4928906ee1a5c343829905a20b849919315172e2b34a678b12a64702ac0f6868d0d2a1a1c57686fd10694c5605583890d0e1a5c9f481ed05320b441bb96490fda1a1c034948ca5130ba494050f18f2e17ea65ac4c317492bb61c68793262914563c9870684570f0c34b80ab0d0e4fa414e412b996632d420d8ca8815708ac28a80ab27ce1cdc39090f106824a2401f875f02562c4c58180b50b6e2bb2095c427015608ac28a8d1703da4f9c8789289007e181c3029387183a02c40568033025626d2944c0ab0a2a4a0634b8687053143c668b86970d0e41c60c88298991b323462781a71951307639a86970e6e1a1c303860505320644056818925111456115842703da145460e504f815a0a7260ecc1d19be1bec6704c1da0e2105c69986fb1a6914561e181ed01561452115c1ed0c06181c827822b183941c66a386fb1a95307605593e703da1ca434686950d2e1cdc343836f183a41c420284dd293941c60f682e1209d30760c7818329b63072827d04f0d0e02ac34b8296a09f02ac689c6970d0e4baa673c23f0486339a676cced1a5a)) (q (ReplayFast.packedGroup 6 0x334c2f08d6494e31e5c6b4421786ba353c1a3883f00724e445388d6918463ce410b81db19e2010c90f832f2a8a34f46998c5d019203149cb4d3380a2180c9f58cbb072e34cc3594217a622085c62e8d338c5213bc6b04a7194e20d746a78155068e012c41f825b27d233c40ed93110426317415082a50182346c00b8091286230ec2388d3310014e5e61d82831a354e4611d8d5b1ad129c60aa80510c02180c03f9391046a08dc11d8cf11a3635a453891daa723030c1ae8d4f068e012c41f8801184635a49f4879719e235940ed84812622358c06f8c5ca70f0d1c683804b105200e4394873719360dd409e80f1025249fc68d82372712359c688cd11270e31740d38cd29a234e1c66980d31002139c6b184ef1a214e262a886030c0a15542ac8d652bd635829c3c5e10bca35946b184812b4549fe34686950e6e1a1c8ce8c5d009e037415c80c1097a005c65d81b71ace1754b17519d834e07046698d6722e7179c6b5508f84ae180c303822d24fe235c1b082b51a9e326c827c1bf18b93ce6025823b1001357602580491a0e0d8464d4d5b8f2635aa69ac60104a61a3430184711a6a35a43c98aed23b64e5c6b1943b1a2134d653f93bd08f203aca338d6090bf35ac42f83770e521c842f6879e90bf039c42f82a104b235ac37d82ea9a6703440628d6318ba013c84d4a9981a2358a42fcd6b10be052c0a78cd30bda359242fca9910be34cc11c804b1a6a0a0c61d803710021fdc406880b0426002c0514d35809633c49df81db1e71217e42f83470692488464d4d338c02180c2388d6b152e340464d8d692782349623c8d6109c213946b381c118b9344623a8d6090bf0ddc19f885f0692326c63e8cf10636051c9d9804b153235ac9dd8d018c02180c2388c23152e35a2611c47114fe11e460cc9cd1ac10cfe39b872105020cfc9e4485f98fa051c11c8cf103b60c6c109880b10be0e0a5aacd650bda35aa54cc239153233c40ed8b551a3630646118cd3101626841098c9b06f2340407c810118fa32eca00882110724a0a680c3470692483464d4c239832334c4198a9919e2076c941930f062e31f40c68d3c9833105c0668d3d050e30ea5acc2b925092a6654c8d1b16ab034c067841519a630ec5a7c18f1a792a6614082831a7a30ec20b80d119a635ac2f78d62952f096437d866a951b106c68d49b9a35235824d0c2390692084a4cfc3df15310aae301860705420aac1188d06933b1a1c39087c492ff031c0698c568f971a5c343904e8f7b34040cf81a11899141e026847301ae1304283422b8f7a0f74055c0ab0456007c59e422b815608ac3e59173154108ae11587bd133a267c54b897e933f34cc2078d24933b1ef41e880ab0d1a1a5c4a882c70f962a824bfc0ab0f7a0f44301860712fe08c44dc8aa092ff08ac3de83d101561ca434686970e420b1c4a8879a8f970f843dec6870e422a343de80ab0c021f2c5a78b5b12fe267c5468c230c8623144808cc52a1607ac1158d4b1a2635ca4bfca8d01561f2c4ce89a10d0e1c841d987bf12fe2d6a4cfca8d1a961f2c055899f16b62a34315499f951a08ac39487210f362a346ad86fd0c8602ac30087cb169e1cfc35482811a0a0b444cd899f0456357469a8cfb1a2223146c0823f03b624044818cc50ffa183c211847b02960354401884304260a841e18400951b02ac30187cb16aa18045a78a8d0c86423c1d991dd16b61aa446289011176467416886fb18322d6263bcc77083631d28cec6970d0e02ac30087cb169e47745ad8a8d0c86423c1d988c512023314a8581eb05321a5439a80b5031216bc0878b3ca11f02ac3e5899d13421a1c39087c516b620d458f83b7080634ea546c0ab0f96180c5aa8601169e2a3432287ed16b12b56272919c951b02ac3e58a8d23ba2d6a546c0ab0f9618045a786a90e7e2a341d988c512023314a85860f03d64e240558601169e08ac39b8721270e423c56a5389887602ac34a86870322311426b84c7165d2a3605587cb133a26846a3897f876e20d458f47cb92fe2a343e5917385c2356e1158d2b8e52180430187212c661e6a682c6030c0e092c1164b0da2e633323e5c01f151a0b448ee87cb076618046828af917e22c345f34d0587921f2a586c37911d92a36055897f1a0a2c3454684029a0b190c54b8c229a03323c0d98c50984708acae34b958082181c302809501f600ca586c68d0d2e0b1c4a88d5a952f1fb4b14497f92fe2a361e187ca92ff2a3405587cb04561004696837907922a5a4a8c6030c0e093c11647cb92a234ec1158d2b12fe2e5458687cb10692c36055822b161a34ac4bf897d10692c3639b8d2b0c061c845864b958156100a4bfc05100a634024a8c22b0c0225445ca802100da39d44bf811d27852e564a891dd172a2a4458983b5106a2e5a5cac3bb1729306636286ea959b1cdcafe87212c69254605586030e4208ac39b833d214a2a3434686970c022b34038804f12a20b2417091ab2c592b3611587370e420cfcafe8a8d0d2e1a1c60c83af159a0edc9cd8aab05364c9404f8b790572007c6ae4acd951a30648ee822b0e6e57f4390932521f602ac301833d214a0cfc54686970d0e2b34056809f05360ae49108d2d1a0a0d2464c4c198156180c390822b0e6e0cf4852833f2bfa1a3434b868701f643ec04a8c2318320e543e28403059e) (q (ReplayFast.packedGroup 6 0x2074394873500ba0334062811119a6317407780f102be139c64d81330bd613942be440b854a0c4490f8cf1063a34f420580cd0fb7060c669440b8026203405180090fb6102a3eac2b90979102e188921f19e202ac5768d6904820aac6b28a7f0292152440342a7819e4f2a152c2a519a602ac65d8013103a17ac9498d64854b32ec1528c3b002620349e642a599760a9c15242ab809635743238d06854f0a9c5a780f3002620740888311063a487c67842a782be02ac072803f0026429c0a4813d1aca326c24a90b722fe341c12982a719e10a966698cbb0faa334c65d80ab09ce06946b340ab854a346c0558d070072012c11b82ab19a6358c20588a91aca1f6e3ca8d6a8fab068462e440ba73235aa165c4c501510aae00990a70156341c10b881d101a0aac61d818119764a4c5aa42ab814207b405442a58026429c0558d07042e20341558c5d054a30ec15bc08b01450a961558c5d054a062465d818f0342334a152c28319e202ac6838013214e0a92155c013214e02ac6838217103a013c15b8cf10556334c0a282cb007e024487d80ef050e34f416dc31d02210b2e0558d070026429c10b82b70556334c4068c3b03da48d215bc04f00262034021921f05060c4461d92cd279604f465d93eb19350aae00990a70156341c67882a7054a30ec00990a70156341c10b880d030632ec0f69436854f063c152d3d51a79085e6b180d701a2035468d8c3b19a6063c1418d3d27aa33c2055c2a71ac6093446b80ab01ae032c68d82b518b902ae055864706c2326c078813d06b6353c6ae8347007245549c48d67035245cc66940ab849a235c323835b1a9e0d8464d80ab1a360ad482740ab8c8e0d6c6a78601047a33c4862832f081634f2009c0390d1a1a5c41480130c8e09341b0835b211e0d1c6ae88d719360aac6a78d1b059604f40e18d6709ce13bc6b18d6101ae4b644008d65048a29c2009c10d0072341c02582170156326c09e9391055620040098d6301a20b6c61d401380260a8468380ab193604f49c8803900960aac40080c30d0e0a9415b8c3b019e03340628d1b19a6317412b815f009e0bac8ee80870dfe01a2152c88b092a122424b8d651ac235a42ab862908c5004e68380ab193604f49c8803900960aac4008217021a0a9461d82db0026358a16dc73701ae035468d8cd304ae0a0c0c7815f215d004e1528c3b01560aac64d8d07107e222c15b84950912125c6b28d611ad2155c10a86290026118215bc03f1a0e02ac64d813d272200e402588290556200408687290e6a1cdc39786030e420adc6b293a12352358496c834b1a9e49fc68d80d30192334c62e804f012206049eb42b79a0e02ac64d813d272200e402588290556200415b93890bba359a15bc0f1027a04a41a58d4f24fe346c06985eb19a50aae64d82a705561e5c6928d68855711c439487370e5e180c39082ab1ac90a9668380ab193604f49c8804b00721ca439b872f0c061c84152808302c6057c6b28cd3019a200415382ab88ee4e844dc42a78556358a152cd070156326c09e9391009600e41528d1b019e2004238884d0c02180c6888d670356334c16d86e51ad6476c2f793c0854b02ac64d82a5233a3172152c0ab19360a9493f8d4e854b341c0558c9b027a4e44025883f00720d2c10981db038633c46b380431a6a139c54c88008157085c40b81550156353c15282a71a360adc3ed8c3b0faa317415c80c1004e04c23edc2a71a36095c0aa8217021a1cdc1418287215d1f5640b80ab1a9e0a941538d1b0faa11c40aa82171a0e012c01c80c5026e16546b28149272d1f5615b825715790ade06e80e318ba4ac461d42a7842e055434b868d05a20a9c16481370faa341c11b82a50096213401c87db19a6051415b88008fb7055410b86970d1a0b4415382c9026e1f546838237009600e439485d10fb63594477814909ca20042408d628fb7174434686950bd658c23eac72901ae034c6b18cd309ce13942f588ee854f0a9c06180cf019230ec9428c5c856f18043018471184635a48ed86e505b50a9e68380ab1a9e055410b80390d1a356c6b48c231e7205246b28795026e101c2b590e4854b055410b8d07009600e415082a51a3608dc1538c5d0262009c06080c301b6037c6698d63028a2004155c48127821e5c6b242a5854202ac6a78217056e0a943ea8d6a854b095c68380390e521a343ec91090f2634043ca82eb1ad2359406181491e7102ae10b8d070fb60aac1528c5d1a36037412b82a107a20f6c1f182eb0caa02aa3edc3d1042e1ca434686970d0e1f6c68d82c7270e358c6b5939927361f7c6ad822b0e0a0f7c54e539b8826179c66953998dce1e4c6b453879ad6341c3ed8d1b046e012c01c87931ad2308c9c3880101a617bc6695387829234ce3ca8d648fb70f440aa82171a0e012c01c87290d1a1a5c12b938704561f6c3ef87931a0235a41c9879504761f8c6b281491002030c69982eb1ac6139c1675387a70e35aa9cbd39110014e1e12b83d102aa085c683804b107e00e430187931a0235a41c98795047635940a48801018634cc6b193872a8a3584314821907d61aca9c3c489286a04c2699c7370e4203540688cd318760a0c85442179a0e20fc1a3938706ba085c6ad8d69047634cc10981db27d233c2699cd4f0e521a343ef83e30455085e10b81450292) (ReplayFast.packedGroup 6 0x206c4108889110a146c5ec8be50b6e112228dc00508761c0ca0c851a8fbf32940d58b4a87631d7417983a0842b02444bf858309ce26e410a81a5198508564bf82830122139c27289b9018606943ed80050e521a3434b87370c0632bc6558cbd2832076c5a78629111e1f7c1d88cb70d66210c11583ed04292d3e15c80c0937325fc06189b91981160e24b85829373068c06082b91ab125fe069897f1372035468f8b4f0356139c6914b4f992a07b42738cb3034a348a5a5cc6709ce3632576d26d286d2b5623a913c957b11e489e4a9d99fe0a0c8da47d581ba1f5254ccd87048233da54bc99d09764e8a546c0f3100d1be630086030df129fe12d91048df31be43354a718e521804301872117a22f3c32287990fda2f4a055c051015526e606980cd186d2676026804b1a1124961f2840a91df2034a3848d781aa4f8a459c6010c062a5a16dccd1198e1f6c66481db01de024406c8c6f0e6a1cdc647810b0696062497f8ccf10360b6a434c25b21790ce619c939c800b001449291430009217e40880a2909f1ca4390879e909b04f4ab148298376205e2f28c428a3f1ca430086030e4217bc28f85eb23b61e722c1c6010c06160a37ec477295d160e37e91aa89770d84323448b8dca19aa205c6a90e7e232a19fcd932c6e3602155cca30556154c2aa8c9c855735c42ac8ca083df054c92e41ed80a204041534005800a31f41558cbb03da05fc66941ed83de359c0f681af18b907be1558cbb03da31740f785e12842334c0d38c9a855707bc15581ed18ba06ec6b342ab8bbe35aa0f6c1ed1936013c0028c7d172a0aaa0f6c33f1ac6013c0028c7d03de010407c90fb0112024461d81ed01a2029440a889d285e358424589cc867f07bc2f48d6a855732ec155819f19a507be1558cd3067e32ec0f781a50342359c2738c5c867f07bc1558cd3000a31f40498c5d035e359c2f18d6a83df35941558cd3000a31f46b1848101aa07bc65d8093030a317461d81ed0553518ca3741ef8556334c0f7800518fa010415441ef8556334c6b180d51aca12040a6800518fa30ec0f6808d014a07bc4078c9b2312535c2a8858c8557001463e86950e6a1a5c39b8687031605fc0c685af09ae32ec69e899d075e102c0f682ab1ad6179c6b3859f076e2d82155cbb902d62da2154c1ef0342326c62e805110d10a9639487350547014402a8582842f013c91341ef800a31f40cf81a71976024c62e40ab81f243ea049c04f1729004e30186052c21001600280131a5e0434121823f1a360cfc67840058156358c0098d2f028e001464d80f103de30ec15181111042024c41c80d7042e346c68393ef1a090a8e0098d2f06360c64678828d1a7907be0028c9b01e201240558d63002634bc0a3810d0072309c34686010d0e0344049811106220c6c18c8cf1067e43149ce8d1b1a0e4abc6b493c10e0a47741a486e7212e2d2c4278b5709760aa415188b2812703c40248d63002634bc0a380390c06181440d8821104e44f423893c108ea3584237855102520d1c1a489511a0d00160558d63002634bc0a38039054a0aac4108817000a31740238801214e024c678831b0222003c0f742a78c0e181401f94cc812702ac6b1881700720a940098d2f028e001462e804710022034155882100a2181c3028043054e0c4408880ef01e600cc65d8093187607b4a3742a78026043419f8d1b008e34bc0a380390c0243149ce8d071a1e35a2002c0ab1ac6205c1558821054a01440098d2f028e00e430088291a360014678804327d632ec079811106220c64862939d1a7a341c6b4828d1e7230ec40682a6800b0aac41080ab1ac6205c15280131a5e051c01c831b022200140079178905301440098d2f028e043419f8cf1063650040888cbb01de4fac03a94ad27be04c240bc0131a5e030c06b80cb01a2035468d8c5d1876334c42f80911a0e0ad406042ab8156358c41c82ab01ae032c10b8d1b18ba341c3edc24b056a235a155c0ab1ac60a940098d2f028e00e43948721227a01346b082ab091612343cf42ab807202ac6b182a5002634bc0a3913d009a358400286030c0a11bc4e6855127ee3592152c471090211d460c8d648157004c08687370e422ef40098d2f0816334c546840b19a60a9465d80f3002634bc0a380ab0222208441c810d067e33c430186070822353c46d92831a0d02ae1528cbb002634bc0558147021a00e439487350e6e1cbc300872106360c646788d3d00860cfc9ce8e75218a0a3468d8d691a0e30ec067804b2796203c40292e718462b546b042a58026043439b872105560a941a087db27c10a961528cd30556004c08686970d0e0cfc0c1829a8fb70a943ed42ab854a060466942a5854a03340638c3b18ba00fc02784e727d6359c0d58c9a854b004c69781470072180c30384170822106c69e8d4f1a360a040c488db19e230ec683831b03b6018cafd40ab8c02180c1198247048635a468d86fd092e19aa009cd6b054a346c0558cd301a6051415580390f2635a412280131936308c89e88ab0f2a35942a4858e8027004c40e92cf0a9234ca055c0ab081717bc6b542a5854a004c40e840b187600fc0498283031233c469e831d0302334c0a2811101de03c487d80511935102e40b840b0156004c4148cd3028a4b32414caed0e521c842f585ef0f31205e20580ab0026)))) (q (q (ReplayFast.packedGroup 6 0x411c41485c70e461a24a848045148a129450489e10886205c0dd81b71c1520a639186892a121a4402285c114de29744e5816b2a8628b44fe8443102f386c0e08eae8f8b17048238051009e01543e29093095e29842e294b514851f1602a804f0b82424c25787c50b821f7e02a805129691f162e485c7146918ce127848d0c6619aa381c4872b69161e15a824b2c09112698792b728010e5e1f283d715550b6e3b8913280bb085400287350e6e1804390844900ba323c0c58181031e31b40858c970a9a085c62680c905b632546528283192242a430593c485b7017406580c9193e160c64a405d88920854061800508761a5439a86970e6e1a1c390805d031606140c88ca90f8a16bc66783af05b6161c66c84cf01961304628821702321c0c5b4839716b23342381cccf0776194657385b515c5161e10a844900ba062c16d818519521ef43008283000a10ec0c58583196a1cdc0c2869703220ebc66786870e421f1430187db042e13949b981190d662c141dc8c1685b7112402e821503161cdc34b81910d0e1c843e287290c02180c66580c901ae314466c821709ca046466b82db262a4e3c862939d06e62c348458cdf2be62d4a16dc6970d0e0a5c39487370c02180c9c790c5273a0dcc5869373166d0176224821500ba018400285870302062463780f10a9a044c40d888905b6332c06480d718a2336427284e719ae510466e42db842a333c6378449000a10ec39b86010e420a0c16d8cc706861f7c62845878892085439a87370216085c41487350e6e042c2c384490ca2032c2f587028ca3085c62586510506315c2f593c68ca3001410b854d031e316401f87370c0e181439090a911a2314a2c3c449007e001439a87370c0e1814390858705060b6c40b810b111e063c854865118c6312c62c8c530a96234618e8965015a00ca328c7370892161c16d8817111e063c3908601050642a400280cb0e06160c3288d87190633dc6a2860b063a4e7a381c1b3197d19462248601050600149d080130b06194463893ab190e1514a3a4651800a10ec300854b0ca235d469f8cf30e064f12328c0f10ca1223e10a88298f7a32a240bc6010506001421d8721042a1cdc0c0818919b631bc6638c51199e0d0c2a587df863a032c5798cd90b0632d216dc4490506085402e805f01861cd439b82170216060425e82b905b5161e10a85871996336c63780c901ae03c46288cd909ca335c328c5570ca1161e22487350e6e060408582170b0e205c63185570fbd205e2a880cb0192347c69080130aae34723efcc5718be1f7c9e3458780c2161c0648c4b01e219446314217807e181c30282168ca30184002854b22c5161e002843b1a4231d45f5846181e2458a224c449019e03140688215000a10ec34a86870c0611842c386510bd6004c2ee8c8f18a2332c66b8cdd0b061f6c2ac84c726e6135c5d5465181a2085432845878ca21ca439a85eb0bba314427285868ca333642f68d8088c31ca439a84610ba21602230c449019e031410a80050ca220a444788d108c2205c64748d1800a180c66d8c631a4217942c187db05564a542638baa911f001421d86950d0e135a230c0cf018a085402e8061000a1804301888f18a2332c66b85830fb610ac2ab937308c22eac5fc8889088622942c5488f800a205e2f282ab102d20a6328844901a2001421d86950d0e134c64f8d6f1af6155c6bd8005102f131c2a28b988ca3112406280d1000a180c302801328a6327c6308d7b1afe13bc6be8555036e32fc0498c810a9629c2224c2151862112461e8817187e032c3288c28902f17ac3ef4651889230f432882151862205c2f68c46902f001421d8c43185a1ca439a86030c0a31042c0855528a631140db8c2f01262b1c5384651842a30c42f286508fbf4e84009465189de30fc0658c288a3715548b14449985a1ca439a845b0892146c2e085870b8230ac10a8c31000a1ca434686950e6a19442f687d90b5208ac2a695ee8ca31564002842b00ba018421d8ac71882162ca2d88a48a371124002842b185a0854618805d0876310c28d8c3f0bc22b1c62084c10aae25ba28dcc430a36139c614451b9886085461880cb0bca30fa224cc2d042a30c422485590aae146c6214449800a10ac6168449187e032c6148093185e19440db8c428ca30854618805d000a527c28dc5e11881112610a8c31089230a40bf8829185d112610a8c31185a024c61781b7102d085606680c7042a4ee46148449185a139c0d58c428893033410a897f2772160c62280c718521f6c61a84e5187a18a428d804f27d6112228dc0050c02180c0218a650c1630ca224c0cd042a30bc10a80cd018e30a49dc84e7034a310a10ac0d5042a25fc46b82871a86030c5ac840d1aa50856303897f018e180c10a844911b6316c28d81ed0346313a28dcc5b03523132224c0c7042a112462f800512fe160c633828318a6182c030805f18aa18a432888d1214e52ea224c00512fe160c063821518ce0a0c629860b002612242708c65000a1804837844903da27346278c630b3e15145ec444998ca06ac626421589ca1a1c4bf821503121c843e28005009e284c39a869509ce16a40f6803f012243ec07787db0b06180414180c70e52180c2c387df089231b46428c7118e631fc30586290ab22fe2224c05d00c20014300854d0226) (ReplayFast.packedGroup 6 0x4b521a7c21127e501d61dd91f0806b0f0caa540178d86005c020803f006a010c022807506221bcc13289052412263c46b860d0c1e265c5418a6b138a1d74a8f86c70d460bcc486890b1222331445d885b0ffa0f249b6954b067627d416883772466454c3768425069e0d443268501027e57ea307c075131e2414379874f0d86005c3a088290c1e2704a7689908c1f01d400b86f3131e1834022920904ca1b0c30788f920a2547c4c0898d076e0f2433bc0410086552c19d82d106ee23b2307c741007e010c43285b907660edc9b689a48a83010c02286b90c4911be3ae83b72ae101e68b687ce80eb241447e8541007e011403c961f00e901e62a085b90d8501d603a867f002e183c4f8864525c627b447c92df20a2547c4c240758cfe1aa43618745002e01d4039807700f216e430783bb0f76240447c88bb20a2241433b86c113e2547c4c2846f25be451c4f6467f8d521b0c3a286090b72183c1dd87bb120223e445d90510c86005c03a807300ee01e413289050cd619dc36089f10d8e547c4c2846f131119de4828265002e00fc021804505320b44315896913e118ae36386ea8c1f00fc022961f12b515063078541120a23f4361801700ea01cc03b807911ae2a0c363862b132e11bc96f86430cee24348ec46778d4600fc0228cc51176454c374952913e918ae3b386dd0d861d142fe80170eba0f7c17790f5121a242c4848cc510b654849f98a55041a42d431d95d713e9150648288fd0c1201dc03c866b0a82235c53b45418a82183e46b89768a831f142a083b50c5515063e280170eb2241436188fd0e8a235c54189c50d4619141ec82f10cee19fc45c85410c1d1f1648288fd0d8601d403b896d07261f1402080451506265c32283791d063f724b6c26f002e1b2c3ac88fd0d8601d4039803f008a01dc03c846f07ee451c4868cc5119e22eca988a830d46191487f86eb0dd2454c10682d109fe27d498382c691fb23f43d7896c91fb1ebc47e82651316235c535498b802e1b1c03a807300ee01e497186a5120223e445d90512a3e263423791470f9e262c53248d18ed64b7c7a582270f2e4b241b946c38d86235c51388d10de625843a1807700ea01cc03c846f002e09944828a210d8e1a943dd870b120223e43ac88bb20a228644c4c98b0f9d2346379896107660ee4a4789aa911f0834433484d80922132361c6c3008601144478a108d87262436189b311a226aa4d9c7c5131e289c4b083bb1189234600b803f008609944828a210d8e1a8c69b8a2711a21afc1e583b30532258416894088d8726cc2e088f920a2005c4c4875d268e005c36186c70d96288450c88670cb61fb428b87010e121a2415a84f8936723e48288017118226224c5c3d1229925fe024915492df499c1829123044e1dd48254969894a135a4b2c5fd231923f64828a6690531a8435486a52a12299a20ec1bb03663b1200ece31036e380a00ccf031c523af200bc829003a212450487e5083a26ac0b58019002e05f403a88e5026226248e29333140521263709338803b1b8499c801c8c57235c4e2401d8fca107447287650f62006400e8849131626cc8e2853f146618ac2948a550e8219c2424c7e50b6a006400b841d02fa01d447281310eca1ec400e91c50a7e18ac4cb89c5266a28ea315c01900361d2c315923f109120a646b8a2d10522a42447c74d240d20a602285b913fa4b542da8a5c8f8b0f1446847af8e9a25922bac7770e9e0bf49c6446f8aea12bc8bb888f0aea50d43e28087105204cc3d785c1208e290425787b3008601142d685a90e461ce4395846f0a2e2a2c35388fd235229f44b4862314de110c32290290ab23bba4b4c66b12cb1aeca8448fd82ce010c82392df24be3d4c3cb83d107ee272c00f85f5030642ac47e897d15221d248f5446f8dc60074279846f25be3d4c3cb801f0be1223e3e2808712ca170482389fd0b92223c4ec4965807e0114b0f47af8b9212bc37187af0b7228ea447d06f0ae920a62e090470f8a021c2ba84af145a17248bb8a028aeb1f1404385c1208e15d441489650b8e28b42e385c1208e223a4b2c7c5010e50d4a18953102fa15d44148041008a170482385c7139628b40b583d71e2e153473247518ea256e2414c5c1208e29742e48a331052235e1e788d0905329548238a5d2246292c36587590de625a45048749102e26cc13783c32679205e1f782f10772565a2bac7c5010e01142e09047286a0f441fb8575102e26cc52e85c91466448c52587590d9620a452a83b7081643cc52289090ff21bcc6248969290e293a414c7770b261fac41448178f8a021c2e3881691a3099435f84dc90531d2c91d879c902f17048238a2d208e00fc02285b32c3e27f22bac7c5010e17048238575102e20a45169595111f16d454848298f8a021c2e388178e460fdc02180450b82411c4d98a5d0b9228cc8918a4b102e481c52248178eb228241e8874510520e243ac8a090e8a149c40b48298e72149cafe881792d20ed4ac145758e72149c1fb83d10f8a021c2e09047286250d4348881728fe04ccafe85751e9620a444789b314ba292c4b488d11411223e2e3888e91a31d641da9606911f170451685b32a8627f2414c69d0d1200fc0218b4f0531205e3e280870d121a4434e8735007e010c40b8ca70531205e3e28087286a50c41fb817d0b82)) (q (ReplayFast.packedGroup 6 0x24f601d95fa8edf174c3b7469b8d3624f249cc6a31271263e3da91e08df3125c37c498d8d5234da4c5c7432c99147e24b851e9313175cb0c49858b8a44ea4c0c74f2155001e09e800692fb03cc9ec464d85fe19324bbc0dd169d25be1fb896e92db08d4a3545338a6658724b4c5372b210c26184919692c31d3ca89495b8e9e2c6a4aac74f2381253e3a79324867b1d3c19e48138e9e204a38fc71f0e421c8c38e833692971eb484a49478e9e54e249fc3c12ae524f63458d8e92731b148a04933819a50e2497c74f2151249e17895b689671a2425946578d5e195a491c3c91c791d563aa92f6920b0f7ca8748fd8d2a535201ac74f2685003600b849904b227a2003c0f10221000e2618007101e0294001800d00690f2e07d8151026648840c383ca91f74fd496148ed86c2478a46bc0d515a923367aa84111fa521ee3fc906305e24c6c33a839a90cf1d6ca64436f86ea0dbc082951690bb3bcc0d38f6e8f8b143c8e884f5281a4bc2224c1db08911ebe27884ed0d3d0d063a783408f0f15ac5a2475182aa4fd49628131026e15e4986473d802e512a223c42b08e6111a37fc25306664d7497c46fb88561534a2146f3806e03143fb46bd82ba04743a792f909221e5c3c1946d08620cda33fc76b0f3d19de3be878925a119363a78b108c47188c7ae840f1e99188e20d95ca8c1f055488f95ce89bb00ec93743438e9e0c0c1a144d38306054c080813103de4d9404a83cba91e41bc0be4351802e58f214ec017010e45ac12c879a80ef005c075909b22d61e6a039c6af0cc24b1a021c01700a2467a01ac03d098611ec7ba401b8d0a1a4c14e401786a2005c039807705d6006c1e4954a80370fb400d83511516005c1e5807300ee0bac00d8017129e010c54892e311f24244a05803513950fb63b283e78fca44ca1e5c01b12fa17541f383cb21bd0f9e00d801f12c10f2e00d876512f90d46021864c808b097c1f34043802e01cc03b83cf2a961504175403fa87a1cec1938f8c8037005c039807700360bac269803e80831a8c1f186cf228243e4889403f8082006c00b8073007e010c03b804505d63df426e8dbe808b0d4400d8a8305aa0f2a020c35100362a0c1e582d507da0d4400d8a830796005c03980410086011403b82eb07c63a043078977063a0c6c20f87af10f629ac45d86a32bee18aa307c01700e601dc00d82eb07960d4454196270f8e1bcc4c7840087db0fb426ec35100362a0c1e5801700e601dc17582d50c1e289c02280411cf213742a28e7c8c1f0d4400d8a8307960b5400b807300ee0bac1a88a2709ba1524022854d1f7d137601f8043008a1e443c385e90c46136453589f50886135e2628fbc87db0d4400d8a830796005c0398041007e011403b82eb05aa36946e5854d144d01a617892ac8037135c1a885412a961ad4168806909ba1bec37f801b04d2271200dc54107961b3c1a880170082006c021807707da183c4bb86f3067608a44cb837710ce1d7442e8a768c1f0f2c12f83ed0d9e0d4417883b528164ab443587570eb243444668a768a831ac43a5860e89af0f2c367835107660f3c26b825f21ba265c379897705e24ab43ad87591476438453b44d786a246921e5c351002e252c26b83cb0a821ac43a7860f8fd21efa1e5c4d7002e0d444a5801700e601dc1e5860e89af0d4400b894b124e135c4a386b10cee0ecc00b84dd04d20ed44974677802e135c4a3835112961d4449f80450a8224e43f48ff508861af44994541802e0d441e7894a89af005c03980770dca0bac1a8894b09a70f3caa5435186a21b9433b87c50cee12941a886770a82135c1d98865120222ec352867f0d8200fc02284d309fe543226bc6c1007e010c022955509ad19fe00b873d0cfe1bcc493467f802e24bc1a8948711f2424417883b90cee1b043728073007e010c03b88d70736097433f48d7802e3a6239ec677002e011439e89390b6a4b5449e473d91ae0d44352873d0f4a260239ec73d06a1235e33b83510dca1f1239ec2d511ad150639e87410e7e150450848d78cee0d4435286c7007e01141f8890d117654a437647c5802e01cc01f804300ee1b04134867f85d60a6233bc67f07c61f144c788d711da0d4437289d1130a1d0433b94d091db0d4437988ed12b623ec484929721ea1d6c4ec85c720de278247dc3510ff24b8a476c6f311af0d4446b89090ff216e4971896091af0d4494b90f522261d6c46b85b91405235e3e285c10b8e16e450c8a090c0647fa33fc0170cfd1f1600b87c50cfd211635287a48f8b0d4435288fb0f4b0edc361c3ed0f8919fe49985b9127119de1d9801700e601dc307c2eb2a950d4633f80410086183c3a791a10c1e011490486b5108a1ab41a880170d8619dc49789b70d9e0f8c39f91f10eba1bcc4c04677908a1ab400b8e9907920114904801709ba19dc12e8923127d1b0e1db89aa8c1f211435683510f4a235c4768b8d0d6a183c1d984dd04d20eec4aa460f86a223b446b88450d5a1eec47c860f0d8523b63a1896091af0d4400b89388f4b0f6435a801707c61e94497484586a219fc42289d090531b44ac347c584be248a33fca2106a319fc1a846c3a0a2005c74c91130d9e4d043ad86c304be0edc8a846c3937643844d7467f8f6e193635a87ed00d1183e35a87a48c1b0fb492243518b7227c42da8a4f008a) (q (ReplayFast.packedGroup 6 0x3354460487b877221ea097c53520d6175c09789888ee7505c26188868eab014c0ef8a448e9718043a6873a8e1f091cae846c58d764b1a33fc2fd067919c601c814501a61fda2b1c251067901de3a5865b0ac64d6ca6091ad0f3212540b180768c5b1b2cb0546138e06501c8df857c82cb07540b244cd8e1e2192258c2491fa90e7e3ba86db298255d4236924b044a093c09789ed0962480427e849701be3dec043412fa49655d4127822508da1dd436d94c114fa15f43b9812f02ae274455384fc86a30efc93e826905fe48c435d82091cdd02be26680af14dd0c963098351064a0e7c31685b70b6a273c3f68b7a8c5b0c942da8a1e8a231b2c6bc439f8b6e539c4f787ed12e10c961cf85b50d4a1b142db803b007219c43a183bb25c6144448088ff11f2283c46788bb10aa41443a683250646247c952837705da1c544d489870cfe190c943862d126e08341fb92a28cff1dac33f879b0b261f945008d79145519c62da895f0792257c4e7891b0ce20edc5168511141d19c648d89cf12be026c4d445cf84a60e4a2a7c52523cd0d4630983510a9e281c2dc94e713bd153e1cf8919123a153c3388511113e254c3a08743123628ac49685cf0fca46cc01882010ea9227e2888953113e24b448f885511fe4c6ca4386ad122d254e50785b913cd24b64af85b912b1227e01b803b00720f241b382092a9a370473886650cc60094058811b010d19c61ec91131212418c3fc88531259153e2a783d92226242448890630ff21ff4496816726c641f41ec87b3113e19c42f19202913f177490146718e4600f40028037059a0ddc3a88421039e067c2fd8db1099a3bc22a7c54f0e820fb4515454f8a9e50fc1f68a888a9f4d1401e803910ca23fc44f8855123e0fb45158a3f12f6007c29486710a9e266c2c4923c923b26a43a085b9134612a448e8da707da272248ec6a5225226fa48cc17714ca246c2dc8919249a47ea48bc9fb124227ba1a8c3b3076e0eec1a885b9140e246c50989a886a30d444ef891d12ce026c4d8435186a2244c509895286a300dc01d90851346245c254809d016a112c1a882031b8524863b28b7291730f5467e4613937a184c45c8a810b36248449349498a4a0ba438449278d6a1fb46c189b51b1522e65128593147214a42cd858912420e7c01e8037007600e445c890d1216331444f8a490a9e29a43a4897506ce082490487910cca44140588dc29173164c51c8a17073d184e1cf8a2507da2a3c3098a390ba2249c53488b91502145c4db48b98d961d6401e8a490c8a1a8c02088bf11722524828889b11c21b8c132911321fe1bac1e8914a924f184c51c874d0ba21da435d94e7124e07fc3129507258d249e49094e7148a27cc2d98a528c270fb454787a9007a00142948a17121a242c4848cc5119e21543098a81149229a43a689270cc6190c35d899513d625d43a4887905da0bc44e1924714c6187499589f30b6655ec5294a638d761894a7391fc93d70e249b349958d7614a454787590f5217fc01e8005007626541ef95db128a25d44a4820904ca526452985b313e64c2c595840319dd249e3a6852907da2a3c3ac87a90bfe298c52989eb007644ac33f897506ee1d2449395c51385298e2d989f30d7202d4aa34a498e8a4c82309c03b007a1fb44b886d514d21d14355861313e6190c9ab4a1787da2a3c2e4914693d72654aed836712e9250e2e481272236250a4e5d5a7296525c633094029287172484e491f807600e41dc9588873f247c1cf907514e9247e1cf83cf14e9144635488c5234e250a1cfc91f073e29cc2888b1a928700ec01e873f0c290e7e1cf891f93d616e450b439f94c61acc586839f07722c144b8439f807a001453186b3161a29243d986a5094a4c2c4a186c1123e1b0c53d86df0bb21a7c133826b142e272c3a0816710ca23e4848839e94c7298c4808b1110ca0ecc48f83bb013625c2531cb111176331425286a5007a001401d861514c61ae44c789430d92485435286ed09fe2c6e50b85b524062922588c741142d2c36a7385b713d52c1652490852b392b561dd83b715ad2b369ea831d107202ae4108006802f005c0554aa7802e45ba548c01727d52a2e00b949a906b005c41a4a83802e3072213c017084d1d7e00b875e936b005c4da45cf802e173a53ec01724ed29de00b8aa68897005c225409b802e026a538c0172bb129be00b959894d7005cab34a67802e540a532c01720b1298600b8bc094bb005c7214a55802e39da527c0172141292e00b94f8948b005ca824a43802e4652520c01729e528ee00b917e9467005c8b04a2d802e4dba513c017294505e600b81789443005c8b54a19802e509a509c017240918d600b86349423005c84d4a09802e440a501c017209927f600b92d293eb005c95349f1802e48a24f6c0172301027e00b809e93d3005c88049e1802e3e5a4ecc0171d3924ee00b893a91ab005c46a49d1802e4462255c0170955273600b90fa9397005c64549c5802e42da4e0c017216100ce00b8032810f005c04349bb82fe26ea26bc9c1098e135a4e0cdcd0982372a4ddc183030248e43f69255226e101a4dcc6d3232526de2c987ed0be126ce39a872b0e621c8cac749afa1d621924d5d115037e06b476448d7809a235a4d2c7ab23ed1bf602686fc932f0bfc916499187922b321d0c75b0741) (ReplayFast.packedGroup 6 0x37c268ec4c5098e40b267ec6850d160b1a4efccfd13bd346ea70840685bb0b7c16e80869a2339fc75286e71d3d08c6996823106020cf2102c2050d89343e98c86ec9a0334047858ec9036e3de2680cd01033e069477d4d09835e06ac70a4d0783122faa312c1ff0c4932ae06580d71c752d565aa8e32941f3b247bc81c11c690af6507805a812f0af404b4a7394e632aa682c0cf01a23f12611cff3098637725bdcb7b1845340675b81ab1e5533fe24a84d899fb13142608db899e7580c7aa4c6d9d9a06a47dd47d78fae31b2678c0c7019a3682677c5a32a45337e8eb853e807f00fc3cd4cdd886214fa66ad4d70031334e3739030998f1294a594c8d998e3f2a3dec7bd19192dee0698b7a999f1b0414d4cc99dfa3b343738ef2998f3e2c3148fc2996b1b9c8124b95996a331c0d08b94998f38740cf8e0c986f1e6c07e833697d72fac61b4cc381c60a72660ce811d4e1b9c7504cbd9d0215347e04b4b969632f471081a71d6d32fe16a9496997b06840cf8e149977037414e4cb59d8238b40d98f04988b31147884cb38cbe021a64fc4c51b552d565aa8c9f1c2532be3438695099d319639b873518c932ae7638f77036e3c2209ac0f90269328e1db8ad8941f328c5074ca99b6e36cc20a8db4994f1244a3e4ca59a764fb46684ca38922518264fc1ab1cad3276248843128d90a26a808c7084ef0a2413b4c9b9ebe33345318c6e992b09644e14c4f883637422b3c56714012c6e6278b1a992349544118c8fa18a0dca645c27905161a7a629cc531fa210647d34c878d0e1a5c14d422d86d208b2640c689242131fe342958484f709ec9074c7da86a50c40be429193a213da13ec29104f9104e344933e88233d64208841b08263f5a224ceff1cd23cec79784491e6931d6352935118e931866308e6c951b05145464c758e862192633c02918cd315ea28882318ad30a663a80d3185131d661480d7019e36ea638c02b2a7d31b61d3873a94e729cc0cf81a51df129ce75a81ab1e510066539801898cf00b40be4c6582162732631c60522ad318679b8f451e0a11247984c55835e3802627cc551f9a10647d14b1b9e7a2c6c7a24a6f8092313a00cc01914de385c0df8ea898bb067c0d481ab1e39316e058808698b3209443985be98af181c39d4c55882e106c7d54c539baa105c7d74c5182e600ca627c04d00963b2a626d25d1e21312e7a18e3b034e3b32622cf43033e3b324d5c9ab1c923d740d38eea988703440628e50988300e49da4c3d9b8a105c6e342b79be60adc7284c3ba7b6028c0458e4c9387013c4e14a7394de29cc0d681a91c012a861f48aa0986f3d0c7d884171f510e0e1a48382985f094412b833a985b1d3c1c7879e985330a406680d51b9930a66d980d11e79308e6118e23018a36ca613cc27185230ae06880cb1b2d30a66dd80c51c59309e06680d5018e3672208cfa308223ed25a5cf0b1c6a06cc76448eb8ed623aa438c871169637dc0d58dfc9657013c06c8086961b2cac5868df6984703340638d9892971d8c4a546f183aa075c04346ef8de219b43774c1d9f523d0c2088fba983306dc7e44bf9918a1cfc94d4beb85a245d420c84151e992f060ec8212977b11d481e4b95834e3ac25c6c23d212d2d3e0298b4e96f703240678d9696e703c40944b55835e069c77c4b4f944e00cc0ef90ac969706bc0d38e62967f069c6d74b2b834e06b47304abd809a2af258dc4151e9d2c4615f932c8ef71dec0994b0d835237ea582c6bb15571d348404aa783160a6a547cb8507a62d223b9c47b08561dca544cf491e7e10547a8432d8e9e0cb439d4a7d95a2100a53dca7b14fa091411b8f9094fb29ec7c3823b1f4d29ee11c824704863e2253bcf93046e3ea2223d2ed088d29d63ad894294e73ab478181a71c3129be53781b9034606d47014a6f803206840cf8e08883b007420e819f034a384200eca6f083a0072537ce171d5207047834a69897e152c00480110ee52996af280a294c7051c4034a49949213142608dee949340c42638df2947f08fc1218f7c947311ec2219096800711ec00147dd8baa1f72515c593236d28963f18a76943f0ffc8ae40778ece01da1d8c16b0761285e2fa85f10e7b057c074873c941f18048674a07a43a0fc2441c04f154d0006260847b01a2141444c889711062034000942c94031a5434684f693f7009c06049e780724eda0f3c05303ce279c11482df0cba021a4f7c1df0c62014c249861d04ea12aca15486785e20ed43a18866883b068420e49e783ce08b24efcf61098e36ea4e4c75d0eb21d6c59f49c381ba021a4dfc9bf1b52033c73d49bf81a2035c6d249b7936e36a406a8da2936f03440668e6c9363014c1278086935315941b947038e0655dc22c49a38a32144c043499b8d121a14027805509f926563a2861093133c4479286e71e59261e0e18eb692f7267c555430f805e00c418749759d66069c70f42bd857a468a1e3c3c720e925c63a183b9171d23ae3a783890f3517e628b85f887370bc41da839a90b301ec1c947ab87ba0bbc3d5852f024e23ac42c925692cf3ffc74f831d1f09257e3a482f12c1925662e68a4492a7095412d8340926f0f64879906524d524b61339490923f1ddc3ba910a923b10c422a491b84ae094c14a4919806e033c89e4917828611dc2ab858c913f0344a1b488787be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a1a685c189272933d6146828719ea014c25d8a8299eb0a34143868d0d2e33d488b82c706ba2a0a67ac5fb03120f0c3f28c73880a31ca66dc00508764f048da8c33186931ce1cb8e8698634f4c9ee49b7800a08544db8cdb19b229a46184c338096001401e880110062034421821312da002c67a9417186530d60028c351a1a342c5348c729b1300146c4847d000a36246c08c8914d2311a620c00508764c8a4e5c005087636249448d811a4e32240a480d713963102743c0051aaa31ec9d48cb69d070954b154e7f84aa0cf2738c9cb19dd34562f78799142e1e72677cce71a29324e02580491925339667784731ae132a6b2382ea939708f411b8ce48fc31b8c4e546b18d621f8261ecc3d195113ee98492ed09f533be2408e7094ef33bc53b4d9998fe0a5464090ef0415365e392805b28512ef62418481177935e66cc8d971af23d1a73ec6030f6612bc9394e7b84762af273bc6cf055d37863458de09cdb16042b6873913e11c7613381e88527053c0a38e8884ff09fc149869e88d300cc4f684688adb1c743918580897315b425c447f9cee39b481f847f205539e6373850c9cef120473b4d99829a366273bc47b090640ca738c47708fa409a737c65d2a5d39b623e8485205d39a6227930699670f7c3ae918f2ba9197632e8cb29ccb007c57c46bfa3ba1afa4cfc3d9133d397e12690cc8d7f09a435f8c7f19021a7a72bd0050aae3b7242cc07d10b11fa60a48e5e8da30b5475f40778fd21b4403b4e478c8a3022721c5530ab23b6a6b5c52f1ad538f644e850c916314bc458446b803e2f82174c7750c72508c23582e89c67084482e4e318dba340a716c01f1749305e1368c169c531d3c714465fa5e2136488591d088cf1b6c233865d1a05087e10f865f2a5d32fe12f83d5197d1c0ea9a87029c5332ec3ce499f87c6267a713c93b0f312c661ef8b189c4708349704e1d9ff23fdc2aa8ed69c371b7411186409c2f0824b1248e191c24a1a709c6db2a5d3846396879c9c1b401c76f85552011381e2418fb68e2f14a438b4e0385e20e8238bc7490e2d37f60658fb69bf71d8c179918a9bef1b5c1708d6c9be70f148394df1874a1002466c8cd1fdd2a266dd8a889bdf09c418581e89bdb1a3400984fc8d231a2434887009847308c8004ddd8e5a1e6a6eac7230e561e6a65accb51f7536ce78081b71d75364e6c98db31eb536ee6dd8fcf08363eb26e6cdb71e06070c754497d8072482c4be4cef8472090c7c54a6399e2031471a41e183c2204a064c2430192298a084c10919dd321e643832d052920b66e68dc7036a38420b6c82d02d9374e24791fc811f02340478da09ba301440aa89d9026d37360dc8dc68d73115435c91fc9b972714a394d939b66364a6e3ce471e3a06cc7734dc5a03a3bd40da8f269b8713cca5f84f49b831dac60e4dbf892626c26dec2b1080936ee20c84171f4936ce6d98c5d1d6606c475647818f1a1e0439d4db9829204426dbc1b7037a3af2627c77d0f1205541b5440dac363ec42068fba987b30f420c8c4e9b6b402420c8fc89b67068c0cf8ee69b6307e40f44d9fa04606a477d49438eb6049c4a185491cc52cfe6de8b3f1b3d36ae7238ee7034e3d6a312c6bb0c4936a67f885450a923a1a6d2c45908ae02149fd4da39d1e403a6ccc1431b313676218938a9b33053c75c4d97829604fc7684d939e0e06d476245978b2e3d9a6c6c0f12b85360e6c18d8c9b1f1b8c8e147798f0a1de439d4d8da42e10ca6c1c3f3086535fe3b5874a9afb11e481c4c1d8e9e4cc2550cc1d244525ee550897a9af305047614d7593921f32579c7410e7e1d0c57941fb83f60cf260bc22305911aae5f48bc30d56305a6b7c68b059135ae363958b0b411c5e17883b50e2d2c7e1eb8b1e9ad3535c98e4d678e8221921ccc399231532ee1c88cba9acb26d43cc4d6384ce00ca647c7c10ed644ac6474d618f6644d26aec86715e1356e35a911c9a6f572469b4c3f800a131c2608c3e9a9f126424a870899ff124467f4d45800a11fc2398d749a871e5c6b94d31809e1ef2691cd23083634c269fc04f00aa13d2174c22500650b8e17182e5010d0b9e17382e9010d34f63308f829a6b0f54ad24cbb871e021a443c379110d135662a8566894f129c26a4c55809e32ea253c4a72ac125d615d82b30c810ac615882bb0d3d0fae1f58975036a06e470a49759c4206fc75b43eb9c923bac0d98f20803b0fac00e897503563152684c3c92189011616a8044941f283c68495e08d731ae496b400381a2000a4d7c6c7135d0dbe39c836e8d7b4d2435e42a988ea0aa204dc3c90135264e7038e26859703441654231932608c220ec0cf01510fae0b3841c87630fac1d84bf98d522fe2615c7c72be901de35880768de7011c37946fb88e61bea2b3c5671a692dce09e8b728ccb035461542058cca0812548c04f152125a625689688a0f00f42834a558dae53a2520c3c914810aa606882a8902f1d0c40b4a4b8e9e2952519c7b314951a7634e8a329a773eec78881bd1f9134663598645171132d665a901a87c30f9468c439787c20e5a60ec25503d1188e3118c1c9a6f13d425c8d358d2a1a3427c4cd3a06e334c7e04aed81a22bb2699d04125d23f22697d0f521f218aa692c6050c061a5434695ec9a4340649fe8fb89a3f374c26284c71fb5347668e8ded0982) (ReplayFast.packedGroup 6 0x1a1c38380130b324e4a04fc005087603cc5468c9a80cf1e446b9405d800a10ec39487350e5e18043908253065e315a01ecd270832352a00bc21519b2035c66540138e6e019c00b8013109e1be40408255007a55740c3833c807b004c42780670df209542c180170d2e1a1c01e81ed053100f600b8013109e019c37c806f0e421ca43ce87e50bc62a2c34a87350b5208ac12793a1255e133a009c0170026061c9c781852759004e00b80670d1a1a5c04f87ed022203ac12b82eb0026389425d8a91059d004e0888067002e30c404f87eb0bc61e4c3f2822b0fda095c07582eb054e0674140869500ba4e840098a971a8a0aac01e87db1bd900f6002803d236a2004a2f90a719ee3434a5d8d86854f095c34a87350b52001401e86030c0e07b40c4828300ba4e845348013152e3514155884d253a0f9407f88db153a517c94a41118d2a1cd4033809f0bc616a43f28017054e0674088833907220e248af822b2742133e201840987ca03fa19cc6970d0e487c14c42a7813e1e4c03385e31862005c002803d08761ca439a872f0c02180c303872103da01749d08013152e351415582a704a6315c9f4831126ee2a74400945f103a320c0038ca0854f005c0c49314822333d461c409f80ce1ca4390879922e2180430191db0b0633e2049c0050c0227745028443146d005e03386970d0e024c00b884f0df2160c12a90712629005e049806702b6005c0cc83312b26027c12b89a2813f024c27d8017813e1fb4049938f03221f2c00b8d31022204644e6409f80ce024c0ad87290c02180c390879922e2096c8ed85251486010c698409380ce1c8439480930f3a065c3f2884f0df2093c2c1868d0d2e027c27282c9054d027e03387210e52024c3ce85e3109e160c39a86950b6204ac04f87e5045615f4af781a51881027e0028d8527523212049c19500ce1a3434b80e501261f940cb8287013e015400984e509124e844ec84bb0592342a04fc0930e52019c2f180e50e6a1cdc2be809f0216144c6e842a7878631ca04fc6950d1a085c27e409380ce039439a87290e6e1c843cc917104b6010c08582170f79019e39487370e420ce4033879d109e1fb44b19647013e0a9c049955d067a50ec50042a7813e1c8439480670f3a1f943f6884f06721cdc7b4939d275a213c39b8f69273a08ac9bf81ed106a4c549f783e50806329204fc7210e52019c3ce884f0fda4dfc19c86970e6e1a1c153833d04aa264414d8ca9129e273405f809e854f019c4db869706721cdc1d787210e521e743f290c3099e345a033c33900ce4e3c9d6833900ce06142fd87ed02220e2408c821724421ef2088d38f02b61a5c34390c318361a5c343838b02221ef43ed829682231a5c34388ab052d019e19c8067033903fe002843b1ab2484caf7406798620ce441e8005007a10ec394868d0e6a1cbc30086030c0e1c844a891270fca08ac4db81ed00ba019c1298c5727d20a0c1889377153a324c400881d0be61bec1f2805509de0a9c41a959f01de10240888c7a80cf26dc0f68951224e1f9411587ed1862001421d8339107a181c2f985c1262a095c07190e314d22134033820d00a61f6c07f82a701de286c32389d921fa116c24d4a1b8c061acc9c2805d000a180c586854d097e286c54c95c280cf07b402e883d000a00f454e8c9300ce22bc5638cf7190632845668d0c958f29f400246fb80ba20f437d484d80ba001421d8d4718f233ac64b8da904822132534c737106a523c03690ae936f0ce40cb44018d1a1a5c301860727d20a0c9bb840092a31e4c2fd43e184b61a3463283e1068a53bc11543e184b631941a283e51d0d0ce61f0818707c225442fd87e50e6e0ce41e48ad12186133e9f7822b08060f946688cb7033e326219cc3e112a2213c19c8687099e1a5c14c499d99de339c11e8ce892a3133c1f085fb0fda056c1988187218613ec12b8f7311561f6c3de48ab8e521cdc1ba93b10f7913ee9c79280899f06441f0c5fb0fca08ac3f6883d000a10ec34a86970d0e133c6188a69109e258c1f089b70892267461f83e5053222cc24688ab22be475464c8d5518f6354467684fa9157213cb23825905d60a8461f87370682190c41e86030c0e0d1c9f288ab12a230d4b0986fb11b62ba41bf8d2c933b0f840ca4951809a011c62f48ab986608e411a8ce888930f249ce43e18bf61fb4534884f26fe1f9414381890be60f844a883c3089120f6002847b08fa35ea224c68d0d2e10068c2840104550f860c4884f045618043018607078611241278d09150608b41f044499862001421d868d0d2e1cdc951840505920a342778e71133a112467286fa8893085422480d718c11bee002803d100244f441e88ab14fa35ec6b886fb190529f62a2919894d330c4002843b0bf61f9411583b30c06181c1bb8793278217cc2e08a7d032a26dc5639377187229a41508d5305a20a0466d88c107be45b26a9c68d0d2e47541634a69845600146f8899f14d130e61e08a8b00de01b41c94ac7800a10ec9e08c3f02ce1a5434384cf07661a5c303834727d233d414c8ac701fe0f94534cd5518f6354c5348c38958f001421d93c1236a30d466d804b2112425c5638b5c99eb1ca439b8a8b074a376253ec5fb0fca1a3434b87370c06181c143818919ea4ddc7478a7d058d3a3e0c48d0b8456342c200c401133e)) (q (ReplayFast.packedGroup 6 0x1600284b884ff001413f4781800a1e021b2c00506c91efe0028dbc8f7b0014627432d800a0cb23d7c0051b811eae00295dc8ef300143bc477b800a322a3afc0051ac11d460028d5a8e77001460e4737800a4da2158c00505610dae002836a812f001404b4277800a09da01fc005007d1cd60028c3684fb001413e427b800a09ea397c0050ef51ca600289ee8e43001447d460f800a183a383c0050ea119de00286768e0b00143d746fb800a263a13ac00504e915d600285748df300149c6469f800a573a34bc00514a91a56002910e8d270014985468d800a5262343c00512a913a600284e88c8f00149684335800a0cd2303c00528790cde00283368c0b0014a41457b800a15ea301c005261900d600280348c03001497745b1800a491a2c1c005262515f6002907e81fb001407e4567800a431a292c00521ed147e00290b88a2b001434f4507800a1cea27ed11311e20f4471144fb97b224945ed44d5800a1ed4aa2930b080d133e240858f23364b3a224c68b0d261c02204c409089112ee60985c51801125600287b10fad112660185c51829109e5a7876c8813171cad54401880238bc0d781ab1c1d10067298f7087c312bca7d4383800a0bfc9b4895a86df007c5eb433f9b6606940d58eaa854f364c1538dcd18ba3ab219cc1b11b990cbe3928e108613272487942cf890639e2155c5c31ad50aa60b3882c82230d5c08842a7834a36da152c0a114c50a1e17995bc84970edcabc40678282019a02ec6c900b908ae395836e843f1b7460b42178e46327210ac6dd043d000e51c800283cf1dac64841358ec61eaa088c24b03cd03fe1f4894a8127073c629406784720e0a02ec3d521a900f65ce840b173d004e07584951441001601e80050bd6004a01ec51500b9001601e805d054a01540288013000a10ec2f785e7195e019a01ec0130e421ca43cc805d054a0154028803d0bca147c033403d8026017402a804f0126062c01e4093800a10ec657805d026a27542608d8080cf0aac049405d80ce004c2f5805c80cf017400987290e42179468a405d802601742f085931a490176033884f0e421ca43ce805d01fe22cc24680130bce4eba07fc687109e004c34b873701fe3da49ce829681ff1a5c3438aa681c72bdc5758443160d019e02e8067106a1d7c07187930026057c39487350fca179c115811127c24eb4895938f0806066c8af83e50b0203fa088c25700261d7c02e815f0e6e0a0c0c58181015a24bc85789cd18ca0c241a2840881c71a1c34b87e505361a1c009869703160604200829680cf1ca4390879900ba019c07193ad271e3622071c0130e6e0a0c0c58181015a24bc1f0406780ba1a1c34b829b0026017441a85f10316060498a93e9080202b42e9935318c9017600980670bd6019c00987290e42038c02e85ed0f350176071806700261ca4390879500ba063c94080e704ae389a071c06700261e5c3c8800d0222344a033c01300ce038c2f7912681c7004c03387290e421cf42f7879c80cf004c0c680670026449c1d9818f0429019e009818d00ce1c8439480e30f3a0a1c1d9821481c7004c0c680670f260a1c6c440678d2e1a1c03387290e421e7c02e80e2842b001421d8caf0c02180c3f587e5045630fc09a8b9d173e24945d140678026063410a80670e6e11241a04215a73a1a5c34380e381c60a6209acd390009038e0c7801280cf20f400986030c0e109c3c98f6b152e019c1888331247a0cbc9bb89ca80cf004c34b8687243e4baa00bc3b512f1004e0098067002d00f6002843b1b0235dc6238a49055231a200bc03d0e521c8400b879b0b06004c071804f0acd038e01e87290e42005c3cd8013093234ac2cd82e6802f004c3ca80e3271e005c3908163007a1ca42c9859918aa08541c48135275a06143de42158026166407181630f2a00f400b87290e4254b4ac980fb19860662071c017007a1cdc07181eda15a04ae141819c81c700f49e4801700261e5412b8163275a038c09584951106010c2ee8a0e825700f400b93c9275a004c3cb87950d1a1a1c380803d2792005c12b81631ee6438ca4786870e421efc002843b0c02352c6448cfb20a62b6c18e8b0682231ca434686010d0e180c39087071d061e6a01ec013007a005c3ca8d16807b005c01e8ce08217130404f4017802e004c033c5e90b26042a00bc013002e166c39487210b3231542c980670d2a17746f64067802e004c2cc859b0e521c8426a401780261ca4390801700ce17a4088879b032213ea088c01300ce17a46a140678026164c033810b8bbe3492033c6870d1a019c3828005087632bc00b818711b2459419f8191187e027e5d095c1178d019e009879700cd005e009810b0bd21e443ca86030c0a164caf58005002e33646378ccd1996308466b8f41028e141a00bc01302161e543c8963b000a10ec2f48caf0fda18043018c770a9a005c61f8ba1173a19145cf40178026042c3ca800518ee1e4434a87350bbe16a42f4801708764f0430186050b2657ac0c4812b051a2674002854d013e348c2cf8a0a8217044439487210f36017494080130b26044439487210f36042c2cc805d0bba1a540728ded009e374454141119a86004a085c1110e521c843cd805d02160624940410b8026044439487210f3616642c981950e6a1cdc2b380d9042e374408541118d1a) (q (ReplayFast.packedGroup 6 0x2447408039013211dc026869d012a517a04cc0d5018e3f142738e3a812b05f40158579012a3ea453b8247147e3f2c30d879c812b00ac2b984f11a52478c47683591f1608ec3c08fca812334a4910873b218500ae0158fc509ce05f47e3802b1f8a0254a6b84f102660554740813900b238ec06381ad1f760da453b8090812b11dc2708fc2812300e434e854922f500aea6b84f10266055409c817d1f8e1a740e78481012200ac018809500b238ec0d081ad1e223eec1b48a770d5d025606a815529ae3a0401c807b01021a740e784ed01821b8c2778f4b012a08b431140959f8601347a582a11f8e12041a38d291f1629dc401809910861b9410c8c8d23861e2a048c4f1026601ec09c805101223eec0d181ad1e2238ec04a94bf097a57a4019409182fa3f1c24080d509e204cc0aa94d71d0200e403d8139068e014434e81cf06d23e2c53b804b10062014421880f012238ec0d08f110d5f341c06a8e810072201440794711b9d02463578091012a373c9e58f108d5f030401982a1178113c60be81cf02023c440d08e3b09ce17ea0bec69d0d5e1bdc0be8fbb1f5250849ff87871e2203e41b481a11d023e2c53b8e3b00961c7c01c8d2909e2139c27784ed1f8a3f0c23a88d712fa20847d8940104f63df238fc0d509ce3f120bec6af1f761bdc0ab8fc9035e069471d8f110202457c92e92c90aca05f49e7906f07ee578a0becfc30aa23f240d78e3b034a3c4404a81cf1b9e2fac1d2817d0b52137c43f8fc48def1abc7dd928f1c4a15ac78881a51f911abe0d181b11e2250847e4469d9a5205340a5813f028a3f1c7d48ecd089f3a0491080f929ae0d8c1ac871f0aca141a15bc1db056e4c3c74042b783223ec418b928283ff310c15b8c431875064e34a83c3032644949b88269119207fc01880b5089e4c1ca5c8454889f449415d83c304d2232412880eb0dee0baa0c9c19305630c340b78ad0832702d41e1826925521a7487788c9224a094436087b5089e416c56882b1060a26e40c9444f816a0f0c13492a90d3a43bc464912504a21b043da869302de05cc0c980330dee39a20c9c69d24d20bac08e80e726d6064c2278c508cc31abc3308c490e9a435c3f6910d1a7a556c74b8025129224ea4b7c5c503e122e61eb8b848bf322e460a452395e2048c59942a392de164c3b487ed0bf2338c39182a30a451a4657183bb0079148e3d0899d11aa148c34885d108ca579a4cec7ed0bf2145c384496f8fda145c51548e78b8e071a45cc5b317e117e62e88667117219a437885930bf122e62c985d10dd922de2dc8a0c915728a452c85b313f1223e3c7860690ef15242c54875993e3b62435c73b05fa26a2429c6cd042243a23f1ce3906923852301c60321b11696abf85a5032d1ede7c7836a8c4303f497c86208f4f03c42a681128ddb014486946d1a47a23ac7418fb28d631f8c4724639879a1ac22a1c7690df113361db8d66875b05ac29585c724910ba631c805505d10dee68d83ac84db07c45d787eb03e2420c5d741f186f601160228bad07ca09b45af86ed0f4e26bc3a181f084db0f940228bad0d4a0edc83c8ba704da1c3438a885323d109b60228bad0d8e1a9426695f0808b150c5af83b70a862d7c1f787b7008a41e45d3826d10a64182136c9dd0b822914136875e8a87150c3688ba90dda0f9420588c5175623e44b79051155e490c3d3c5c72b8a2e9a376c9dd0766284c37646d18a861ed4337c3050ed61fb4624874b221a10c4aad45439646150c3688b5e8a872c8c09181f190d62b92091c3f30eba1e9c3a182ef07760de443a8877118a1eec336866f21e632cc48589110246215442d918b0ffa4a9419093f3210e08f40ed81f10a864adca6c487787e61d7447f88f91206216c82887fd24ae23040d5908690eb0de41dd87432812107c336934d10ed21ae4ee8a5d0ddb2e642da8ba68da31334237460d8272040c45544cd8e822e62022cb5f155e2ebc1db804517521aa4361837b87da2ec2022cbaf008a2d7c1db8aaf13ba1dac3a684cd06f60b545d68367144a2b945d880690eb2195c5d5437b899a0edc1ea837a899b0edc321866111ce2eb21f8d0630ff2133469a437b84be0fb45d886c30d4a0d9c5d6837b0c1a2b921bdc6cf10d64564868891122260ab44478baa808b2d7c1db8aaf04be276c4ee89d716460bcc8a4886b22b2424486888bb122221d44ce8ba907e22ec45128bad05aa1b2435288b9008a1b4465f94930dda0dec0a580c7116d26765918aaf229e2d7a4c8c1fd0fb52136180884c92f74bd44bd46f58dea1452173c2e70d6a09a41e194f10536095462d498f995603449e78dce8d37242c46040b38a1e1a2caa3932b0166415434d497b933e25ea135c26b1ac5258e287944e92bf4df427a86db2bd5255625e89929297172477344bb929612ea4a8cedf201206ac7aa494b8b8e17245f9492fa0463d740d58eea924b4b842588fb291f71dac3a7836b26390ce68fe874a854f364c19c82a691b30eec65148b38e0e26aa455d22126a63da228fc6b50a3d1c0635a8700910717f43a38134909f0f6458c45f98fda17e2426c1fd067920f655b9559179919663a686590d76432a41ac3c112b520b61db83bb15b914e636d9201269e11b4b04853913a11f6e3b489ed0d0d1f5e1ec83b512bd1f2e70e8e431cad12e656082d51821) (ReplayFast.packedGroup 6 0x2624b823308ee002411b8e3f005603ac0218e150aae152424b80eb0086118470a400988ee38d40a282a5006e016411c913d1002208440690a70266152c72681371c6e0c6c0f98db90c120024a2e9336826f4a8425b9096826701641528e35028a00dc400880d2596201a086c239069225fa052c54b01231e5c72a405f863a001a025c15d29ae488407c90c32182159439d403f9c4a2faa015c0a51d9a00fc0258fc702923a0407c814f1f5200ac09d8d29023a1d3ca3f87071a75012e01f80a51d9a34a40258f43029605142278fa8809700ac2f08d3b007e0294766859329ae4a3c74081471f5100ae01f80a51d9a012c0158f4302fe3a040a48fc7284215bc2f5810c809702947668101007e04ec099403f807e017c7e385eb0bc20294766804b0ade0244788810d89a613d2048c167014a3b3402f8fc7009615bc7e185650b2215c42a885e11f9217ac7e28d291a7606ec98b8e3b0a0e036c3a790c31d024c047e0887f1b9e5034a07947c8097017c7e385e11f9217ac7e280a51d9a055c0288d2903de3c442cf80911d0200e49aa8137005a04145228d3b06ca0da41ae874f1f1629dc7d482db0096026418c831b1f623df40c788131b9e3f2c2628d051c0d026657d85c91605024605294d71d99017e0528ecd00be3a04a6b805f1d0200fc2c480990aa2043409c858b08fa024209cc17f01323c447e4859f114e22042dd818b1b9e131c048410d814a3b3402f8e81007e05fc788858929ae17942a880991f8a12040c5858b1b9e229c2628d0528ed017e01f810d0a9216240528ecd00a2017c7e485f1142e3f2c24281390aa24fe443b8f11115a229c0808e25108620748f188ed1f760d1c7c5823b0226003c1099311054212d471d41399f96121407480a51d9a07bc78893f90aa63f0c244815526aa04dc01783631b95017e0528ecd021a05542a480391a5217943838fc5090204e4788929301e64fe440d881d0aa2202c9479355026e00b41a383611f16012c02f88071e7208d47e588131ef9017e7c58d2900be263c65582a119fa13bc4b682190e0a3df40f08c8c821b15247d4810d25263c4401f81170632060c7d84139814a3b342e881ee821b00fc7d481391b9e152441288af088a3f2c4108839014a3b340a980e1021a125c0d6410d821a029476681531f5204e46e78549104a22bc2228fcb1042223401c85891a523f142f8848110ee15440f79355026e3c4401781b300b244f453b8a3f06d2186c1b68566836713bc0c78fc31f621414026930112fa12dc7e0941f147d04367d481391b9e03840528ecd02a6152441288af088a3f2c41088391036202c086858900c221dc2a881ef1e2206cc7e285f1195613bc9e78fc326aa04dc0c782a1260200b41a392411f8252c46df8f7d12da3e2a0d9c0e1014a3b340a98497147626c412a8f8b056e3df209cc549104a22bc2228821107204e47e580a51d9a00ac7a1849702a603a40d6ca3b136209547c58f7d06364a0a09cc825115e20844088589014a3b347e285fb090213140a98877113e154462640a5807e04e41038e81014a341411740a5827206b41168fc7040e3a047e28f1103663f0c1ac818b1b9e0234052880f2312245a1acc4c5045d06ce09c81ad045a17c40d98f10845f062c6e74207835a3c441178549040e3f1a117c1ad1e2203dc09c8fc5045a3f1c2f8848122c6155c7e181b389de06cc71d422d835a3c44103c5e1183106b60d6817f1d0106b609c8fc5040e38ec116813d01e206b2103c22d02723f140c08dcf02fe3414740813d01e2081c7e18475098a141440f8112840f060427582071f82121c09c84d1289d08b61038fc1027205fc74085491f8e1784248822d03024d94371947d094a13443e2422d82fe3a042a48fc70bc23f240e08e3a840f05fc74081391f8a06040008dce835b06b495f9470835b06046e741398bca3f2409c81c109ca38ea09cc5e51f9217ac7e38fc308ee04e474081b702fe3c4209cc5550a92118204ccfc70a8a02467e08d2900563d0c0ac817f01223b3407c92212182430c39d818d0ae614dc2f88d3b091e28eca3f809588aa081c33f409180563d0c0bf8f11036e17447e4403f9e8600ae09c8dcf0132073c0158c4518963b340d58fc909ce3f14048871f009231b434e803f098a425c119815b01f64be408e8f7d0e9e08d47c5835b25320afc11787c9143e176c66f8494807f00fc09c8dcf039e00ac6228c4b012a3b340d58fc909ce3f14048871f00921a742628fb6807f08cc01f417d86b62c4201fc02b1d9a3a0407881391b9e02640e78c4b03563f2462284e71f8a31b4694819d02fa06b42a48fc70ac21e5c3c78783007d06b6a6c882110220b2a0bece81039e00ac6258ecd03563f242738fc501221a747e08cbd0f4e20844088885126504e60158ecd03563f240e78c4b18da34a4a0693cf09da0afc7c58139046a09f47be413980563b340e78c45189634a40c28e8101e206ac7e484ed279e503404a84e71f8a024438f80490d3a570c7db8549197a12dc7e384912386116204cc1cf005631145f580990312373a04cc02b1d9a06ac7e481cf189631145f581871d023ea42738fc501221c7c024869d098a425c1bf92b90a09025601c80371d0206146e7409188ea13bc7e1402b82fa00ac0e785f4805705f47e3802b0aa215cc2bc85771f86)))) (q (q (ReplayFast.packedGroup 6 0xb54697424fa9264b8c4944235803e28c2117c5350f661da43a5422d8332566c0ce42199c5606bc0d58e0a825b492c888824f0dda04b44d1853883ff143c32f41fbaaa648220f9c74f144e141a09bc029144e32ec0fd40e38ec20b544a2885321ce19d44704017826e07cc00b87c7076a1f2400f8af6802f04dc0f980e3080a099400b875f0431005e09b81f301c6100c20283d103fe539c00b87b30d8e12bc4ac906f1b1e231c0f583b515d62bdc57e8b072bfe583a10cc3b5161d081e411877883ff06cc58941f3826e2b7c8368b770e5630ac0f980e2826f04dc1db83bb0766081c56b81db03fd081e2dc88d8826f0eec1db8ad90dbe176425787b3040e099c28a86c1026d081e1db83bb12ae29120ffc0e302830eec1db94e715b204de2dc8ad481c71ecc1038137076a0f5c0d684af0b9a539c83786e31b1e2bf438180e303fd04de1038d41043206b454a825f028241b4404906f026e059c57e82d5290a1d6c2e4905d15a608341154219876a081e56f8b97138e1ea42e68a45005a099c1f2820715521b3c3af906d20de2e4c5bb852716fa0b543a4875b2c1e17247dc890b1aae49a48c5811d06263a42103c3e50b9a1ecc25794e720de1b8c6c78b7716d22df43818b89088607fe2e4901083e706cc1da83bb07ca271c1d987b30806101413281db16d212bc3af868d12b241bc6c78b930d422ddc4638b7d17121b1c3a4844303d63524b0741db880a1ecc25486c10f7e555a0d9cae1171506b65708b12832333540cb415595aa2baa0a0c75f04ce05044bc89588297178480f4141876e255c4ac4139a442066a09bc82d161d04ce41781cc82533d8c72581a71dd9043634784028203090c12386ea81ef131420840a59dba067c7a84091879e065a047c6030ae22d12021c49f0555008e080920c801301440048e450086008c0aa8dfe8047010c01180091c8a015472780511c2a03c45a589ab074a26b472a855708ee4fda021c0551c9e002472281831c42014470a818d008637fa011c0091c8a015472780511c2a008c0c681831bfe3884021c1b71cb217942f08e511caa11d42ab93f88047014470a8e35027e0e540048e4501ee38fc036806b00de01c46358b4b141e26ac0e98c7d030e168c6ff803900460e4c201874f064e1d94283402381ee38fc02a8e4f00a638e40288e1518d601641aa86070f021e3c72d8e550476155c5fe4009811e0edc0478043001238d4011818124fa02d44d3408f801238d4011818b1bfe014470a8043247e014c71c802500e22b3471b8209016a29b422989f91c9a110c51440238046564c6d080091c6a008c0488e4d098e05fc710808f01ee38fc0298e3906220ccc9608e368123002471a802302fe38840478da101ee38fc0298e39004a01c40218311066638dc22884b72581010eac98023876603dc71f80551c9e014c71c80511c2a01b40118dff159a38dc02180911cea52c484f8e5b0c52173c31f8973077629e2048c02500e211546ff80511c2a014c71c8acd1c6e03dc71f8329076648c2021c0910622010a048c0511c2a014c71c8acd1c6e024473a40439c9a014470a80071036222402a8e4f085611cc0288e1501ee38fc0298e3908ba50640218e5a812339340288e15027a03c407b8e3f00aa393c30480a5088e044a004c3b3039e00240489593033902960528b048123024471b8283015310640154091812237fc00495928123014c71c8051159a3852004c0531c72014470a80a91bfe002467880d300560a0c5668e3680130c440288e15015237fc00388211022207401c813f039e015472780531c72009402c8e7b1cb6043471b812910024af40298e39046e00ac07b8e3f00aa393c1418da103fe0024048412980aa393c01284730295043618880511c2a02a46ff8007104220e402992831c7102a618880511c2a04fc07b8e3f00aa393c0298e39004a01c41998e37025204346d09283127a20dc239880f1c9a5164054410d80a2073c0864129839e0144678810d830a2d2a07bc05300a238543f18139035a03dc0998dfe81ef06446d0803702720154727802500e204a471a82a501ee11e42398e5b1c9a114495e9455096e38dc3048073026d03de09c805300a238e470a8141021a03dc20b8e21030e3912094cda10272014c02887e31c7208e470a814100b205fc71081b701ee396409488270bca17847288e550902185a0c8c18b032206cc71a41ad835a38dc0ed828d050639140f0c4150055076e1888023035a38dc09c805300a21f8c71c82391c2a050402a8e4f00b2368401b81db1bfe2dcc18c882b1c8a0a0401580cf12322af42398e5b296239320edc3112b2506ce20b8e44835b014418d83171bfe39140c68155830e2d2a09cc1390622014470a80551c9e156472c85571caa0ddcac985e11bfe38d418d831926f638dc1408e4482974af47264139827205540288e1500a638e409c814b10c2019a0a5c0551c9e394402980510fc6245470a85591cb2155c72a8e39047205040a541559ca20154727805100a60ddc70a85591cb2155c72a8e39047205043b5806706e6218417e89130297235c2f08e348273015472780511c2a155c72a85590bba396209bc0531c72076c0288e1500d601bc3f181371bfe564c18881f3106620dc405880f1342107415082eb005504de18d8133a4ea2dca021c5570121) (ReplayFast.packedGroup 6 0xf1e1fc82e117be069c0548b6f05462f341e48d5c85c30f3c0d3c1a720ea2f7a0d3c3c701522dbc0d38b3305c22f844c6897117b2530c57842e181522dbc0d38b3307a60f1c35a83b70fce3fbc1ff82e10ca5069e0d383c70fce0b6a1e3c3c717c20e0c5ee86a501522dbc1db83c717c21b0c55b82650d8e26344b8890517b22bc446e932e878f2f741ea8ab70d920f1a1eac0a916de0edc37094ef0fca0ff48e28b33179a049c76f8585244249e40cb43c78d4a02a45b783d505aa0f1ca6f884711be2bc402e86eb041a190c1b386d917b253945ed43c7876e0fc21c1c46d166502a61e380a8852302a43a78df281530f0c5ef80a905222cca054c38305fe02a41a383ed1ec90e0e1c18bdf0a460fe61f68be087072f7c1e1829187f2069e2368be081530f0c83a81a717ba0fec1e1948f16660f745ef83bb0d4a2bc404d886f06a22e6c5f08bd90eba43d439f890d198a22ec0548bdb264213045c840a987862f7ca4783fb07762bc44378be116660a4493e817302ce5514158876729fa1a1c2cb8033086a2f344ba80a929110a461c186890d0a0f0ca478b3307f62f7c1dd8af110de2f843ae81a717ba0f7487a890d1176233c363835117b249f40b9954505621a9427d85d9041a0afc87f8bdb0ece53f43438033086a477c2f182908bb30e0c34283c3291e2ccc1fd8bdf07762bc44378be10eba069c5ee83dd21ea243c417927d02e6059c3b6959f0b2e02dc5e695ef21b513ee1a88bd92a8a1ed416882b304ea1bac32686430c8a1df4a118bda87071bec1e183fb17be0eec578954505620e0c159876d00d90e0e15891c900d9069e1fd83c30f6a1b5c8e38bdf07762bc493e86b50a3e0b8491c91c9034e061441a838307221a5a1fdc3fb17c20f0ca478b3307ba0f1c5ef85d917b21aa439f94e329a257bc1518bdc87f70fec37094ee8137026c0c940758e861ab403a446d87ca1dac27d8af10e860eec2368bd90cc22f7435289af119657bca628bda88db182423644fb8ed61d3c17e838913d62f6439f86a909f60ecc1db8fb324822dbc0f581fd023255bc2d8927d01362adc0b98b9b037e00cc41e94d7086a24341b98cc5117612c430a8829098254345ee44fb97b211b627d88c511f241448978bcd025b11b42e88593025a15fa2ecc3e50a46176c5b783b70bb1176e1a885228bb30f241b3920907265534321844d17361ab43618ab7264e56345ee82d105ba34bc4b0875d166516ee24084852075055e0ab872e80d701ac30041f381fa4c7a004c00903e504de0048136832700240c9426b801209aa2cbc0090fb50b9e00482e68b1700244c840138012004a2bcc0091c5115c6004873c852300241484567801239ba2acc0090cb911a600484688aab00247364553801235922a5c00919750b8e00482e285bb002416e45398012549229bc0090de113d600489a2815f002405744f180122562275c00914fd13460048926801b0024006429d80120a72259c00910d112ae00489b488970024225409b8012026a243c009144911e60048a7088e700245354461801212ca22ac00914cd114e0048a60889f002452544478012293a215c009146510760048a44882300245204393801228b20bcc00902f10db6004941286d3002450c429f80120a7a1acc00914250c9e0048634862f002450843138012265a15bc0091411093e0048a02846b00248824211801227d20f8c00913e106fe00489ec834f00244f4409180122782043c00913b101c6004893a80df002446a406d80122742035c0090955015600490ba8067002401940518012021a022c1bf1d6500963638d0e80431a8c5c84009801201140368021004a014408e8091049e17bc1934025849e143c02a802511550156022880880a71b6ca63404f9b6a3de2022c009008a1fac027405193361d4a027c24f009e17d40c1899b0f85013e2f48326808b0024027824f0a1e014415b80450b7228148378a0c808b08d43ef804480a328f44fc906f0625013e0b38235049e013c0bb85170a1e009452c8a87008627e2012c2b70049013e00480510aa2059c11a87c700aa014c027899b295641b43468e7d0e721cac202904b072e17240298f990422092c18b405180da01ac037807118f9009645b89e48013173412785e321060d642e88009146a28f42db81f08013093c2f185e521061774012807108a20154027805100122d440d38ef71de215144558a0d0b6e27521b2c795151108d611a83ed06c90ade2db82b686cb420c5498a3106b216e44ff43598a1e093a193c99b22c9093e12794e706b20d9415b832713c90d9612794e706b20c9c2db88b686b3420c4fc8313064f173469f4211929a29e41088998862f1acc4c1821112610c4ead78a58856f16d44ea424f9a7e0adc11a85e70bbe1fac3f6824f150e173452885b51445093e12785cd14b2539cad789f8849f1a942e0914712121fe448688bb119e3314365831311c623c4ad886eb08ea0b44352928700aa014c0278317064e1f84127432785a2009497e954c862f0b6416892e30c4e0154029805100de01c43358317118a542c20c893d1d8e050c2cb431780aa014c02787e112810c4e2e0914712121fe4971806d00d601bc03886430c8a17341898367142a16d4523431392d616dca73895c846b1f9411a42b79a7e1facb118a790b9a29342da8a1c854b)) (q (ReplayFast.packedGroup 6 0x77ca0e88cc81f309bc7bf401181f23a2c2b590070aee3fec23b8f55029a15442a4887722c62294008945a81f3054407c85731a9a04c42bcc1012185154e0a880f91a9a08e4123823f1f2a402c7bf861b0e41150624084e989c2400a145c2b311b6428c258802d05c254b213ccd4d04f20a2c274426f9fa6353411c8243048e3e547d8826f201513760268059062b13bc7fd415d89ba057418a44dd8bba400c241879720150c560558ede842f01bc0c0829482bb07ac6a694210bc2065c07c90c324421af433f40ab83d612442f08f551a9a047c055815d033e3c5407d86bd023a1d3c994879b17d6325467940ab9d1612442f08f55027e01240f585231a9a02ac3cb900b042e1e0c3c784dd28da141c41081a9033e001c7f78f150622223c1d38c6281573a2c0f58fd3062a4b6c055452381aa031c28ad00309ce3912288c17f036e3c52216c47708fa3fec2168ff489f72bb495d44db89b602a42dc8c0c89b716cc2db8be8890f247ca12426fa57a00bc39441e5885a138c265945703ca09ba236c27508c2549a21fc54d085f167c05443fd9d22399c0da8e6287f73fac76a81c11c810ad615a94ac87f3371c0ddc3f9037606dc70443f99c32070475643f7a56651ba1e3c3c717cd0fc6343873b0805018e3b495ba8017012411f831b13ce001c03188210016217a0d9c53d006506b60d981ac878f0f3c1e38b7915f20ee435482f10e8e05ac8d743c783260f1a1eac4a109461fba1e9c7f527a10f3e4de8bf0879b10fc3f743c7878e2e944de85b517950f1e2d989bd0b6e2fc21e2c3c329e10e0e4de8bca8133171c04c40838af2020c2a9436b937a2aa455285b929ce2a8a10ec21d1b610d8e1338e5c869f492c59442e186b619fa15ec969006509be26d851484030bf43a794d706d60d8c7b441f18442101209ac385040619fa080c7770e75037e07e811c812f41e40544055870600f602e83ed174a1b1c352803d16ba015457192e307761d0c48088f911764144aea8b21012e2ab413783f7229a369c5cf409780ba015457192e312061ff447c9051120222ec1dd86a507da2e9416a83e32a1a4d04921842309fe1d6c2e081cf04da01de2c985f280ab0fb45d2803d16ba421402e83ed174a00f45ae805516420f941e0948f155a0b5405485c70d8e546c48588a312221ff403b8b990eb614bc04b890d1176524c32186a52a1a120c3a787b5139e274c06f81d31f6e192c11d864f173e41745ce912b0db6097415e40df80ba0fb45d2803d16ba015459083e50782523c55682d50152171c363951b1216228c48887fd00ee2e643ad852f012e243445d94930d4a543424184ff05fe1b944e789d3084a0ddc0808835067a3edcaa2927d02fe06141018665276230a204bc1d122d2109203bc3ed174a00f45ae805516420f04a478aad00ba1b1c054951b121a22eca4986430d4a543427f8909220e43442e382d507ca0bfc3a787b50eee15f40f8852702ce168434082af016e174469b912a80ab0fb45d2803d16ba017403b80551732172409382a12a3e243c417890b11460f7c3ae83470d8e486490d8167015241dc15581cd0a5e26140e881d3094602ec2af881908ee46242c7405587da2e9401e8b5d00ee09bc02e951f1212441c1ef834705fe24fc93883c1243202a40b3816f02e6251c1f68ba50b8e0bfc02e87690b2e164c34385270b4212742e880550afe2e7c22d90fd2516083432281e904022e7203bc3ed174a0d1c01e88d316b901a606f809680bb0fb402e8b9f00ee2ab43668ba1174a1d641f18069174600f48798b5d12161ed442d813515c61a441a7866f164104d603b8ba500d22e8c01e8b5d17420bfc1df87ed1eca23ac4b080ff8cce0b9a034cba100ee2ab45d2805d173e1d642a08069079a2b8a034c541076601a41e28b5c80ef0e0c5d0807704ca1d7a03bc0ff15c60b845908743026a2e6402e8b9f0bfe01da170c2e1174a00f48dd8b5c85c31ac45d040ff85c22d744de8ba3007a2e9407f892117410b8690d80ff81fe0b844378ba485c303fc1378135173202a4297805d173e2e8436585c30a22243c1e0922f1bf220bca47860d07a2059c5909489024e29d40e781cd120e1fb428b885c81ff2d7407f8ba505c20e0e4de8ba281ff1d3c5d080ff0c722e8a07fc0a900ba2e7c09a8b990bfe2e841db87e711ca2c8407f873f090e2e7209ac2a31741017602e8ba080ef04d4054405d8fda196c35a8d8a807b0f6402e890922262e7c01e8ba107060f1c5ce403d87b201744849113173e237c01e949321ea547c556875b1642448c136405d876e0f6483187f910f6493c4628ae302ce2e740fd954d241210bc2d782e0807b0f64321805d173e1d6401e8ba10c8a43d45ce89090e9a1fe41b38ae325c647e45d1403d80ba0e0c01e95df174500f61ec83b70079017602e8b9d079e2e8403b8ba3078f263435487a5078e2c821e7c05d173a190c35189bd174626343d283cf164101763b3864307061d345d083d317461adc3d190cb289e4b7c31f8aad041a0174423906328160d9c57143d387062e843b386a50f4a19641e7d2df15590f1e3ff8aac87070e0c48483d922262e7c3b3874d0cad0e0e1ec8637174621eca618ae285c32dfc054c3f905c22f7c0d383b301522dbc1e388f9120a0e0a1e3c2e117be0f1c5ee81a701522dbca4383c915e1) (q (ReplayFast.packedGroup 6 0x9c2ab8ffb1c1a015c0088027807e002c01390070a923a2a013c00b200e003c76f803f1d1603c409e8d4d22c6044c240847d090a11dc216881b20063fd48058ffb0996209c2718b73068e07947ca834b06923fbc7e980690ae233ca008c00b200e003c76f803f1d1603c40248e0d0aae3fec0088027283613a2013c00f1dbe00fc74580f1027a00440898825115e002c80380650b1d00460059007001e3b7c2ab8ffb0aa200fc008956a8017002c7aa8027001e3b7c01f8e8b027a00e40248cf3033e06a40d58f151fde402402587d5200600ac0268059083620146c68fd3113215340b18ff5092205743cb8f7f2016094c1678b2b098a377a02cc00b1eaa003c76f804b200606ac8048cf308ea0c52026c237048608f47ca8fd302fa3dfa005c00f1dbe00fc745813d007201240b085eb0bc2400c804955f036e070c06d8f151fde4d940c087d5057e377c0158f9501a2131400082371f6e3fd423a84831ff6402c97d943b1fa6002c7bf404b9eaa003c76f8cf30356139c804403f807e013401f804b2006003c76f81b70bca4022025c04b007e178400780608097012c80384811bbe0344262805928ca3c52030d009007e144476f405982fe00fa026c17f1e29012e0c5803f801e3b7c7aa804b009a401c01f800f1dbe3d5409f804901f606146ef80cd035233cc7f784e70faa400c0158481098a106c7e992f9171a3dfa026cf55001e3b7c025804d1fea00fc2ee90031eaa009c0078edf027e01246a6818501f615846ef822d006e0c4402c86bd1fa603e43d780610efe1d9c994900b214a120c7ca880310c6019a030c74f001e3b7c6a68735065a4ad47bf8ffb08ea02aa02cc03f01f6003c2b485cb0d0e578c679404d9eaa003c76f804d007e177480184c108f63d54013800f1dbe04fc0248ddf033206a46798fef0faa00ac20d8fd321e2402c1229096809b0614025c19f1e2900fe0078950804f035401390028023442c34192b526ea384a007c0111eaa003c804956d036206947f78f150faa00fa013c0d3019a031c7d88ddf04f23912008c02702fe3c5400890070096400c240818b1bbe1314a3d402fa3121632013c011200e3a2c0a4804b20061204007802f0aa21634453880d004e3c540c084d31bbe51c4722402782ce3a2c78a9007004e4022025c02f0022401c0a9800f00963c540bf91671d1606042a48ddf0a1e01542638ff5091e4cea025c00f005e059c82b90090b3e004480380271d16012c0548011200e35342a28ff5091e47f4046404b801e40240089007005e009c745816720ae167c0a98d4d088e147486181a70a8a02349108ff508620e1404a402782ce415c013402f8022401c007900903de3c549aa94d7020a3a2c2d580278a9210ba008c00f201200440f78f150b3e2d149aa94d7005e040c0828e8b0b5635340d3854d1fea35fca9940118bd6400c0a985510b2215bc7fd8475002201bc01580d7004e03841b689c504b63e5480586e70c52142c8f984628023003c80485eb200615442b78ffb004e00447f78181037a3c52008cfd30ade3fec2c885510bd6400c0a98d4d00963a2c0a3802703020db40088f14804f21fc6ef4011846601f46a6804b1d1600e4980887f1fea377c00880d701963ec45ac8e44802311d402687f71f6e222425b84292ab5003e00885e10022009c0078ddf01a20162007c02700c2003c7fd406189de391402bc0cb09d1003e02b8ff50022003c7e9810d03163c547459007029e4c0402cc5e52005015e008800f1fa60434013818b1e2a3a2c07990070a92015c7d89293104a22bc0a985e52006032c2228e452016124c64a40579d16015c03080c901ae1452013d0070022009c6ef818b1d1615240868f151d1603cc0078fd3029e01647fd804d08ee201c121823f1f620a0c7bf4059821a3c54079801101c2003c7e9814f02a613bc2a08059100e08cc12389c12015009e0078fd3200e053c0868f150022054c0138ffb0aee1504a4094d701de3a2c2709003022a13ec2618ff509ba03e44034115806e3f4c803814f2ad6137427780f9289e391440084b72951009e0868f15006e003c7e99007004e1bf440793ca811b535c2bc9220804f043478a808d001e3f4c00881530486091c2a980f91f62402c013831720050436007801103de50840bf85510aee401c7458ffb0302377c2698e45011603142a4900708ee013474580391fa60a4c2f28115200603e4013400f9a9a1c1c392810d001e3fba086d28f06ba38942e9810c801f04c4722800f03723c52007c1311c8a01640088d4d0e0e07bc011942102fe06042bb834706c2401c7458ddf1ff63e540a4854908ee003c11d878d2015003e06286f3100e202c00793108263004406d84ed1a9a134c78a85d126aa535c93c89fb1d160d1c1b082a10dc63e542f0819b200e4a4c40d880b12da09f47bf40279fea55ac3b9401180223d540a880271ff613bc0138ffb0342401c2a08f550022148c02c94d7026106860138ffb28423c547aa81a1029b13bc72240279eaa077ca108f15029a3f4c0d081a327fe39147f7802712ee106c015414d83be508478a8f55002205320efc01129ae401c23b8f55009a0044291813102a3585c78a814d83464a3c7f741319d16401c2a4813081f33f4c11f80f882633d5401c8fd308363ec40a6917b1fa608e411f8f951efe) (ReplayFast.packedGroup 6 0x2a116c3ef02d6380a083c739060e041c22a421fa11a583a09cc6e12456006a011c0230271070e0e190330a9a3a8a0e1c549043d06c60d88d9f1ef106c60e181b11d91087e2a28e9a843b1f94b1f4207a22604b460541ed8eee1be204ec09d0d8202d422383630a71079e1c98afe808b0aa41fc80451c3d079600f805483bf1204a5e41cb8aca04020e2d551289d070607d8336834315d410040ff9e3e3c643738f0e812326f45a694e7164e16e459a408382ce092a02bc08500fa254c02884b31cfd001628b80051ada145c0028de12166015c91e89b880af145c38486670f2e256c08d82e6800b0bfc83481c1023603fc00282ff0342145c22488eb2166101c1728090800b0704002817701f61d3c36991cd0caa125429f84370a3d00168d8876906261d3c17f87b50236020c2ca800505c620a4203828b0712015a041d23d0ed2101c172808283830bfc0f641bb8f6a040417f83af21660b840f48173037d06e627384e50afd06a61c881a78236256a0d2c24d04920cf20d0c2570ac5067e1c2838700a1066e74a831d1f0105ee2ff86cb0eb20e64461414d842a57aa08ac7ed022a1e82098cde90dce378a08ec1bb038607140de8e00813f100c8a28404812b1b04253409386721162040c6851add01d6162940d058d019e1348131075e1c94026927d0e5a062c18683050e725504981809307a2073c90689bd224a02b4019808129ba0f1496e94a70d7602541bb815f27065124864863b023a16043cc84590bde1f9421c847f080e116cacf80b700ce03a403a8d75121e244441787fd039610940a68433013e049c5e985b317e5053668886e705b204f44b38f85127a3e7a08ed4a70bda17ac2c987d9237e047425d8989036e332208ec5ed039e34cc085cf6d021640d204ac08129ba1aeca5392dd078a04c49818269075e0c3402680ad006644944de8305241a1c9493e872d0e72550404983d101c2073c04a85ed0b021e7c32193370872116c0ea87e50ab201d603380e91aea4a2c48489110ff21ff403a84331612580460f407580ea30345e185b317d101d697180e309b62b9a033c409097605e407486c7139201d403340e988d6007c1e340958e5a1f6419780950bd6164c4fe817b023a10240bc8fdf09823f82040c26902620ebc182927d009a057404080e881c716d42db805481030534098927d04d20ebc182815d009a4c0c18680ad00661c94396873901c602040b088230f3e1874256843881c709a409883af060a49f40ae804d0e4a1cb439c80e10bda1e7c0cd8255046a038a0a6c13124fa09a41d7830502ba0134396872501c205340ea85ed28761e7a0aec15f0b9d05361348131075e0134074c32f01d20252098c1810099024e049804c81d3095414f4093830249ea026c85701d2320463f804d012617b42f584f9023a036c48d8070812703a4026836501d2013414a85f706d2094c08e404d84d24d2c0268ccf2b0205340748593081205e425d91bf012617b42f58a48812704c43ca87910bd2135c58d89df0dce024a098c5f717d6246c1b4411d8016057401540e9823a1ed49a58295285204c413483af01d217c439b8793123614dc0bb82b1199e501c24d843508ca14fa0bec46b003e2fc42db8e2c82634d2c14a811d0dfe067208ec0e9026204742f94131852a4dc4aa291d31b3209543e0411d823a49f40bf895a823b05f41348295269631fc667811d029a39941e880e905361a8402695c51b4a43140eb81d50ace04c4579865109ae347c26d8415119504c65808aeb0b662bda08ec2692696333c074814d009a571415881d5023a31fc640813109a613e2098c17f052a36940cf82552086323ca9d8130833f05fc14a8da5190231fc0f3853709e61194098c131077636a40d080548263102468e813082fb17c4074c17d033e03a42f787a081d3067c074891b02be144c028419f82fa067c82181a50ed21a1c2c090c3033906960be8269033e320482185a9009a333c0a68a89081205e40d1c5b9034316dc054419f84d24d2c14a87b528520ebc2fa867725f206720bec29504aa05f42fa8793033e256c08d84f4833f1ed49a5829504aa125c13495810cd61d9c0a6817d0bea1e140cd873907521e4c63f90c51b322a84272821f080e0dcc2bd94d70339066e12a87b50d0e081a0bec49704aa14da0bdc1e1001505e609b896f1775057620a8fe282a705eca808178829b1d940a64023804648840ce414f9236053c0ce415181e2146a0a7c3332379053663f87e50fb1047608e819a828f056caae41378b9209b208ac11502be134208ac7ed0a2e17ea086c10d022904c61368b2d177e2bac4418bb8822b145c3f685fb022a1e8433386690a6d04563f685fb02be1b54380854f095504362cd84d081f303e4082c9bd17e9040ea73826c81f3539c13680ef8b7202a2071c205160a198c29b40d3857e4fc2065c6451a5d032627f8d94818f2d049b0403d8b6a00f2055c44308824a4204cc2db07fd02563928ddc81071d3c04140698f5a37ea033c7c701310196018813680c30f6c071405987de0eb202bc77710d501363da86be809711dc2dd403f84ce0872001c0d1000500e60b98032801b0cbc392872d001a1e6a013cde71b3607046d640119dd63c840db9022801f10c435c400b8016401c0078edf004e38342ab8ffb029a002c803800f1dbe))))) (q (q (q (ReplayFast.packedGroup 6 0x166410a82dd03fe34cc6c8858283ff07fc3718179194e2922127cb61089e104210cc305075506ce03382dd1da505e60bc8408808f011c6fe41298f3a15c43cc4109843204a2052c33f014a3c4a016c41d260a07f496e90ad124616b2004c7b30366002200cc01902121e54162802d0b9a17ca016c5e3005a0cc4199892325ba16b2016c5e32a0210741e48029805200b421341098f2a1df400c82c5071241bc3f687e5071e1ecc1f882eb21c603ac2f9824f2a8a0f2408443f18f2a0064162839105ba1734b0a424f8f66100c1f883bf049d0b162578019092a0e441c793050bce0b142d644958bce10720aac9bd02a905f64de817c821726f40854487937a50120d6c9bd0359005e4de801688ff26f42fc447d937a12e2204c9bd081111d64de964488e726f45174463937a1aaa22ac9bd1a3111264de95ac888f26f4aa44445937a2a7a221c9bd20bd11064de8f9c886f26f48c8442f937a295a216c9bd14a510a64de8a80884b26f44fb4401937a2d4a1fdc9bd16390fe64de8b4687c326f45a143dd937a2b021edc9bd15910f1e4de8a94878b26f455f43af937a2df21d6c9bd15bd0ea64de8b82873326f46064387937a2c3a1bac9bd15750db64de8b5a86cb26f45fd4361937a300a1aec9bd172d0d6e4de8bfe86af26f45ab4355937a2b2a1a5c9bd18490d264de8b92868b26f460a4339937a3042197c9bd183d0cb64de8a84863f26f4569431d937a2c4a18ac9bd15f90c4e4de8b00861b26f45854307937a2f1a173c9bd15650a3e4de8bb8851b26f4596427b937a2baa115c9bd16d108864de8bc2842f26f44f941d9937a301a0d5c9bd158906564de8bbe82a326f4583413d937a2e2209dc9bd1675044e4de8be481fb26f45f640f5937a2fa2072c9bd17a902b64de8af6804f26f45bb401980320f0c072401981ca1ecc3be87890f2a07cc07a838d071602b400c841d260a1cdc37c87bd0456088447b8183004e12d42f940278efa1e543c9840110e22d542a4848529960e5c01340198f121ecc38380ad0efa03940f980fd031e062400c40fd8f121ecc07a877d03e603f41ab87370b4604f207ec0f5015a1e243d987070efa3e841ba40ad81ea03943c4877d0f6607cc3c487b30c0e0d541ad80ad03062022056c53b0a7a09ac3d980ad03d20a3c14681950b4e09ec3e9868d080903d63c4877d0f6607cc07e906d0e7214f413580f503c602b207ac7890efa03f4072906d0f6614d43de938310b21e540f983b30b3a1e4c1bb813b02be0b9c0c483270b4e168c0ec827f02a212f4a0886931b1e1eac12691fd0d420a3c10b805501ea044c7708f5703564042089c4c714fa379207ac8ad114e20ec40e88810b7a2bcc3dd88ff10aa03d47398e8d060e3a4a07ac113022e4b3c07a831f1dc23ba4183c241213105463be87950f2610044388b550a921214a65824d004f36ac0a8802685cf057c3d9906d0a6a1ef43c4877d01ca07cc00c827f8fca100a00cc7b300320a9c2768195281a09fa172c3070839085e6d185450a923a320f1c5cf289207a2056c53b0a7a0c9c20e8033015a04f62f38194820f0c3401940e58fca039207ec7b30a76318a072c809137a03f41ac80170f661e24072807f2706041c3de813d0b9a01fc20e88c712a904f62f3841d118e10141cb84bd07f5039607e8217028e06744de80fd06b2005c3d9877d0f121e543c981851f421cdc37c853b0b461ef4a3685f31b520394043824d08063fa47f68e851fd63b54242815081fb0d643d9877d0f121e4c12980fd0c8e05d409e81e32852365ca198473083a1aec1c6844d0bce1884a7f8050827b26f407e87e50efa1ecc3c4864704a60d6400b87950f261cdc37c853b0b4e168c97c87bd0eaa04f4173838d2096101496f8325062611c41728489090e17cc6d483e103021f54aa88055184621d468e84d7048a012418a917b02a226fa18acffd098a376a172c9bd0f2a094c3f280fd0f661cdc2d1877d0f12191c97c879306b2005c37c853b0f7a1d54173838d0626412c19382e50bde126c49681db1b490b964de879504a61f9407e87b30e6e168c3be87890c8e4be43c98359002e1be429d87bd0eaa0b9c1c683132096101496f85f3088e123c58282e48627014429b94a10be50b9e9c1824d080651cc7f48e850a920b9a07ec77d0f1223dc18987b301fa4be2189c5e7032d0b964de825306b2005c3d9877d0f2a36946d482e50f7a0b9e4de87cb06ea0dbc5ea8aef16da25c459842e5937a0f441a287cb06de2f545e7840b17a104f61728edb027a3a22172c1430fd10b8e24184851af90b863ba82fd2482535cafc904885b74a3ca6b9240859f535c1b941c1860e403201fc307007d04e663f80e70271009e7738e09035e3af41fc85ef0bda3b8c77281811c12009c26291cb11de225a084c199033a04240e042c583fa2602154c17f0b5d0a7e0b98ad0852726f40938b5a81931b1c06486e88517047c13cc75d24ad09be37a829a849b0f741f28b1e80d314a43a280688497213c54742498ed61ecc3a785750f6e4c72065c7590195091e32392648487049c2af81cd08b602dc663423f85e20fbc1ce423d8a4e576a010c64522a622f40104239a082130481a41ed839e01da083d06b0b96041c0f640f98b92171c07c408d811a06720f8c1f106e508dea2784511ba601fc6e142358792) (ReplayFast.packedGroup 6 0x1ae27a87690b2617442f990bf0a6d00ee03980e301dd001e1f681410766001c1e887b320de09344b088fa800f043400340098f6625840d0400787da05041d9800700120064837894f089e1044a4589610c1900263d9824b071e0e24307400787da0504115824b0712100c0a083ed076e08ac12583890f660eec1d98eeb0012001c80f8143007604641958333066e1e047c0876706ce4094359848500d64ddc11880312a32115c03990130c1616e45b8406b8f660cac3c0902506663e0408c876d1f36118449e86290552030c80b8f5d0a960354244901a8077407c1c487b30e9e3a54078803b06520cd42a187810ece409435990a51f3618a480b910b097e404a01dce9507120e443a783b3215a3e043968301159a1e647cd937702224aac2ac400787120e3c3a787970f060d9c39a90250a0e0cd474a830306023e040038acd048220847cd88391cbe08a40fb806b0c1641ec8094009809205041f683b704960eec1d985350a7614f413580090666093c4648f8101be556c3cb807303f600ec7ae9013204a103409f82410c16004c5c38b712036140405540098a761cac39c859d215a3a540fe800701e20c9c004881b1e4202240b6424f8e5605043a7879907220edc1d98333119201cc0fd94072026093c7ae840d062e130480d424f8ae2062c524424b8e9e0ecc4a7844f04963f6420b84151eba00ac00685431ed20aa406f82cc8497100c17e85751f6648f447582e106fa3a0a115c7b307da05041d9844b003241bc4a7844f0822179c115840508060bf43d78fb30ed60dcc2d182c104fa0662115c141076e4c7411580730b722c5c0938b6c84573b3c20b8ebc83ff0b6c1b940698bfa01a204cc12f0fca026204ec5b9013a09b20d9d0251dfa06d4796418da3ca57348f1404b977a0b8c025903e825f1f943ee4073831a0154115874107da2dac097826d0b6a2d8440481710eb61b1c35285c90e160ecc2e68073162a2b541c4824e825f07fc115407380aa0fb45b5822b031a04bc359807316c61914503836b0dc606cc0ffd06f0b6a2d82097c22b0db606cc097803d16c106ce1f68b6b031a1b1c039834704da06cc5b085cd20da01543818527136617240938a750a8a3bb20d9c03d045506360868b6680e70fb45b5822b03662b5c3a18ad507be53445b3807303d64a94428885520a223fc0c641b39c2e0fb45b5875d068e08ac35981b306ce530c3218b670d4a281cb098d2f06d6083416886e32b5106ce1f683df16d506363dd866d2ba905663a08054828b1e7c00c8798803f0d140758b85076e051458180a9003e08d2075c14516060f040ac91bb1586063460982d506a204d4054801f00564b9417590e301d602545dd8459149106360a28b0302b2001635a82ff053e0ac4134927d2a8a0f043da874f24aa16c47d989bb030a162c002952704dd05660a28b0311a605145819271031a05645dd418d8d2a0aec8924159815216e41a24145868a0eec0a283c308d6002a0a2c345021a304c97188ff10aa240445d8cc5170a06cc12f8ac304c2098c33d867504ba0bc41dd874314b6297c220814502b207fc952898b16920e04125846b0016164c1408bf70056103c8f480f3031a190ca858c09292a303c43c8ab50a620f4a0c6c44125be0634607424b853a0d14375950b05a2106c60486bb0d8a0a6414b8791031e3cca0ffc345021a304c9718901117606cc33d867504ba07ac0ff8159063607ac1a2810d18264b8c47c909111fe216c5c281b304be2b0c17883bb0c861b146048645181e1b743b392df0c762d24125820d230e0d348904159868a043460992e311fe215448088bb170a06cc12f8ac30cf619d412e82f107761d0c0ac8323169207ac149829d8c864b7c3628e47181d0a4e1a281ff8dd60b44876810f015105161a2810d18264b8c47f8855120222ec6628b850366097c561826104c619ec33a825d05e20eec3a18a5b14be22e48f481ff181e05145a492df292a190c604816918ea1bac5fc861101ae0b4416b847b03d60a4c19083810fee1fbc21e90ed17750a4e16b83bb18ea035c97189030ffa0c6c1498420828b07fc6078345170a0bc40d986750e860eec08688b923d2304c97189030ffa23fc42d885504c2098c12f867b14b6297c1bc92a502b2448420f81eb01e6051416c82d72c4a302414992f306990a4e63a8bf908f619c41e695c283ff0d145c282f1036619d43a183bb021a22e48f48c1325c623fc42d81ff16920de489087612ad107fe1a28b8505e206cc3a183bb021a22e460992e312061ff447f885504c219ec52f81ff06ee107c210898b06420b640e7814522fa31d427f846b0bf507fe3b58345021a304c9718901198a07fc23583450f3a1e843a686432a1630220ffc345036619d40868c1325c6240445d867b04ba07ac054801f0f42190c2dc86eb178a2eea0d9cb85068a043460992e311f242441eb839a831b4a3443c415985de534a09cc29306c1037e0eb818b00e216642f68159031a04e439187310e721cac06f854b00ae375209cc18d0b3217b40ac81390e4a1ccc396829d190e037a09cc5e102fe535c0c685ed02b204340d98139239906ce08685e10b5617b42f581b3097641046fa8d911e5613140688583286e411440a84831c7906ce2f085990bda17ac0ff82c503661012162c3ab072e00420ffc5ab00e2)) (q (ReplayFast.packedGroup 6 0x4c741c340298f8e02741ec8028813b0274051c3ed069502761a3809d06b6172406680a307e61f1c093834701fa033c19c85b329ea0c1c90c868b04e2143c89f9547016605bc05740cf8b9a02142038ee6819b0d1c066809d813a0d22066c35b01fa028c3e38347127e486419c816707e614a42e487630f9a16cc485890f060e228c417850f0485028e1ad838724c6172442d869a813b10cc1f4839506b6049c1f6834b0b920ec419c85cd010a100c7734095815a0c4c02fc5b304f500c62c985d10be900a61ab8109001b499c1a4400980560ecc02f80291eba105c7ec8031030a0034004957f05060d0a004c1851abe05c400489ab013a50342d2877a806300a41d980310339002600491e2806300a47ae8deb019a105c7ec805f0e9e0c44015811906663e040188471014605d404a82b5295a3e6c1e5893d027e3baa051c05f023200ac05194ad24e2578a051c05f00523d7420b8fd91bd60ccc7c08119019a0c4404ace490116028c407883725063e6c47689aa8063056c12b8f5d1abe270c72481af1166408a014c029076600ac02f817f185e3a540c08deb0622000c09785370062025426284c72036123c809409587060a3c02a85c70a92052c8114031896e33fc80f81490a92316408b40298052017c0bf8e950622000c2ce841d0bc2407c0a48549022e209443985bc805305fc02f83b3006200a202fc0cf02fe003404a805e819f3d7420b8fd9019e051c02f40cf87664dc404ac01718cd017e74a802b0766017c071831904a20a141058fd9012a01bc0ae876b0c3d02561d9802b00be04ac071405f801a005c001831300be02d408085b30159017e00683b31bd60674a73801700060c4c08084c5025e406c18e85e516c9003601583b300be3f6420b8f5d001a474a02fc3b3005655141ca8e95000609a4a75818d1dd602547c080e3077a017a04acf7302be04aa015c0e1012a0ecc2068f5d02be00ac48d84f48057000c04a83b3081a3d740708deb03ae00ac016c02d0be100ae01580cf005a407c0af85e5203613141658481102a2274439850d0b7e32d42a284eb20250386085874f06220ecc2068f5d012a00ac00180e1005a407c0af8d5f03163a540c081491e4214842a480f3104a21cc07385bf20461c1c2f28eeb2036012406b84c12836404c12284eb0365042e04a83b3081a3d74016901f0006042c0c58e950a9202b2085c095076610347ae802d203e000c1da818b01c63a540c0815d0432152401340e78b3e16f204ac1e11fb102162c289b30b5501d61f793810f99019e79581b51df500b60eb812901ce17b404a800b00ce0fb42f085eb02c200b43cb80750e12005c0d6802b072e408c65a85c708fa0edc5c0402d81ce075c033809507da17842f685eb02c2042c1cb9023005a14dc4e2825b23061db465a8593083a12ea016d023010a164424c8d4f005a32d425d410b82c2039c04a80758b3209940eb8537138a01d448d40e781ce1e5c08540e7812a019c1f6840501ce555c20185ed001617842f58101035a005c2c980f91b2208e424891fd111d042e04a806707da101407395570bda17ac6fb840306be075c2f08161039e1d3c1c2819f005a164424880df02820b0cb1088fd026612ec085414183ae178423c4067812a17840738066812b0f0c2f685eb0b3201bc2c987830f1e0fb42f081d70a6e063c0c18087049a100c1298205082602542d6907b149205e481141339982334c699843f1311039e073812984ae01c2088c0bf057904261a583e306a904060aa83b500e503c661484e716f503be0a3819c81d7000c00540e38336002a06ac76507fe532a065c00310c902ae324864b08ba084c317409d836224ba01dc9031222419a019c5ef0251006e13487b5020206ec0fe81be800f015c616400387da001c0018193000600ec1dd80e301de1942001c10d000e0ecc001948f0036026c01983b3000e256c1c7892b0076026c90c816f02e61ed43a781a90d3e0434071858b01d60a4407c809d0b7257042948b250d8e250a019c0070766523c90c951107a206a43dc803b030a0d4402680e305a20aec055401b800e026c00d80030076001c1d9895b071e24aca47921902de05cc0b387b50b1607f407180eb05221b8c03685b9013a09f4592953d2911006e00383b30006523c90c951107a206a408687b900760614019833301360d4449180e300360b44055c2df056603ac14885670b7257045da80cb176500ce003809b0766001c17f833d291e48640c2817f0b8205bc0b981672a220f44150810d00761ed42c58203109a038c07582910dc601b42dc95c1013a09d45929297024e30f448783f70265000e1d9800703520bfc3a7810d0f7200ec3da80ab000603c406a8df9216653d4302817307a21dac3d7838924aa3ecc1b981c1006610c40c284b1034a165c174821109ea190c14284d916362fac61e80e302fa131449a826d176e1d6c15240f182de53da06ac269000d02ae17f80ab1ec9030e331844d155502ae92a817f24f9000e00382ff021a1ee401d87b507662b449298351053e026c7b283d101c60a444b087af071249547d980eb0b7257040c28527280e162c09b8bb31562278c13682d5252e0134100875b121a242ca568e05167e009466288a302121c3c8b480028113074409081c68077001c1d98358800f0edc00394e70075) (q (ReplayFast.packedGroup 6 0xf440b387cd1212441c9b0849d01f900c694382e68043237c46e90630ff2414487a870d0e2a1d6c432839d075d00763a781cb011d004e00e91390a2614642fa8031010e152c0b180132892173c2018a0f1a020e946f784df02a603ac204804e803b00743da87b10042100a00ec01d00430e341c584f4803b016c067827f07da143c3be8789003a0e9c2838d9d0cee01741e884070a4e0484289877d00321e4c074926501f247bc94b80cb004100762898519010e1f9420183c30a2614642f7801d138a056c0cb401d80b6033c28785130a32021c3f285ef00ba00643c98e13088e1e4c1bb84ff07a2007453980a5080e100c34782b909ca137c0918003017e0bb439c94290d8e0c240598295121a242c21c80a11126216c21d8125025209b4928828c8253127c2644125820a49441fc4123800611ca02dc77d0f121e4c2f785130a320484287808703e6016c2288093061e0e9c1d1819680bb1e543c9857f00ba258c582405d8f2a15fc232953b0a4e033c3c9924b07a24154091805d00431df43ca87890f2613fc3d485190242143c04381f30041048e3ca857f08ca033c3c9924b00320f4409185190242143c07480870196444c59b85b9069d032e06589088247033c00c83d1024603a63f2812101d1048e9af89090242032e3fc80ca8043110c0108125015a048c0e14021812210041468021027504969af875d05de242c48495db12ca044a091c30d0c8a0542065caf30195048628985190a95027612a848a810b41bc257950111ee16a4042823702ee0484201824d02460794136809d165d048e2dc8bd7167a000c0938ed51dc206242638dac8243540447b906d095e08dcae2906f010a0f3c1c1813906da0d741f484031dc215342638e61030a36b208cd06b0bae05d423440398f6a1d9c3a7864705fe141c36e8e312a5e10d41118038822f0c4c1bc83f880af1b9402b400da1c20032002c005001904563728586821b0434006410f822a0032085c2a30019042637286d0820f1b9423e4103ab66003207ec751001903ce372964281cf1b943c540e38dca18ca070c4ab001903563728444819f1fb400640cd8a2e0032063c4a50a1e1f14aa893cf09f21b6c885953681670c2c0834005a10a0012057c4d50325026e3f2836e8107000c6d3407d8006232a019c5eb0065006e1df801a80eb043c243406580fa019202ec7e508e9014e001840a808f1cc4236400d801a011c1f68bee801b014c023800d000641e45ba85b701360172029c08300ea014c023800d210a0fb457a812317dd015e24980572449020e0298083068e02bc15080d500e902be0418075008e212455c40838106011c5e98053068e100c6c180750106049c0578585008e17344a58bee815f202403a409d824e0d1c77585851011014e0298083a0de01d2029c05300eb011c0544053808e2ce4029804717de1dc410e956480a7011c5e98053003255f4023800d000644bc48487f9118a2f8c5ba886726ce2bd2029c00d0006002c1e1804717a61f1c0068b7510ce02bc57a4047808e10cc1f68083013a00343a085b508de01d2023c0b300a6020c1f6809d001a011c57f886700eb01d45c040b380a60fb4041809d001a0bf41c485b5001a000c89789090ff223141be8c0481075714041800d0b72539c5b340838106014a057c7b3079209243d780a30da2076c0fd408387da02742e480830019014e02980af0019020e2e6808311ed02be2dc810281470e24170409d813a539c5e4409d8b720032029d06f0ede014c0238c1280a70034001874107ca41bc2da8053013a242483187f90f76231403a95c10cea30145c0839b03cd027683783e5040d01d6006809b2b81014e00685b520de000c3a08433171e048c5c08aff000f0f0417f87690b26001a023c5b500190026004800a80531da434384530a4e456a003c1a9000e01aa006c00d067203f42d980ce801b41bc0148339001a02741ab835b0b92014c1a54029801a17141ad400d814600340148338801b02741ab8047001a12bc3d983890f5e168c208404786b602bc1a5875b001a011c1a48167070e005c1788074815f02741ab80538ee21f94ab24047801a011c0bb8338808f02741ab925b069600a61ad875b0b8a00340b380e12a39003604e8357001a0d2c3b883e6801b0d6c2e48809067202bc1ad875b013a0d5c06680e3001a116c7a5805306aa08341fa80471161003606680af06b602741ab80291212441c9b0849f008e08340068052808f127c183849d0db603343e380470a4a1012023c09d06ae089c6588692805300a4930835a801b02cc1ad852f0eb6156c2af8121024a047c3138029019a21b404e835708520cb4183850f01e6140c44c88951082011c00693610ff6243c1fa87d106aa086c33d926703ba23d41a4400d88520cb434083d5041e07741aa88f50019011e240875b008e22a407380c7106219e489840f39e4613bc5ca85e71e49039e02388a90391038e19c80cd06b600a4197862d01c324248839361093e033ea738306819b02741ab816b29b60d22059c02906b61d6c04e83571142228c883890b07ea1f441aa867924ce4d840b58348815f00a41ad80af29ae02cc1a4816b045a21b465c8f1d07420e1c38c82ed0e9e0ecc3838f68816702740598356815f02741ab80af069202ce1829258815f02741ab835b045a) (ReplayFast.packedGroup 6 0x6cab7807307de000414785c700aa00343e7890900b21c5400a401b800e0a34085801b00e60004147804920f1006e3e383c10066006a00ac0730e4e0ecc0224007802a09b4003800d8d8e1b2c0068220800f00541368001051e171c1ef875d2a9e242c00380730e4e01240854007802a09b442d8001051e0f7c3ae800704f60bbc735820d222208842ff89a500a9001e00a826d068e001a00ac3470b920f7c02d954f1216216c931827b121e20bc4518909024e1d743e38001051e14bc1d889850abe01cc22d804d24321a0424e867d094612840b38711011207340e980b7002a0334081401588ee0f7c3ae8425042e01542a3952105ea0bdc3f987ef002a20643fb889101760b4c719845e80b717243e3867900020a3c1d88073118201361a3890b1212216c883926326c256fc13d404987660e54001810100920134146805b0d760824aa68e170186088403082e72b1a0b7408d83910675016e146951f1212242c3ae82f300aa06542fe874500d25484136906f051d01360018049051a547c484875d05e60e5408080550c860d9c0ca85fd0e8a5484025c001051d01261ca81010e9e0f6400183b30f8e3ecc1c481eb0412111c0ca804900aa265445f9051113613f494b90f5044217043ad839f04d90116039816b00aa14ac21282170b3a171c45a85a10a661a043398679094623cca8d828d121a242466288bb00b20be417d87f30fde203c44c8833014e043417e807307ae1d3c1888055008a012c0ca81f5041246e40fd8cad0c0e3c32025c7c70e9e3ecc1c481eb132a0126321864500c6028c110404592c204d427a805518e255340ca92551f660e240bf818501f607ac61e95e3132a0b4461393a6804b000c1f683cf0d8e1a9c24f8167055603941f285c72a36164c484890f220e20bc2d085270e26011408f88e7039e106401284ff0ba217ca022c5930ba254ea01fc05f015900ce0b9827306f500be24b848a803b0074a0a402d86da0fe41f08043051900861b58937078d00661d98359002d0006278906d0e461ce4395802d0a2614640198145000213d44d882550e390006ae285cd005a033400080330bea00fc00b906d0e561c8c0a286430032143c6e984ff0e7220240b384f1095e45dc1f687b3005e535c0c3899309ca12d470d87cb0856039c04d86a10c3256c4463824d004100be06683ed02ca1614133862501ce1b6cb048225005e139404f92a2807f173400080330bea00642578410806700b428c851320da1ce427888090bd2166c1b481f9006601942a58187068100ce0fc873904ce00fc0f481e313623752016d06d0e561ce4ae285cd10120a240ba84af000245dc1f687b32b4217cc00c80cf02ae1e444af802d253e02f406e80d906e225ec0638d21009602142e480f704d900b66e18071029a0302000c3ed095e1734ae2880920da075c8bb818302fe06040f787230e721cac0228033080609340168dc31ed2071400b8fe71fca375c0008e84808b1dac1f685cd2b8a13c483682e50e4600cc01681f126b100b600c802c806f171c2e483f920de0f82017c2770ef60672008c2a7002217b402680491b8a3b9c78e90190286017402482a7008a036c00885ed1b8a3b9c0269019005e155c80a84811e3a075401b80d1098a50dc407881503be2274119850d138201fa017c2a7002217b46e284811dce050c78e93f907fa062c6f380d1098a50dc017880e80930a9c0978809009a00442f680670aa252d40248ead1dca3b8c2cf848101524fe42a28e611dc2062c02d944e8093011409782a701b600442f68067296a15440ea804d009206dc78d806f1e32050c2ac89c109020c94119825928be035c787406f825e0a9c02280db002217b4033807b0afe15b407f806308ca01ba033c011101203e4033801e80ff37146908ee720323c748108115028612047cc808100bb01740c5807f07f9020601b80d1098a50dc4068f3880cf03e42e2809a809b17bc008c01100ce06f4026407fa25a133a03dc1d501c2043a02ecdaf036a379a02dc4a52aa101364c38f20809704c46e44045823a0112007c3a7074a033c1f682690f6a013414d934b18fe0a542f185df001e03b4ae2804b0ece016c04086412a5e159c20387850ef223a4123405b8bbe0e941f690c500ba101c02d912a80bb43141d2803900b71e4c0d3855880970e9402590a5291e12c2025c3a7074a0fb43da8081080e016c02580ef0ed60dcc821808c80971dac3c987850095016e3b5874f22560e24025c64701ce18141b9400f819e0e9400782bf00ba0c9414a948f029e016c02685df0bc603c49a5807b14f617442778585163629bc0258d791f6d01ee0a785e301e202742388b1b0a0a225c40682cb187901760268c7f0ece13bc320405b801e0e94a478295009a178c0a78c3d098a2c6a007c3a5052a09a414d86a1009a177c2f185c12696333c1f684bd080e17442e6807f00f64974007838901dd013e0ca8383044201041734031800626ba007c76b016e07ac1d383d1019e0fb40b387b5191e0dcc3218779218a003c0be9297121a243c66288bb105e18ac0e4841b1a3e09b402a8005132a16d45d94005921a22ec1a883c3291e00c40ec83dd2a2a0012018c909220e243445d830515a2059c1e1948f009e4d840218673093a56c427f91f50061013e18282690f6a170c3ad925315a2)))) (q (q (ReplayFast.packedGroup 6 0x2c00b80110012002c0028017076a0ebca738003001e009a008c3ad062a0c4c0b580430035002e002800b075e41e4000810480170014004800b0002539c001800f004e0014004800b0002539c0018097001f1f5c2d983a880170eb483c8001062500261e4800912c20bf409a80050f8e002c007876b07123ecc00884051da612c400f81fe80230f240048961026a002c00782fd071246e427a884d129e01b47d992550ed61b8c008848b01e6015c24684f701a604441674011800a1f1c004800b001e0f2417e8389237204244b0874f2256018c2cc85df0bda001c16e8a88801f0bf41e480050f8e0e244a7800f247a234400e8404801f0f244b0813508ce01440588389129e21340368fb30db600143e3812d03ae028c0cc87b504ea003a005c0090792002c096801080170f24004800b002335a492a400b8012002c1e4896105fa04d497083891f662494426894f2372015c0368111005e038ca59400b80121d3c1c4806280130f243a78005006624344858cc50052190c1b380190c8a539c00180370012100407a84630b6601a40f5839906ca1ecc3b4854300c600d4180838f0c1e0462004c037000a1f1c018840329ce000c01486430066242c42d83c900021b6c92580f90c1a00247098d03041a002c0b3802d06a603942d98104801700141f280110bce13bc0c840098db600141f2800b0056408c00483eb022a13bc31e40378062539c00180290c860d9c00280331216228c3a7802707f611542d9875d0ece492c1d48145075e16242e481270ab900c6a738003005200643228643210a00c41cc85b301e900c600287c72a8a101c01c927c803300a43218367000a00cc48483c907ca1f1c04881130062000c36080b5015e0d8c201813d05e601640ec80192406178c20e40318052190c1b38037022500a60028033121a22ec1e483e500620b4416a802900760e4c90482092b1a000ca27829525ba529c35391ed279e03241ed403b879206ac0899557000600de2d9800103b100a60028033121a331445d8031006e0b54168890920c60f243e386a32b6213fc0148003240602bc845955704ba0dac1ee816b050d00a60028033121a22ec01882d51212441c66286c722a60dd400086e30152171c24f803b05fe00a400a80e4807700142e382d506ea0b44019890f105e0f943e38403004e48dc83c816b016e10640e4403785a20f2409d80d52aae56340019153012100ce1f2951f006e4a5a018c0050d8e1f1c31586ef0cea1a9c35184ff00060e4c90180af027a02440ec816b11e5008e3a69444803f174403584f524aa05fc03b400587da539c00280030b6e007a002c0050037539c001400580360f3c25b8005210a01d200ec2ff07821ed41c488eb247a1dac93e87af24aa19fc4a78593003a037c0e0837317d618c4023401b87da006c0118b7929ce000403a4023804600c457c85b5003d00c61eb80230d4a006c0d6874305e247a40b5801f8002007a011c01b29ce001200dc01b07da064cae280030b6e007a00dc3ed079e064c1f695c500e9006605a8deb24064b5424786c109520f241c983630046247420e8eeb09ce26ac72482a90bd6022c0628e95203e1524532401595a2494c0b383d1043e4d82006c5d107160e3427a80770a6e1194ae984d32969001e0008408800b0014001800108fd001604c85d50fca473a001c00500060fb41c1400587da000c01e80011775000e0868001000e001400183e5002a2ecc39f8053135e53445da8137025a2c92003c3e500aa00140038741001a17042da85c904da006400286a50006020ca688bb5073e2c9200cc177056e08ba006c0050e8200c2003c073000a000c83c800704da00348974007800e01cc0028001021621145584007803200040038073000a04dc2e383ef0006448c5da86cb0eb2014c40b8bb315ce08241b383c9046a1e4c33f401980e600141f7800300764564284800d92121fe400c810c800f001c0398005001a25c400a800115cd00662668054802b00f4002400d800e01cc56780050772000483c8b24800f001c1e48073000a000c1ec800d0d4a1e9402a8a9b0e821c6c4d7807d0eae1d6c2e08b2904da385c10a85930c2636a408d806a801b00141e48003019e002a003c073000a05642374005801a09b43ad8005021a1b1c003827b002a012a003c00d04da17243ad800500e60fbc08686c70fa2242438b8054800b0434003828d0f8e006c00c827b078255bc0198007051a0f94006826d0b924a5c842956f0f8e00141a882b10c860ba4027401b85aa006a00cc007051a006400dd1bb05cd00661f2800d04da172494b89110ffa006421181d30d8e01e41c0837f084a085c150804d00365714147401b87ca172494b8909220e243445d93610ce64a1c703950c80330c44003828d07ca003413685c9252e243c4178909220e243445d90d10d8e109410b83b30032523c14782e7009a0b5404493610d0219cc1568e77250e543411d80b91c0d003602282e707c6042c00d827b00020a3c0068007051a1f1c2e3951b121a242486888bb220e418c34c8073009a0c143da8048809b1f1c0b38ed28093000414780550a560b9c16a87770b421a04339812d0ba20abc943950d009e02dc32184ff2ba652dc0498aaa808b006c13d8001051e0034003828d2a3624248318699237601ca00dc007051a) (q (ReplayFast.packedGroup 4 0x5e002907900161f1c1fd80af000616cc09d40138dc60994002800b0066242c42d83e50d8e1f1c3ae888727e6495ca0481cf041a047c16882c708060f0c2c985d10be6004c6dd400d800a002c01989110ffa242c42d800907ca0fe408b83130eba107c21093f324ae0b4408381cf041a047c2e882650dc60b242c981b900ed002e004800507ca1ea41a3800b0aa2003400b8019121a242c48488cf1176418c00d8313075210bc21680a90e920ed41cd884b047e19d4340826104c60f740b49123073205ec29687f1111620fc05595b1289a4a2a00dd06f001500661f29113000204b41cc401780360014363951b1212418c00680090b6600460138699015900360058009000a1b1c1e18305291e064c56880030d4e00342e3951b0b6624341ba88bb004a543443e84ff0ba207b2006c0090326000c353830515a255ec1e1948f001600141f283dd020e00442e0839f0b2600341cc8759008234bc0ec86430045004635383e50d8e1f3c48688bb250e190c9258593001a0e64011893903b1002e004800507ca1b1c3b580070f9e243445d800b0f6a0f0c1588305291e55ec14f819315a2000c0b386a700224a1c321801705d20e6449c81d9160a33743a540178b66010c0724011878a010c1ee400f875a41e418940078f8e001a005c0050012) (ReplayFast.packedGroup 3 0x4fcc92b820d023e44443b483990bfe17442c98581047a02a2006c00f0022003c006800500161f1c05783e5000616cc3b483b30066242c42d85d10b26009409d828b0aa90046002800b0066242483186991216216c00483fb0eba4fcc177820d22221acc2ff89a50021003e002800b006624248318009001e0eb421b80590021003e0058009000a1f1c00c400d8016002400287c7001a171c83c8017003a059c00780130035003e00480050d8e1f1c769800f26f20daa00ec005001a005c3ae85c7001600241f286c70f8e00740099409080e0b5401083c30ba23faa00ec00520f2002c00487c700370eb400cc0af007d))) (q (ReplayFast.packedGroup 2 0xb424f8167002a4c0c76982ed00da1b8c4b290ef012100460028009001600cc485885b001a003c3e38011062a0ec41d680af01290046002800b00662424831890b10b61f1c9318699075e02bc00185b301c9003e1f283f9089209e4189400d800a002c019890b10b6242400483e50f5200341fc83130eba) (q (ReplayFast.packedGroup 1 0x4a7380050346000a002c001000a002c019890920c6242c42d80090d8e1f1c3d4800d000e003c008831f07c21a643ad852f07f60f0c15880af0006) (ReplayFast.packedGroup 0 0x21a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34433 : (runProg 6 (evenMask 217) (s34433,get4 s34433 0) p34433).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6707 := (m.poolC false [46, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h86 h96 h103 h106 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u39 := (R u103 Z1977 103)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34433 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,Z7757,(R u1 Z4 1)⟩,⟨Z899,(R Z4553 u106 106),Z899,Z899⟩,⟨(R Z1601 u96 96),Z5813,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6901,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z171 68),Z3633,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1113 86),Z4713,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u4 Z1836 4),Z6146,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),(R Z7117 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3877,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z5395,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2046,Z6410,Z2046,Z2046⟩,⟨Z2906,Z7297,Z2906,Z2906⟩⟩,⟨⟨(R u78 Z680 78),Z4314,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1406 32),Z5562,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2238,(R Z6670 u64 64),Z2238,Z2238⟩,⟨(R u124 Z3087 124),(R Z7538 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3417,Z7794,(R u65 Z25 65)⟩,⟨Z954,(R Z4574 u106 106),Z954,Z954⟩,⟨(R (R u32 Z1629 32) u64 64),Z5865,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2608,(R Z6931 u64 64),Z2608,Z2608⟩⟩,⟨⟨Z228,Z3718,Z228,Z228⟩,⟨Z1129,Z5221,Z1129,Z1129⟩,⟨(R u53 Z1888 53),Z6214,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2753,(R Z7162 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z500 15),Z3966,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1311,(R Z5444 u106 106),Z1311,Z1311⟩,⟨(R u112 Z2071 112),Z6474,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2932 121),(R Z7369 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4368,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1473,(R Z5668 u106 106),Z1473,Z1473⟩,⟨Z2321,(R Z6730 u64 64),Z2321,Z2321⟩,⟨(R u124 Z3103 124),Z7634,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3501,(R Z7841 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),Z4618,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1723,Z6010,Z1723,Z1723⟩,⟨Z2665,Z6992,Z2665,Z2665⟩⟩,⟨⟨(R Z328 u79 79),Z3776,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1173,Z5290,Z1173,Z1173⟩,⟨(R u46 Z1935 46),Z6282,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7196,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4232,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1338,Z5477,Z1338,Z1338⟩,⟨(R u46 Z2141 46),Z6544,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z2952 57),Z7432,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4406,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u78 Z1532 78),Z5697,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2401,Z6796,Z2401,Z2401⟩,⟨(R Z3207 u110 110),(R Z7666 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3585,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1041 53),Z4648,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1789,Z6078,Z1789,Z1789⟩,⟨(R u124 Z2703 124),Z7044,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u68 Z371 68),Z3828,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u86 Z1212 86),Z5339,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u103 Z2008 103),(R Z6346 u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2847 117),Z7257,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4274 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1375,Z5524,Z1375,Z1375⟩,⟨Z2216,Z6602,Z2216,Z2216⟩,⟨(R u57 Z3014 57),Z7462,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4482,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5767 u106 106),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u112 Z2487 112),Z6848,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3292,(R Z7722 u64 64),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3357,(R Z7767 u64 64),(R u1 Z12 1)⟩,⟨(R u86 Z908 86),(R Z4558 u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1605 u79 79),Z5827,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2560,Z6908,Z2560,Z2560⟩⟩,⟨⟨Z175,Z3642,Z175,Z175⟩,⟨(R u86 Z1117 86),Z4717,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u68 Z1851 68),(R Z6166 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),Z7132,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3882,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5408,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2054 u39 39) u48 48),Z6422,(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,⟨Z2910,Z7305,Z2910,Z2910⟩⟩,⟨⟨(R u78 Z686 78),(R Z4330 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u124 Z1424 124),Z5575,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2242,(R Z6686 u64 64),Z2242,Z2242⟩,⟨(R u124 Z3091 124),Z7576,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3424,Z7801,(R u65 Z29 65)⟩,⟨Z964,(R Z4584 u106 106),Z964,Z964⟩,⟨Z1659,Z5954,Z1659,Z1659⟩,⟨Z2623,Z6937,Z2623,Z2623⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3727,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1136,Z5233,Z1136,Z1136⟩,⟨(R u117 Z1905 117),Z6234,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2758 53),Z7173,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z517,Z4192,Z517,Z517⟩,⟨Z1316,Z5449,Z1316,Z1316⟩,⟨(R u57 Z2086 57),(R Z6492 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2936 121),Z7395,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4381 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1495,Z5674,Z1495,Z1495⟩,⟨(R Z2342 u110 110),Z6742,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7642 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3539,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),Z4629,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1738,(R Z6028 u64 64),Z1738,Z1738⟩,⟨Z2672,(R Z7008 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R u4 Z340 4),Z3784,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1178,Z5305,Z1178,Z1178⟩,⟨Z1947,Z6298,Z1947,Z1947⟩,⟨(R u53 Z2810 53),(R Z7201 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4245,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1349,Z5487,Z1349,Z1349⟩,⟨(R u46 Z2149 46),Z6564,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z2956 57),Z7441,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z729 15),Z4417,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5704,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u15 Z2420 15),Z6820,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3232 u64 64),(R Z7686 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3593,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4685,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u103 Z1802 103),(R Z6098 u64 64),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u124 Z2710 124),Z7070,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u68 Z378 68),Z3833,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u86 Z1224 86),Z5358,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u103 Z2013 103),Z6358,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2880 u64 64),Z7263,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z611 15),Z4282,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1384,Z5530,Z1384,Z1384⟩,⟨Z2221,Z6622,Z2221,Z2221⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7472,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z859,Z4490,Z859,Z859⟩,⟨(R u15 Z1565 15),(R Z5781 u106 106),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u112 Z2497 112),Z6854,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨(R u124 Z3301 124),Z7736,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3376,Z7773,(R u1 Z16 1)⟩,⟨Z935,(R Z4566 u106 106),Z935,Z935⟩,⟨(R u32 Z1612 32),Z5833,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2582,Z6914,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z202 65),Z3651,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1121 86),Z4730,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u68 Z1859 68),Z6178,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),Z7142,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3886,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1288,Z5414,Z1288,Z1288⟩,⟨(R u103 Z2059 103),(R Z6446 u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u57 Z2920 57),(R Z7342 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4354,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u124 Z1436 124),Z5580,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u112 Z2273 112),(R Z6708 u64 64),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u124 Z3095 124),Z7586,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3467,(R Z7807 u64 64),(R u65 Z33 65)⟩,⟨Z969,(R Z4588 u106 106),Z969,Z969⟩,⟨(R u65 Z1694 65),Z5970,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,Z6943,Z2646,Z2646⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3735,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1157,Z5250,Z1157,Z1157⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6244,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2781 117),Z7182,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z540 u79 79),Z4200,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1326,(R Z5464 u106 106),Z1326,Z1326⟩,⟨(R u57 Z2097 57),Z6522,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2940 121),Z7405,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z715 15),Z4389,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1499,Z5679,Z1499,Z1499⟩,⟨Z2347,(R Z6763 u64 64),Z2347,Z2347⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7651 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3563,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),Z4636,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1760 u106 106),Z6042,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2690 u60 60),(R Z7026 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u4 Z347 4),Z3794,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1182,Z5323,Z1182,Z1182⟩,⟨(R Z1972 u110 110),Z6314,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2833 117),Z7243,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4252,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1364,Z5499,Z1364,Z1364⟩,⟨Z2189,Z6574,Z2189,Z2189⟩,⟨(R u121 Z2977 121),Z7450,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4474 u106 106),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1553,(R Z5756 u106 106),Z1553,Z1553⟩,⟨(R u112 (R u103 Z2432 103) 112),Z6829,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,⟨Z3237,Z7695,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3601,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),Z4692,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1818,Z6114,Z1818,Z1818⟩,⟨(R u53 Z2723 53),Z7085,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3854,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z5374 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2023 103),Z6370,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2885 u64 64),(R Z7271 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4293,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1390,(R Z5545 u106 106),Z1390,Z1390⟩,⟨Z2225,Z6634,Z2225,Z2225⟩,⟨(R u121 Z3038 121),Z7480,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z887 u22 22),Z4498,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1571,(R Z5788 u106 106),Z1571,Z1571⟩,⟨(R u112 (R Z2501 u110 110) 112),Z6871,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3319,Z7743,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,Z7784,(R u65 Z21 65)⟩,⟨Z942,(R Z4570 u106 106),Z942,Z942⟩,⟨(R u32 Z1620 32),Z5856,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2599,Z6923,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z214 65),Z3691,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1125 86),Z5208,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u68 Z1864 68),Z6198,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2749 117),Z7147,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3926,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1300,Z5423,Z1300,Z1300⟩,⟨(R u112 (R u103 Z2065 103) 112),Z6458,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨(R u57 Z2928 57),Z7364,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4364,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1464,(R Z5663 u106 106),Z1464,Z1464⟩,⟨(R u124 (R u112 Z2285 112) 124),Z6719,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨(R u124 Z3099 124),Z7602,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3493,Z7818,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),Z4613,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1706,Z5994,Z1706,Z1706⟩,⟨Z2660,(R Z6970 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u15 Z289 15),Z3749,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1163,(R Z5273 u106 106),Z1163,Z1163⟩,⟨Z1925,Z6260,Z1925,Z1925⟩,⟨(R u117 Z2785 117),Z7191,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4214 u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1331,(R Z5469 u106 106),Z1331,Z1331⟩,⟨(R u121 Z2125 121),Z6533,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),Z7418,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4400,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1507,Z5685,Z1507,Z1507⟩,⟨(R u46 Z2365 46),Z6785,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u46 Z3178 46),Z7657,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3574,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1015 68),Z4644,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1764 u106 106),Z6062,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u124 Z2694 124),(R Z7035 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u68 Z361 68),Z3806,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1202 32),(R Z5330 u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z1976 u110 110),Z6326,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2843 117),Z7251,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4265,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1370,Z5505,Z1370,Z1370⟩,⟨Z2207,Z6590,Z2207,Z2207⟩,⟨(R u57 Z3010 57),Z7455,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z811,Z4478,Z811,Z811⟩,⟨(R u32 Z1557 32),(R Z5762 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u103 Z2441 103),Z6842,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3258,(R Z7704 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3616,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1105 86),Z4704,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u4 Z1828 4),Z6130,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),Z7110,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3873,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1253 57),(R Z5381 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u103 Z2027 103),Z6394,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2902,Z7290,Z2902,Z2902⟩⟩,⟨⟨Z644,Z4308,Z644,Z644⟩,⟨(R u32 Z1395 32),(R Z5550 u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2234,(R Z6652 u64 64),Z2234,Z2234⟩,⟨(R u124 Z3083 124),(R Z7487 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u86 Z891 86),Z4508,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1592,Z5802,Z1592,Z1592⟩,⟨(R u112 Z2505 112),Z6886,(R u112 Z2505 112),(R u112 Z2505 112)⟩,⟨Z3331,Z7751,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3352,(R Z7758 u64 64),(R u1 Z8 1)⟩,⟨(R u86 Z901 86),(R Z4554 u106 106),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5816,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6902,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3635,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1114 86),Z4714,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u4 Z1837 4),Z6150,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),Z7126,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3879,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z5396,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2051 u39 39) u48 48),Z6412,(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨Z2907,Z7298,Z2907,Z2907⟩⟩,⟨⟨(R u78 Z681 78),Z4316,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1418 u60 60),Z5564,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2239,(R Z6672 u64 64),Z2239,Z2239⟩,⟨(R u124 Z3088 124),(R Z7545 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3418,(R Z7795 u64 64),(R u65 Z26 65)⟩,⟨Z956,(R Z4576 u106 106),Z956,Z956⟩,⟨(R (R u32 Z1630 32) u64 64),Z5868,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2610,Z6934,Z2610,Z2610⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3719,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1130,Z5223,Z1130,Z1130⟩,⟨(R u53 Z1891 53),Z6222,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2754 53),Z7165,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z505 15),Z3967,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1313,Z5445,Z1313,Z1313⟩,⟨(R u112 Z2073 112),Z6482,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2933 121),Z7385,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4373,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1474,(R Z5670 u106 106),Z1474,Z1474⟩,⟨Z2334,Z6733,Z2334,Z2334⟩,⟨(R u124 Z3104 124),Z7637,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3505,(R Z7847 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),Z4620,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1729,Z6018,Z1729,Z1729⟩,⟨Z2666,Z6998,Z2666,Z2666⟩⟩,⟨⟨Z334,Z3778,Z334,Z334⟩,⟨Z1175,Z5291,Z1175,Z1175⟩,⟨Z1937,Z6286,Z1937,Z1937⟩,⟨Z2806,Z7197,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z555 4),Z4233,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1339,Z5479,Z1339,Z1339⟩,⟨(R u46 Z2143 46),Z6546,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z2953 57),(R Z7433 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z724 15),Z4413,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5700,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2413,(R Z6805 u64 64),Z2413,Z2413⟩,⟨(R Z3208 u110 110),(R Z7672 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3586,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1043 53),Z4673,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1790 u39 39),Z6082,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u124 Z2706 124),Z7050,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u68 Z372 68),Z3829,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1215,(R Z5353 u106 106),Z1215,Z1215⟩,⟨(R u103 Z2009 103),(R Z6348 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7259,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4275 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1377,Z5526,Z1377,Z1377⟩,⟨Z2217,Z6606,Z2217,Z2217⟩,⟨(R u57 Z3015 57),Z7465,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4483,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1562 32),(R Z5775 u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 Z2488 112),Z6850,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨(R u124 Z3295 124),(R Z7731 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3359,(R Z7768 u64 64),(R u1 Z13 1)⟩,⟨Z914,(R Z4559 u106 106),Z914,Z914⟩,⟨(R u32 Z1608 32),Z5828,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2576,Z6909,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z176 1),Z3644,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1118 86),Z4718,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u68 Z1853 68),(R Z6168 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),(R Z7136 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z436,Z3883,Z436,Z436⟩,⟨(R u121 Z1279 121),Z5410,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2055 u39 39) u48 48),Z6426,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨Z2911,(R Z7306 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z689 78),Z4338,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u124 Z1429 124),Z5576,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2264 u48 48),(R Z6688 u64 64),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u124 Z3092 124),(R Z7577 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3427,Z7803,(R u65 Z30 65)⟩,⟨Z966,(R Z4585 u106 106),Z966,Z966⟩,⟨(R u1 Z1663 1),Z5958,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z6938,Z2634,Z2634⟩⟩,⟨⟨(R u86 Z257 86),Z3729,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨Z1146,Z5234,Z1146,Z1146⟩,⟨(R u117 Z1907 117),Z6238,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),Z7178,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z522,Z4194,Z522,Z522⟩,⟨Z1317,Z5450,Z1317,Z1317⟩,⟨(R u57 Z2089 57),Z6494,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2937 121),(R Z7396 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4382 u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1496,Z5675,Z1496,Z1496⟩,⟨(R Z2344 u110 110),Z6754,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7646,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3540,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),Z4630,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1739,Z6030,Z1739,Z1739⟩,⟨Z2673,Z7013,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z341 4),Z3786,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1179,Z5308,Z1179,Z1179⟩,⟨Z1962,Z6302,Z1962,Z1962⟩,⟨(R u53 Z2817 53),Z7220,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4246,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1358,Z5495,Z1358,Z1358⟩,⟨Z2151,(R Z6566 u64 64),Z2151,Z2151⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7442,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u15 Z730 15),Z4418,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u86 Z1544 86),Z5707,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u112 Z2428 112),Z6821,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R Z3233 u64 64),(R Z7687 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3594,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4686,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u103 Z1803 103),(R Z6100 u64 64),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2715,Z7074,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z379 68),Z3835,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1233 u96 96),Z5361,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u103 Z2016 103),Z6362,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2881 u64 64),(R Z7264 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z615 15),Z4284,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1386,Z5531,Z1386,Z1386⟩,⟨Z2222,(R Z6626 u64 64),Z2222,Z2222⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7473 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z864,Z4493,Z864,Z864⟩,⟨Z1566,(R Z5782 u106 106),Z1566,Z1566⟩,⟨(R u112 Z2498 112),(R Z6855 u64 64),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨(R u124 (R u112 Z3302 112) 124),Z7738,(R u124 (R u112 Z3302 112) 124),(R u124 (R u112 Z3302 112) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3378,(R Z7775 u64 64),(R u1 Z17 1)⟩,⟨Z938,(R Z4567 u106 106),Z938,Z938⟩,⟨(R u32 Z1614 32),Z5834,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2584,Z6915,Z2584,Z2584⟩⟩,⟨⟨(R u65 Z206 65),Z3675,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1122 86),Z4732,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u68 Z1860 68),Z6182,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),Z7143,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3910,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1294,Z5417,Z1294,Z1294⟩,⟨(R u112 (R u103 Z2061 103) 112),(R Z6448 u64 64),(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R u57 Z2921 57),Z7359,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4356,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1441 u96 96),Z5582,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u124 (R u112 Z2274 112) 124),(R Z6710 u64 64),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R u124 Z3096 124),(R Z7587 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,Z7810,(R u65 Z34 65)⟩,⟨Z970,Z4590,Z970,Z970⟩,⟨(R u65 Z1698 65),Z5974,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z6944,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z269 78),Z3739,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1160,Z5256,Z1160,Z1160⟩,⟨(R u117 Z1914 117),Z6246,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2782 117),Z7185,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4206,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1328,(R Z5465 u106 106),Z1328,Z1328⟩,⟨(R u57 Z2100 57),Z6526,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2941 121),(R Z7410 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4390,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1500,Z5681,Z1500,Z1500⟩,⟨(R u46 Z2353 46),Z6781,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7652,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3564,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),Z4641,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1761,Z6046,Z1761,Z1761⟩,⟨(R Z2691 u60 60),Z7028,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u4 Z351 4),Z3795,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1189,Z5325,Z1189,Z1189⟩,⟨Z1973,Z6318,Z1973,Z1973⟩,⟨(R u117 Z2834 117),Z7245,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4257,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1367,Z5501,Z1367,Z1367⟩,⟨Z2194,Z6578,Z2194,Z2194⟩,⟨(R u121 Z2979 121),Z7451,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4475 u106 106),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 Z1554 32),(R Z5757 u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 Z2433 112),Z6831,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3246,(R Z7696 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3613,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),Z4693,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1822 4),Z6118,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),Z7086,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3861,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z5376 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u103 Z2024 103),Z6374,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2892,(R Z7282 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u78 Z633 78),Z4296,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1391,(R Z5546 u106 106),Z1391,Z1391⟩,⟨Z2228,Z6642,Z2228,Z2228⟩,⟨(R u121 Z3039 121),Z7481,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z888,Z4505,Z888,Z888⟩,⟨(R u15 Z1572 15),Z5792,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u112 (R Z2502 u110 110) 112),(R Z6873 u64 64),(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3321,Z7746,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R Z7786 u64 64),(R u65 Z22 65)⟩,⟨Z943,(R Z4571 u106 106),Z943,Z943⟩,⟨(R u32 Z1623 32),Z5859,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2601,Z6924,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z218 65),Z3692,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1126 86),Z5210,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1865,Z6202,Z1865,Z1865⟩,⟨(R u117 Z2750 117),Z7150,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z478 78),(R Z3934 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1302,Z5427,Z1302,Z1302⟩,⟨(R u103 Z2066 103),Z6462,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2929 57),Z7365,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4365,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1469,(R Z5664 u106 106),Z1469,Z1469⟩,⟨(R u124 (R u112 Z2287 112) 124),Z6722,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R u124 Z3100 124),(R Z7604 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3495,Z7821,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),Z4614,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1712,Z5998,Z1712,Z1712⟩,⟨Z2661,(R Z6981 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R Z304 u39 39),Z3756,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1164,(R Z5275 u106 106),Z1164,Z1164⟩,⟨Z1928,Z6262,Z1928,Z1928⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7192,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z546,Z4220,Z546,Z546⟩,⟨Z1335,(R Z5471 u106 106),Z1335,Z1335⟩,⟨(R u121 Z2126 121),Z6534,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2945 121),Z7423,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4402,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u32 Z1513 32),Z5686,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R u46 (R Z2370 u14 14) 46) u48 48),Z6787,(R (R u46 (R Z2370 u14 14) 46) u48 48),(R (R u46 (R Z2370 u14 14) 46) u48 48)⟩,⟨(R Z3180 u64 64),(R Z7659 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3575,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1016 68),Z4645,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1765,Z6066,Z1765,Z1765⟩,⟨(R u124 Z2697 124),(R Z7036 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u68 Z365 68),Z3823,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1205 u22 22),Z5334,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u103 Z2004 103),Z6330,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7252,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4266,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1372,Z5508,Z1372,Z1372⟩,⟨Z2210,Z6594,Z2210,Z2210⟩,⟨(R u57 Z3011 57),Z7458,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4479,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1558 32),(R Z5763 u106 106),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u103 Z2444 103),Z6843,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3259,Z7706,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3617,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1107 86),Z4705,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u4 Z1831 4),Z6134,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),Z7112,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3874,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1254 57),Z5382,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u103 Z2028 103),(R Z6398 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2903,(R Z7291 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z645,Z4309,Z645,Z645⟩,⟨(R u32 Z1399 32),Z5554,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2235,Z6654,Z2235,Z2235⟩,⟨(R u124 Z3084 124),Z7492,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z892,Z4509,Z892,Z892⟩,⟨Z1594,Z5809,Z1594,Z1594⟩,⟨(R u112 (R Z2506 u110 110) 112),Z6892,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3337,(R Z7753 u64 64),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3353,Z7760,(R u1 Z9 1)⟩,⟨(R u86 Z903 86),(R Z4556 u106 106),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5824,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6906,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3637,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1115 86),Z4715,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u4 Z1838 4),Z6158,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),Z7128,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3880,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),Z5403,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2052 u39 39) u48 48),Z6414,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨Z2908,Z7301,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z683 78),Z4322,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1422,Z5565,Z1422,Z1422⟩,⟨Z2240,Z6678,Z2240,Z2240⟩,⟨(R u124 Z3089 124),Z7554,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3420,(R Z7796 u64 64),(R u65 Z27 65)⟩,⟨Z958,(R Z4581 u106 106),Z958,Z958⟩,⟨(R (R u32 Z1631 32) u64 64),Z5871,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2611,Z6935,Z2611,Z2611⟩⟩,⟨⟨(R Z250 u14 14),Z3725,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1134,(R Z5225 u106 106),Z1134,Z1134⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6226,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2755 53),Z7170,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u15 Z506 15),Z3971,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1314,Z5446,Z1314,Z1314⟩,⟨(R u112 Z2076 112),Z6486,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2934 121),(R Z7387 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4374,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1476,(R Z5671 u106 106),Z1476,Z1476⟩,⟨Z2336,Z6736,Z2336,Z2336⟩,⟨Z3105,Z7640,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3536,(R Z7852 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),Z4626,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1734,Z6022,Z1734,Z1734⟩,⟨Z2667,(R Z7000 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z335 4),Z3780,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1176,Z5301,Z1176,Z1176⟩,⟨(R u46 Z1939 46),(R Z6292 u64 64),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2807 53),Z7199,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4234,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1340,Z5484,Z1340,Z1340⟩,⟨(R u46 Z2147 46),Z6550,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z2954 57),Z7438,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4414,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u86 Z1535 86),Z5701,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u15 Z2414 15),Z6818,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3209 u110 110),(R Z7677 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3589,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4674,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u103 Z1796 103),Z6090,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2707 124),Z7059,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3830,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1218,Z5354,Z1218,Z1218⟩,⟨(R u103 Z2010 103),Z6350,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2859,Z7260,Z2859,Z2859⟩⟩,⟨⟨Z595,(R Z4276 u106 106),Z595,Z595⟩,⟨Z1379,Z5527,Z1379,Z1379⟩,⟨Z2219,Z6610,Z2219,Z2219⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7466,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u65 Z849 65),Z4484,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5777 u106 106),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u112 Z2489 112),Z6851,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨(R u124 (R u112 Z3296 112) 124),Z7733,(R u124 (R u112 Z3296 112) 124),(R u124 (R u112 Z3296 112) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3373,Z7770,(R u1 Z14 1)⟩,⟨Z917,(R Z4560 u106 106),Z917,Z917⟩,⟨(R u32 Z1609 32),Z5830,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2579,Z6911,Z2579,Z2579⟩⟩,⟨⟨(R u1 Z180 1),Z3645,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1119 86),Z4720,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u68 Z1854 68),Z6170,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),Z7137,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z440,Z3884,Z440,Z440⟩,⟨(R u121 Z1280 121),Z5411,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2056 u48 48),Z6430,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2914 57),Z7311,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4346,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u124 Z1430 124),Z5577,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R Z2267 u48 48) u60 60),Z6702,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R u124 Z3093 124),Z7579,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3441,Z7805,(R u65 Z31 65)⟩,⟨Z967,(R Z4586 u106 106),Z967,Z967⟩,⟨(R u65 Z1689 65),Z5962,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,Z6940,Z2635,Z2635⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3730,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1151,(R Z5248 u106 106),Z1151,Z1151⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6240,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2761 53),Z7179,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z529,Z4196,Z529,Z529⟩,⟨Z1322,Z5452,Z1322,Z1322⟩,⟨(R u57 Z2091 57),Z6498,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2938 121),(R Z7397 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4384 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1497,Z5676,Z1497,Z1497⟩,⟨(R Z2345 u110 110),Z6755,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7649,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3546,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),Z4632,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1741,Z6034,Z1741,Z1741⟩,⟨Z2678,(R Z7015 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u4 Z345 4),Z3787,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1180,Z5312,Z1180,Z1180⟩,⟨Z1963,Z6306,Z1963,Z1963⟩,⟨(R u53 Z2819 53),(R Z7237 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4248,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1362,Z5497,Z1362,Z1362⟩,⟨(R u46 Z2154 46),(R Z6568 u64 64),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7443 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u15 Z731 15),Z4420,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u78 Z1545 78),(R Z5753 u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u112 (R u103 Z2429 103) 112),Z6823,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,⟨(R Z3234 u64 64),Z7691,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3595,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),Z4688,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z1808 103),Z6102,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2721 53),Z7076,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z384,Z3837,Z384,Z384⟩,⟨Z1235,Z5362,Z1235,Z1235⟩,⟨(R u103 Z2018 103),Z6366,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R Z2883 u64 64),Z7269,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z624 u14 14),Z4290,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1387,(R Z5542 u106 106),Z1387,Z1387⟩,⟨Z2223,(R Z6628 u64 64),Z2223,Z2223⟩,⟨(R u121 Z3036 121),Z7476,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z879,Z4494,Z879,Z879⟩,⟨Z1568,(R Z5784 u106 106),Z1568,Z1568⟩,⟨(R u112 Z2499 112),Z6860,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u124 (R u112 Z3307 112) 124),Z7739,(R u124 (R u112 Z3307 112) 124),(R u124 (R u112 Z3307 112) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,Z7779,(R u1 Z18 1)⟩,⟨Z940,(R Z4568 u106 106),Z940,Z940⟩,⟨(R u32 Z1617 32),Z5837,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2585,(R Z6916 u64 64),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z212 65),Z3689,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1123 86),Z5206,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u68 Z1862 68),Z6186,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),(R Z7144 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z464,Z3914,Z464,Z464⟩,⟨Z1296,Z5419,Z1296,Z1296⟩,⟨(R u103 Z2062 103),Z6450,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2922 57),(R Z7361 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4361,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1447,Z5583,Z1447,Z1447⟩,⟨(R u124 Z2276 124),(R Z6712 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3097 124),(R Z7596 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨Z35,Z3489,(R Z7816 u64 64),Z35⟩,⟨(R u4 Z973 4),Z4592,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1700 65),Z5978,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,(R Z6945 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3741,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1161,Z5257,Z1161,Z1161⟩,⟨(R u117 Z1917 117),Z6250,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7186,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z543,Z4208,Z543,Z543⟩,⟨Z1329,(R Z5467 u106 106),Z1329,Z1329⟩,⟨(R u121 Z2121 121),(R Z6530 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),Z7411,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4392,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 Z1501 32),Z5682,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 Z2354 46),Z6782,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7654,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3566,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),Z4642,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1762 u106 106),Z6050,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2692 u60 60),(R Z7030 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u4 Z352 4),Z3799,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1191 32),Z5326,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z1974 u110 110),Z6319,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7248,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4258,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1368,Z5502,Z1368,Z1368⟩,⟨Z2196,Z6582,Z2196,Z2196⟩,⟨(R u121 Z2981 121),(R Z7452 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4476 u106 106),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u32 Z1555 32),(R Z5759 u106 106),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 (R u103 Z2435 103) 112),Z6833,(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,⟨Z3247,Z7697,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3614,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1103 86),Z4701,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u4 Z1825 4),Z6122,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),(R Z7094 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3866,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1250 57),(R Z5378 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u103 Z2025 103),Z6378,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2894,Z7284,Z2894,Z2894⟩⟩,⟨⟨(R u78 Z634 78),Z4305,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1393,(R Z5547 u106 106),Z1393,Z1393⟩,⟨Z2230,Z6646,Z2230,Z2230⟩,⟨(R u121 Z3040 121),(R Z7482 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z889 u22 22),Z4506,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u15 Z1573 15),Z5794,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u112 (R Z2503 u110 110) 112),(R Z6882 u64 64),(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3323,(R Z7747 u64 64),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,Z7788,(R u65 Z23 65)⟩,⟨Z945,(R Z4572 u106 106),Z945,Z945⟩,⟨(R u32 Z1627 32),Z5862,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2602,Z6926,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z219 65),Z3696,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u86 Z1127 86),Z5218,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1871,Z6206,Z1871,Z1871⟩,⟨(R u117 Z2751 117),(R Z7151 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3942,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1305,Z5429,Z1305,Z1305⟩,⟨(R u112 Z2067 112),Z6466,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2930 121),Z7367,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4366,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1470,(R Z5666 u106 106),Z1470,Z1470⟩,⟨Z2295,Z6725,Z2295,Z2295⟩,⟨(R u124 Z3101 124),(R Z7611 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3498,Z7825,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),Z4616,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1718,Z6002,Z1718,Z1718⟩,⟨Z2662,Z6989,Z2662,Z2662⟩⟩,⟨⟨(R u103 Z317 103),Z3763,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1169,(R Z5276 u106 106),Z1169,Z1169⟩,⟨(R u46 Z1929 46),Z6266,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u117 Z2787 117),Z7193,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4222,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1336,(R Z5472 u106 106),Z1336,Z1336⟩,⟨(R u121 Z2128 121),Z6538,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2946,Z7428,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z721 15),Z4404,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R (R Z1525 u14 14) u22 22),Z5693,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R (R u46 (R Z2371 u14 14) 46) u48 48),Z6790,(R (R u46 (R Z2371 u14 14) 46) u48 48),(R (R u46 (R Z2371 u14 14) 46) u48 48)⟩,⟨(R Z3205 u110 110),Z7661,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3577,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1023,Z4646,Z1023,Z1023⟩,⟨(R Z1787 u39 39),Z6070,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u124 Z2700 124),Z7038,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u68 Z366 68),Z3826,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u86 Z1209 86),Z5336,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u103 Z2005 103),Z6338,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2845 117),Z7254,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4268,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1373,(R Z5522 u106 106),Z1373,Z1373⟩,⟨Z2212,(R Z6598 u64 64),Z2212,Z2212⟩,⟨(R u57 Z3012 57),(R Z7460 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z825 1),Z4480,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z5764 u106 106),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u112 Z2485 112),Z6846,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3260,Z7710,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3619,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1108 86),Z4706,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u4 Z1833 4),Z6138,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2731 53),Z7113,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3875,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),Z5388,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u103 Z2029 103),(R Z6400 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2904,(R Z7292 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R Z651 u79 79),Z4310,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1400 32),Z5557,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2236,Z6662,Z2236,Z2236⟩,⟨(R u124 Z3085 124),(R Z7511 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u86 Z895 86),Z4510,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1597,Z5810,Z1597,Z1597⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6898,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3339,Z7754,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3355,(R Z7762 u64 64),(R u1 Z11 1)⟩,⟨Z905,(R Z4557 u106 106),Z905,Z905⟩,⟨(R (R Z1604 u79 79) u96 96),Z5826,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6907,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3641,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1116 86),Z4716,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u68 Z1848 68),Z6162,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),Z7129,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3881,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z5406,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2053 u39 39),Z6418,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2909,Z7304,Z2909,Z2909⟩⟩,⟨⟨(R u78 Z684 78),(R Z4329 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1423,Z5573,Z1423,Z1423⟩,⟨Z2241,Z6682,Z2241,Z2241⟩,⟨(R u124 Z3090 124),Z7567,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3422,Z7797,(R u65 Z28 65)⟩,⟨Z961,(R Z4582 u106 106),Z961,Z961⟩,⟨(R (R u32 Z1632 32) u64 64),Z5923,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2613,Z6936,Z2613,Z2613⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3726,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1135,Z5230,Z1135,Z1135⟩,⟨(R u117 Z1903 117),(R Z6232 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2756 53),(R Z7172 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u15 Z512 15),Z4190,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1315,Z5448,Z1315,Z1315⟩,⟨Z2083,(R Z6490 u64 64),Z2083,Z2083⟩,⟨(R u121 Z2935 121),Z7389,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4376,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1485,Z5672,Z1485,Z1485⟩,⟨Z2339,Z6740,Z2339,Z2339⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7641,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3538,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),Z4628,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1736,(R Z6026 u64 64),Z1736,Z1736⟩,⟨Z2670,Z7006,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z339 4),Z3783,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1177,Z5302,Z1177,Z1177⟩,⟨(R u46 Z1942 46),Z6294,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2808 53),Z7200,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4238,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1341,Z5486,Z1341,Z1341⟩,⟨(R u46 Z2148 46),Z6562,(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R u57 Z2955 57),Z7439,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z728 15),Z4416,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u78 Z1536 78),Z5703,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u15 Z2417 15),Z6819,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3211,(R Z7681 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3591,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4678,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u103 Z1797 103),Z6094,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2709 124),Z7065,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u68 Z377 68),Z3832,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u86 Z1221 86),Z5355,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u103 Z2012 103),Z6354,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2878,Z7262,Z2878,Z2878⟩⟩,⟨⟨Z599,Z4281,Z599,Z599⟩,⟨Z1381,Z5528,Z1381,Z1381⟩,⟨Z2220,Z6618,Z2220,Z2220⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7469,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u65 Z851 65),Z4489,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1564,(R Z5778 u106 106),Z1564,Z1564⟩,⟨(R u112 Z2490 112),Z6853,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨(R u112 Z3298 112),Z7735,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,Z7771,(R u1 Z15 1)⟩,⟨Z918,(R Z4565 u106 106),Z918,Z918⟩,⟨(R u32 Z1611 32),Z5831,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2581,Z6912,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z186 1),Z3649,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1120 86),Z4729,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u68 Z1857 68),Z6174,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2743 117),Z7140,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z456,Z3885,Z456,Z456⟩,⟨Z1282,Z5413,Z1282,Z1282⟩,⟨(R u112 (R u103 Z2058 103) 112),Z6442,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R u57 Z2918 57),Z7334,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4350,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u124 Z1435 124),Z5579,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z6707 u64 64),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R u124 Z3094 124),Z7580,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,Z7806,(R u65 Z32 65)⟩,⟨Z968,(R Z4587 u106 106),Z968,Z968⟩,⟨(R u65 Z1692 65),Z5966,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,Z6941,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z263 78),Z3732,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1153,Z5249,Z1153,Z1153⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6242,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2780 117),Z7180,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z535,Z4198,Z535,Z535⟩,⟨Z1325,Z5453,Z1325,Z1325⟩,⟨(R u57 Z2095 57),Z6502,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2939 121),Z7399,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4386,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1498,Z5678,Z1498,Z1498⟩,⟨(R Z2346 u110 110),Z6761,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7650,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3550,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),Z4634,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1744,Z6038,Z1744,Z1744⟩,⟨Z2679,(R Z7021 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u4 Z346 4),Z3789,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1181,Z5315,Z1181,Z1181⟩,⟨(R Z1971 u110 110),Z6310,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2821 53),Z7239,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4250,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1363,Z5498,Z1363,Z1363⟩,⟨Z2160,Z6570,Z2160,Z2160⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7447,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z758,(R Z4473 u106 106),Z758,Z758⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5755 u106 106),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u112 Z2430 112),(R Z6828 u64 64),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R Z3235 u64 64),Z7694,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3596,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),Z4690,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1815,Z6110,Z1815,Z1815⟩,⟨(R u53 Z2722 53),Z7079,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z387,Z3841,Z387,Z387⟩,⟨(R u57 Z1239 57),(R Z5373 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u103 Z2021 103),Z6368,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2884 u64 64),Z7270,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4291,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1389,(R Z5543 u106 106),Z1389,Z1389⟩,⟨Z2224,Z6630,Z2224,Z2224⟩,⟨(R u121 Z3037 121),(R Z7478 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z885 u22 22),Z4497,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u15 Z1569 15),(R Z5785 u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u112 Z2500 112),(R Z6862 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3317,(R Z7740 u64 64),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,(R Z7781 u64 64),(R u65 Z20 65)⟩,⟨Z941,(R Z4569 u106 106),Z941,Z941⟩,⟨(R u32 Z1618 32),Z5855,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2598,Z6917,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z213 65),Z3690,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1124 86),Z5207,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u68 Z1863 68),Z6194,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2748 117),Z7146,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3918,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1299,(R Z5421 u106 106),Z1299,Z1299⟩,⟨(R u112 (R u103 Z2064 103) 112),Z6454,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨(R u57 Z2927 57),Z7362,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4362,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1450,Z5586,Z1450,Z1450⟩,⟨(R u124 Z2278 124),Z6716,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3098 124),Z7597,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3491,(R Z7817 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),Z4600,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1703 65),Z5982,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,(R Z6958 u64 64),Z2659,Z2659⟩⟩,⟨⟨Z281,Z3743,Z281,Z281⟩,⟨Z1162,(R Z5269 u106 106),Z1162,Z1162⟩,⟨Z1924,Z6258,Z1924,Z1924⟩,⟨(R u117 Z2784 117),(R Z7187 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4213 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1330,(R Z5468 u106 106),Z1330,Z1330⟩,⟨(R u121 Z2123 121),(R Z6532 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),Z7417,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z718 15),Z4398,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u32 Z1504 32),Z5683,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u46 Z2356 46),Z6783,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3158,Z7655,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3570,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1013 68),Z4643,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1763 u106 106),Z6054,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2693,Z7034,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z353 4),Z3801,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1200 32),Z5328,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z1975 u110 110),Z6322,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2836 117),Z7250,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4260,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1369,Z5504,Z1369,Z1369⟩,⟨Z2198,Z6589,Z2198,Z2198⟩,⟨Z2999,Z7453,Z2999,Z2999⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4477,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5760 u106 106),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u103 Z2438 103),Z6839,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3256,Z7699,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3615,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1104 86),Z4702,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u4 Z1827 4),Z6126,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),Z7109,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3868,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1251 57),(R Z5380 u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u103 Z2026 103),Z6382,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2895,(R Z7286 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z635 78),Z4306,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1394,(R Z5549 u106 106),Z1394,Z1394⟩,⟨Z2233,(R Z6650 u64 64),Z2233,Z2233⟩,⟨(R u121 Z3041 121),Z7486,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z890 u22 22),Z4507,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1590,Z5795,Z1590,Z1590⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6884,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3327,Z7749,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3415,(R Z7790 u64 64),(R u65 Z24 65)⟩,⟨Z950,(R Z4573 u106 106),Z950,Z950⟩,⟨(R (R u32 Z1628 32) u64 64),Z5864,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2607,Z6929,Z2607,Z2607⟩⟩,⟨⟨Z225,Z3710,Z225,Z225⟩,⟨(R u86 Z1128 86),Z5220,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u53 Z1879 53),Z6210,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2752 117),Z7160,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z493,Z3954,Z493,Z493⟩,⟨Z1310,Z5430,Z1310,Z1310⟩,⟨(R u112 Z2070 112),Z6470,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2931 121),Z7368,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4367,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1471,(R Z5667 u106 106),Z1471,Z1471⟩,⟨(R u46 Z2299 46),Z6728,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u124 Z3102 124),Z7620,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3500,Z7835,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),Z4617,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1720,Z6006,Z1720,Z1720⟩,⟨Z2663,(R Z6991 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u103 Z323 103),Z3775,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1172,Z5283,Z1172,Z1172⟩,⟨Z1931,Z6270,Z1931,Z1931⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7194,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4230,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1337,Z5476,Z1337,Z1337⟩,⟨(R Z2131 u106 106),Z6542,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2951 57),Z7431,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4405,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u86 Z1531 86),Z5696,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R (R u46 (R Z2374 u14 14) 46) u48 48),Z6794,(R (R u46 (R Z2374 u14 14) 46) u48 48),(R (R u46 (R Z2374 u14 14) 46) u48 48)⟩,⟨Z3206,Z7662,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3581,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),Z4647,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1788 u39 39),Z6074,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2701 124),Z7043,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u68 Z367 68),Z3827,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u86 Z1211 86),Z5338,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u103 Z2007 103),Z6342,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7256 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4273 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1374,Z5523,Z1374,Z1374⟩,⟨Z2215,(R Z6600 u64 64),Z2215,Z2215⟩,⟨(R u57 Z3013 57),Z7461,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4481,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1560 32),(R Z5766 u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 Z2486 112),(R Z6847 u64 64),(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3263,(R Z7711 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3620,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1110 86),Z4708,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u4 Z1834 4),Z6142,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),Z7115,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3876,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),Z5393,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2030,Z6402,Z2030,Z2030⟩,⟨Z2905,Z7295,Z2905,Z2905⟩⟩,⟨⟨(R u78 Z679 78),Z4312,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1405 32),Z5561,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2237,Z6666,Z2237,Z2237⟩,⟨(R u124 Z3086 124),(R Z7530 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u86 Z897 86),Z4512,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5812,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6900 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3341,Z7756,Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34433 ok34433)
